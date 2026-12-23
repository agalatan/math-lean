import StatementAndAdjacency
/-! One simultaneous test for the two reflected triples. -/
namespace Wheel125.One
open Subgroup BurnsideFrontier

variable {G : Type*} [Group G]

def triple (a b c : G) : Subgroup G := closure ({a,b,c} : Set G)
def byx (t a : G) := t⁻¹ * a * t
def comm (f g : G) := f⁻¹ * g⁻¹ * f * g
def mid (a b : G) := (a*b⁻¹)^2*a

theorem marks (a b c : G) : a ∈ triple a b c ∧ b ∈ triple a b c ∧ c ∈ triple a b c :=
  ⟨subset_closure (by simp),subset_closure (by simp),subset_closure (by simp)⟩

theorem square (h : IsExponentFive G) (K : Subgroup G) (a : G) (e : a*a ∈ K) : a ∈ K := by
  have q := K.pow_mem e 3
  rwa [← sq,← pow_mul,show 2*3=5+1 by rfl,pow_succ,h,one_mul] at q

theorem checkThree (h : IsExponentFive G) (a b c t : G) :
    t ∈ normalizer (triple a b c) ↔
    byx t a ∈ triple a b c ∧ byx t b ∈ triple a b c ∧ byx t c ∈ triple a b c := by
  let K := triple a b c
  rw [mem_normalizer_iff'']
  obtain ⟨ha,hb,hc⟩ := marks a b c
  constructor
  · intro l
    exact ⟨(l a).mp ha,(l b).mp hb,(l c).mp hc⟩
  rintro ⟨ea,eb,ec⟩
  have le : K ≤ K.comap (MulAut.conj t⁻¹).toMonoidHom := by
    unfold K triple
    rw [closure_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    change ((MulAut.conj t⁻¹).toMonoidHom x) ∈ K
    simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv]
    rcases hx with rfl|rfl|rfl
    · exact ea
    · exact eb
    · exact ec
  have st (x : G) (hx : x ∈ K) : t⁻¹ * x * t ∈ K := by
    have q := le hx
    simpa only [mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] using q
  intro x
  refine ⟨st x,fun hx => ?_⟩
  have q := st _ (st _ (st _ (st _ hx)))
  have eq : t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * x * t) * t) * t) * t) * t =
      (t^5)⁻¹ * x * t^5 := by simp only [pow_succ,pow_zero,one_mul]; group
  rwa [eq,h,inv_one,one_mul,mul_one] at q

theorem split (h : IsExponentFive G) (K : Subgroup G) (ρ : G →* G)
    (inv : ∀ x ∈ K, ρ x ∈ K) (m t : G) (hm : ρ m = m) (ht : ρ t = t⁻¹) :
    m*t ∈ K ↔ m ∈ K ∧ t ∈ K := by
  constructor
  · intro e
    have q := inv _ e
    rw [map_mul, hm, ht] at q
    have z := K.mul_mem (K.inv_mem q) e
    rw [show (m*t⁻¹)⁻¹*(m*t)=t*t by group] at z
    have s := square h K t z
    exact ⟨by simpa using K.mul_mem e (K.inv_mem s),s⟩
  · rintro ⟨l,r⟩
    exact K.mul_mem l r

theorem recover (five : IsExponentFive G) (u v : G) :
    mid u v * u⁻¹ * mid u v = v := by
  calc
    _ = (u * v⁻¹)^5 * v := by
      unfold mid
      rw [show (5 : ℕ) = 4+1 from rfl, pow_succ (u*v⁻¹) 4]
      group
    _ = v := by rw [five,one_mul]

theorem symm (five : IsExponentFive G) (u v : G) : mid u v = mid v u := by
  have e : mid u v * (mid v u)⁻¹ = (u*v⁻¹)^5 := by
    unfold mid
    simp only [pow_succ,pow_zero,one_mul]
    group
  rw [five] at e
  exact mul_inv_eq_one.mp e

theorem mm {K : Subgroup G} {u v : G} (l : u ∈ K) (r : v ∈ K) :
    mid u v ∈ K := K.mul_mem (K.pow_mem (K.mul_mem l (K.inv_mem r)) 2) l

theorem mid_right (five : IsExponentFive G) {K : Subgroup G} {u v : G} (e : u ∈ K) :
    mid u v ∈ K ↔ v ∈ K :=
  ⟨fun m => by simpa only [recover five] using K.mul_mem (K.mul_mem m (K.inv_mem e)) m,
   mm e⟩

def d (a b : G) := a⁻¹*b*a⁻¹*b^2
def adj (ρ : G →* G) (a b g : G) := ρ (d a b) * byx g a * (d a b)⁻¹
def w (a f g : G) := (byx f a)^2 * (a * byx g a) *
    ((byx f a)^2)⁻¹ * (a * byx g a)⁻¹
def pos (ρ : G →* G) (a f g : G) := comm f g * (mid (w a f g) (ρ (w a f g)))⁻¹
def neg (ρ : G →* G) (a b f g : G) := mid (byx f b) (adj ρ a b g)
def test (ρ : G →* G) (a b f g : G) := pos ρ a f g * neg ρ a b f g

structure Data (ρ : G →* G) (a b f g : G) : Prop where
  five : IsExponentFive G
  invol : ∀ x, ρ (ρ x) = x
  ra : ρ a = a⁻¹
  rb : ρ b = b⁻¹
  rf : ρ f = f
  rg : ρ g = g
  pent : (b^2)*g⁻¹*(a^3)⁻¹*b*a^2*g*(b^3)⁻¹*byx f a = 1

variable {ρ : G →* G} {a b f g : G}

theorem Data.signs (l : Data ρ a b f g) :
    ρ (pos ρ a f g) = pos ρ a f g ∧ ρ (neg ρ a b f g) = (neg ρ a b f g)⁻¹ := by
  constructor
  · have aux : ρ (mid (w a f g) (ρ (w a f g))) = mid (ρ (w a f g)) (w a f g) := by
      simp only [mid,map_mul,map_pow,map_inv,l.invol]
    unfold pos
    rw [map_mul,map_inv,aux,symm l.five (ρ _)]
    simp [comm,l.rf,l.rg]
  · have e : ρ (adj ρ a b g) = (adj ρ a b g)⁻¹ := by
      unfold adj byx
      simp only [map_mul,map_inv,l.invol,l.rg,l.ra]
      group
    have e' : ρ (byx f b) = (byx f b)⁻¹ := by
      simp [byx,l.rf,l.rb,mul_assoc]
    simp only [neg,mid,map_mul,map_inv,e,e',pow_two]
    group

theorem Data.reverse (l : Data ρ a b f g) :
    byx f a = ( (b^2)*g⁻¹*(a^3)⁻¹*b*a^2*g*(b^3)⁻¹ )⁻¹ :=
  eq_inv_of_mul_eq_one_right l.pent

theorem closed {c : G} (l : Data ρ a b f g) (h : ρ c = c) :
    ∀ x ∈ triple a b c, ρ x ∈ triple a b c := by
  obtain ⟨u,v,z⟩ := marks a b c
  have t : triple a b c ≤ (triple a b c).comap ρ := by
    unfold triple
    rw [closure_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    change ρ x ∈ triple a b c
    rcases hx with rfl|rfl|rfl
    · rw [l.ra]; exact Subgroup.inv_mem _ u
    · rw [l.rb]; exact Subgroup.inv_mem _ v
    · rw [h]; exact z
  exact fun _ hx => t hx

theorem xa {K : Subgroup G} {x y : G} (t : x ∈ K) (m : y ∈ K) :
    byx x y ∈ K := K.mul_mem (K.mul_mem (K.inv_mem t) m) t

theorem Data.mIn (l : Data ρ a b f g) : byx f a ∈ triple a b g := by
  let K := triple a b g
  obtain ⟨ha,hb,hg⟩ := marks a b g
  rw [l.reverse]
  exact K.inv_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem
    (K.mul_mem (K.pow_mem hb 2) (K.inv_mem hg)) (K.inv_mem (K.pow_mem ha 3)))
    hb) (K.pow_mem ha 2)) hg) (K.inv_mem (K.pow_mem hb 3)))

theorem Data.bIn (l : Data ρ a b f g) (e : byx g a ∈ triple a b f) :
    byx g b ∈ triple a b f := by
  let K := triple a b f
  obtain ⟨ha,hb,hf⟩ := marks a b f
  have t := K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem
      (K.pow_mem e 3) (K.inv_mem (K.pow_mem hb 2))) (K.inv_mem (xa hf ha)))
      (K.pow_mem hb 3)) (K.inv_mem (K.pow_mem e 2))
  rw [l.reverse] at t
  convert t using 1
  unfold byx
  simp only [pow_succ,pow_zero,one_mul]
  group

theorem adj_iff {K : Subgroup G} (h : ∀ x ∈ K, ρ x ∈ K)
    (ha : a ∈ K) (hb : b ∈ K) :
    adj ρ a b g ∈ K ↔ byx g a ∈ K := by
  have u : d a b ∈ K := K.mul_mem
    (K.mul_mem (K.mul_mem (K.inv_mem ha) hb) (K.inv_mem ha)) (K.pow_mem hb 2)
  have v := h _ u
  constructor
  · intro l
    have q := K.mul_mem (K.mul_mem (K.inv_mem v) l) u
    simpa [adj, mul_assoc] using q
  · intro l
    exact K.mul_mem (K.mul_mem v l) (K.inv_mem u)

theorem pos_iff {K : Subgroup G} (h : ∀ x ∈ K, ρ x ∈ K)
    (ha : a ∈ K) (hm : byx f a ∈ K) (he : byx g a ∈ K) :
    pos ρ a f g ∈ K ↔ comm f g ∈ K := by
  have u : w a f g ∈ K := K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem hm 2)
      (K.mul_mem ha he)) (K.inv_mem (K.pow_mem hm 2))) (K.inv_mem (K.mul_mem ha he))
  have v := mm u (h _ u)
  constructor
  · intro z
    simpa [pos,mul_assoc] using K.mul_mem z v
  · intro z
    exact K.mul_mem z (K.inv_mem v)

theorem consecutive (l : Data ρ a b f g) :
    test ρ a b f g ∈ triple a b g ↔ f ∈ normalizer (triple a b g) := by
  let K := triple a b g
  obtain ⟨ha,hb,hg⟩ := marks a b g
  have inv := closed l l.rg
  have he := xa hg ha
  have hh : adj ρ a b g ∈ triple a b g := (adj_iff inv ha hb).mpr he
  have c : comm f g ∈ triple a b g ↔ byx f g ∈ triple a b g := by
    constructor
    · intro z
      have q := K.mul_mem hg (K.inv_mem z)
      rw [show g * (comm f g)⁻¹ = byx f g by unfold comm byx; group] at q
      exact q
    · intro z
      have q := K.mul_mem (K.inv_mem z) hg
      rw [show (byx f g)⁻¹ * g = comm f g by unfold comm byx; group] at q
      exact q
  unfold test
  rw [split l.five _ ρ inv _ _ l.signs.1 l.signs.2, neg,
    pos_iff inv ha l.mIn he, symm l.five, mid_right l.five hh,c,checkThree l.five]
  exact ⟨fun z => ⟨l.mIn,z.2,z.1⟩,fun z => ⟨z.2.2,z.2.1⟩⟩

theorem nonconsecutive (l : Data ρ a b f g) :
    test ρ a b f g ∈ triple a b f ↔ g ∈ normalizer (triple a b f) := by
  let K := triple a b f
  obtain ⟨ha,hb,hf⟩ := marks a b f
  have inv := closed l l.rf
  have c : comm f g ∈ K ↔ byx g f ∈ K := by
    constructor
    · intro z
      have q := K.mul_mem hf z
      rw [show f * comm f g = byx g f by unfold comm byx; group] at q
      exact q
    · intro z
      unfold comm byx at *
      simpa only [mul_assoc] using K.mul_mem (K.inv_mem hf) z
  unfold test
  rw [split l.five _ ρ inv _ _ l.signs.1 l.signs.2, neg,
    mid_right l.five (xa hf hb),adj_iff inv ha hb,checkThree l.five]
  constructor
  · rintro ⟨x,e⟩
    exact ⟨e,l.bIn e,c.mp ((pos_iff inv ha (xa hf ha) e).mp x)⟩
  · rintro ⟨e,_,v⟩
    exact ⟨(pos_iff inv ha (xa hf ha) e).mpr (c.mpr v),e⟩

#print axioms consecutive
#print axioms nonconsecutive

end Wheel125.One
