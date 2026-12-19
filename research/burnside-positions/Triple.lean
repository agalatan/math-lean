-- codex-2f29, ordinary Burnside problem
import Membership
import Orbit

/-!
Three consecutive translates of the next edge meet trivially after killing
the FC-centre. We work with a general shear and a rigid group.
-/
namespace Burnside5.Burnside.TripleEdge
open Subgroup TwoPositions Residual Triangle

variable {G : Type} [Group G] {a t z : G}

def middle (a t : G) : Subgroup G :=
  let E := nextEdge a t
  E ⊓ E.comap (MulAut.conj a).toMonoidHom ⊓ E.comap (MulAut.conj a⁻¹).toMonoidHom

theorem mem_middle : z ∈ middle a t ↔
    (z ∈ nextEdge a t ∧ cj z a⁻¹ ∈ nextEdge a t) ∧ cj z a ∈ nextEdge a t := by
  simp only [middle,mem_inf,mem_comap,MulEquiv.coe_toMonoidHom, MulAut.conj_apply, cj, inv_inv]

private def window : Subgroup Free.B :=
  closure ({cj Free.x Free.y⁻¹, Free.x, cj Free.x Free.y} : Set Free.B)

private theorem window_index : window.FiniteIndex := by
  have h := Triple.pure_shift Free.five Free.generated 4
  have inv : Free.y ^ 4 = Free.y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Free.five]
  have next : Free.y ^ 6 = Free.y := by rw [pow_succ, Free.five, one_mul]
  change (closure ({cj Free.x (Free.y ^ 4), cj Free.x (Free.y ^ 5),
    cj Free.x (Free.y ^ 6)} : Set Free.B)).FiniteIndex at h
  rw [inv, Free.five, next, show cj Free.x 1 = Free.x by simp [cj]] at h
  exact h

private theorem close_action (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ middle a t) : f z ∈ middle a t := by
  obtain ⟨⟨hx,hy⟩,hw⟩ := mem_middle.mp hz
  let E := nextEdge a t
  have hb : cj a t ∈ E := subset_closure (by simp)
  have keep (v : G) (hv : v ∈ E) : f v ∈ E := by
    rw [shear_action f fa ft hv]
    exact E.mul_mem (E.mul_mem (E.inv_mem (E.inv_mem hb)) hv) (E.inv_mem hb)
  refine mem_middle.mpr ⟨⟨keep _ hx, ?_⟩, ?_⟩
  · simpa only [cj, map_mul, map_inv, fa] using keep _ hy
  · simpa only [cj, map_mul, map_inv, fa] using keep _ hw

private theorem shifts (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ middle a t) :
    cj z (cj (cj a t) a⁻¹)⁻¹ = f z ∧ cj z (cj (cj a t) a)⁻¹ = f z := by
  obtain ⟨⟨_,hy⟩,hw⟩ := mem_middle.mp hz
  have r := shear_action f fa ft hw
  have l := shear_action f fa ft hy
  have nat (u : G) (hu : f u = u) : f (cj z u) = cj (f z) u := by simp [cj,hu]
  rw [nat a fa] at r
  rw [nat a⁻¹ (by rw [map_inv, fa])] at l
  constructor
  · calc
      _ = cj (cj (cj z a) (cj a t)⁻¹) a⁻¹ := by unfold cj; group
      _ = _ := by rw [← r]; unfold cj; group
  · calc
      _ = cj (cj (cj z a⁻¹) (cj a t)⁻¹) a := by unfold cj; group
      _ = _ := by rw [← l]; unfold cj; group

private theorem match_window (h : Five G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (u : Free.B) (hu : u ∈ window) (hz : z ∈ middle a t) :
    cj z (Free.lift h (cj a t) a u)⁻¹ = cj z (Free.lift h (cj a t) 1 u)⁻¹ := by
  let F := Free.lift h (cj a t) a
  let J := Free.lift h (cj a t) 1
  let M := middle a t
  let P (v : Free.B) := ∀ w ∈ M, cj w (F v)⁻¹ = cj w (J v)⁻¹ ∧ cj w (F v)⁻¹ ∈ M
  have mul {v w} (hv : P v) (hw : P w) : P (v*w) := by
    intro x hx
    have e (b c : G) : cj x (b*c)⁻¹ = cj (cj x c⁻¹) b⁻¹ := by unfold cj; group
    rw [map_mul,map_mul,e,e]
    obtain ⟨p,q⟩ := hw _ hx
    exact ⟨(hv _ q).1.trans (by rw [p]),(hv _ q).2⟩
  suffices all : P u from (all _ hz).1
  induction hu using Subgroup.closure_induction with
  | one => intro x hx; simpa [cj] using hx
  | mul _ _ _ _ i j => exact mul i j
  | inv v _ i =>
    have e : v⁻¹ = v*v*v*v := by
      symm
      apply eq_inv_of_mul_eq_one_left
      simpa only [pow_succ,pow_zero,one_mul] using Free.five v
    rw [e]
    exact mul (mul (mul i i) i) i
  | mem v hv =>
    intro x hx
    have s := shear_action f fa ft (mem_middle.mp hx).1.1
    have l := close_action f fa ft hx
    obtain ⟨m,n⟩ := shifts f fa ft hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · simp only [F,J,cj,map_inv,map_mul,Free.lift_x,Free.lift_y,inv_one,one_mul,mul_one]
      simpa only [cj] using And.intro (m.trans s) (show cj x (cj (cj a t) a⁻¹)⁻¹ ∈ M by rw [m]; exact l)
    · simp only [F,J,Free.lift_x,← s, true_and]
      exact l
    · simp only [F,J,cj,map_inv,map_mul,Free.lift_x,Free.lift_y,inv_one,one_mul,mul_one]
      simpa only [cj] using And.intro (n.trans s) (show cj x (cj (cj a t) a)⁻¹ ∈ M by rw [n]; exact l)

private theorem acts (h : Five G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t) :
    ∃ U : Subgroup Free.B, U.Normal ∧ U.FiniteIndex ∧
      ∀ y ∈ middle a t, ∀ u ∈ U, Commute y (Free.lift h (cj a t) a u) := by
  let b := cj a t
  let J := Free.lift h b 1
  have : Finite J.range := by
    unfold J
    rw [Free.range_lift]
    exact Fibonacci.finite_pair h (by simp [cj])
  have := window_index
  refine ⟨window.normalCore ⊓ J.ker, inferInstance, inferInstance, ?_⟩
  intro y hy u hu
  have e := match_window h f fa ft u (window.normalCore_le hu.1) hy
  have k : Free.lift h (cj a t) 1 u = 1 := MonoidHom.mem_ker.mp hu.2
  rw [k, inv_one, show cj y 1 = y by simp [cj]] at e
  have p := Triangle.cm_one_iff.mp (show cm y (Free.lift h (cj a t) a u)⁻¹ = 1 by rw [cm, e, inv_mul_cancel])
  simpa only [inv_inv] using p.inv_right

private theorem pair (h : Five G) (a t : G) (U : Subgroup Free.B) [U.Normal] [U.FiniteIndex]
    (x y : G) (hx : x ∈ nextEdge a t) (hy : y ∈ nextEdge a t)
    (cent : ∀ v ∈ closure ({x,y} : Set G), ∀ u ∈ U, Commute v (Free.lift h (cj a t) a u)) :
    Finite (closure ({x,y} : Set G)) := by
  let b := cj a t
  let F := Free.lift h b a
  let J := Free.lift h (cj b t) b
  have eq (w : Free.B) : cj (F w) t = J w := by
    have e : (MulAut.conj t⁻¹).toMonoidHom.comp F = J := by
      apply MonoidHom.eq_of_eqOn_dense Free.generated
      rintro s (rfl | hs)
      · simp [J,F,cj]
      · rw [Set.mem_singleton_iff] at hs
        subst s
        simp [J,F,cj,b]
    simpa [cj] using DFunLike.congr_fun e w
  have im : nextEdge a t = J.range := by rw [show J = _ from rfl, Free.range_lift, Set.pair_comm]; rfl
  rw [im] at hx hy
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨n, hpos, hn⟩ := eventually_mem Free.five U r s
  let e := Engel.seq r s n
  have hm : J e ∈ closure ({J r,J s} : Set G) := by
    unfold e
    rw [Engel.naturality]
    let L := closure ({J r,J s} : Set G)
    have hs : J s ∈ L := subset_closure (by simp)
    clear hn hpos e
    induction n with
    | zero => exact subset_closure (by simp [Engel.seq])
    | succ k ih =>
      exact L.mul_mem (L.inv_mem ih) (L.mul_mem (L.mul_mem (L.inv_mem hs) ih) hs)
  have f1 := cent _ hm e hn
  have nf : U.Normal := inferInstance
  have f2 := cent _ hm (cj e s) (nf.conj_mem' _ hn s)
  change Commute (J e) (F e) at f1
  change Commute (J e) (F (cj e s)) at f2
  rw [show F (cj e s) = cj (F e) (F s) by simp [cj]] at f2
  rw [← eq] at f1 f2
  have p := ShiftCentralizer.finite h (F e) (cj (F e) (F s)) t f2 f1
  have q := (Single.adjacent h (F e) (F s)).mp p
  unfold e at q
  rw [Engel.naturality] at q
  have fin := (Engel.iterate h (F r) (F s) n).mp q
  let g := (MulAut.conj t⁻¹).toMonoidHom
  have he (v : Free.B) : g (F v) = J v := by simpa [g,cj] using eq v
  have fc : Finite ((closure ({F r,F s} : Set G)).map g) :=
    Finite.of_surjective _ (MonoidHom.subgroupMap_surjective g _)
  rw [MonoidHom.map_closure, Set.image_pair, he, he] at fc
  exact fc

private theorem finite_step (h : Five G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ middle a t) :
    Finite (closure ({z, (cj a t)⁻¹} : Set G)) ∧ Finite (closure ({z, a} : Set G)) := by
  obtain ⟨U, hn, hi, cent⟩ := acts h f fa ft
  let F := Free.lift h (cj a t) a
  have stable : ∀ u ∈ U, Commute (cj z a) (F u) := by
    intro u hu
    have e := cj_comm (cent z hz _ (hn.conj_mem _ hu Free.y)) a
    rwa [map_mul, map_mul, map_inv, Free.lift_y, show ∀ y : G, cj (a * y * a⁻¹) a = y by
      intro y; unfold cj; group] at e
  have hz' := mem_middle.mp hz
  have hb : cj z (cj a t)⁻¹ ∈ middle a t := by
    rw [← shear_action f fa ft hz'.1.1]
    exact close_action f fa ft hz
  constructor
  · apply (Single.adjacent h z _).mp
    apply pair h a t U z _ hz'.1.1 (mem_middle.mp hb).1.1
    have sub : closure ({z,cj z (cj a t)⁻¹} : Set G) ≤ middle a t :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hz,hb⟩)
    exact fun v hv ↦ cent _ (sub hv)
  · apply (Single.adjacent h z _).mp
    apply pair h a t U z _ hz'.1.1 hz'.2
    intro v hv u hu
    have sub : closure ({z,cj z a} : Set G) ≤ centralizer ({F u} : Set G) :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨mem_centralizer_singleton_iff.mpr (cent z hz u hu),
        mem_centralizer_singleton_iff.mpr (stable u hu)⟩)
    exact mem_centralizer_singleton_iff.mp (sub hv)
private theorem norm (h : Five G) {a b c d e u : G}
    (ab : cj a u = b) (bc : cj b u = c) (cd : cj c u = d) (de : cj d u = e) :
    a * b * c * d * e = 1 := by
  rw [← de, ← cd, ← bc, ← ab]
  calc
    _ = (a * u⁻¹) ^ 5 * u ^ 5 := by
      unfold cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h, one_mul]

private theorem advance (h : Five G) {b : G} (l : Commute (cj z a⁻¹) b)
    (m : Commute z b) (r : Commute (cj z a) b) : Commute (cj (cj z a) a) b := by
  let v := cj (cj z a⁻¹) a⁻¹
  have e : cj v a = cj z a⁻¹ := by unfold v cj; group
  have d : cj (cj z a⁻¹) a = z := by unfold cj; group
  have step (x : G) : cj x (a*b) = cj (cj x a) b := by unfold cj; group
  have p := norm h e d (show cj z a = cj z a from rfl) rfl
  have q := norm h (show cj v (a*b) = cj z a⁻¹ by rw [step,e,cj_fix l])
    (show cj (cj z a⁻¹) (a*b) = z by rw [step,d,cj_fix m])
    (show cj z (a*b) = cj z a by rw [step,cj_fix r]) (step (cj z a))
  have same := mul_left_cancel (q.trans p.symm)
  exact Triangle.cm_one_iff.mp (by rw [cm, same, inv_mul_cancel])

private theorem rigid_pair (h : Five G) (gen : closure ({a, t} : Set G) = ⊤)
    (rig : Recover.Rigid G) (p : Commute z a) (q : Commute z (cj a t)) : z = 1 := by
  obtain ⟨L, _, _, hl⟩ := Triple.central_core h gen p q
  exact rig L z (fun b hb ↦ cm_eq_one_iff.mpr (mem_centralizer_iff.mp hl b hb))

private theorem fixed_case (h : Five G) (gen : closure ({a, t} : Set G) = ⊤)
    (rig : Recover.Rigid G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ middle a t) (p : Commute z (cj a t)⁻¹) : z = 1 := by
  let b := cj a t
  obtain ⟨n, hn⟩ := engel_of_finite h z a (finite_step h f fa ft hz).2
  obtain ⟨⟨h0,hl⟩,hr⟩ := mem_middle.mp hz
  have fix : f z = z := (shear_action f fa ft h0).trans (cj_fix p)
  have fixed (v : G) (hv : v ∈ nextEdge a t) (e : f v = v) : Commute v b := by
    have d : cj v b⁻¹ = v := (shear_action f fa ft hv).symm.trans e
    have q := Triangle.cm_one_iff.mp (show cm v b⁻¹ = 1 by rw [cm,d,inv_mul_cancel])
    simpa only [inv_inv] using q.inv_right
  have all (k : ℕ) :
      let y := Engel.seq z a k
      Commute (cj y a⁻¹) b ∧ Commute y b ∧ Commute (cj y a) b := by
    induction k with
    | zero =>
      exact ⟨fixed _ hl (by simp [cj,fa,fix,Engel.seq]),fixed _ h0 fix,fixed _ hr (by simp [cj,fa,fix,Engel.seq])⟩
    | succ k ih =>
      let y := Engel.seq z a k
      obtain ⟨l,m,r⟩ := ih
      change Commute (cj (cm y a) a⁻¹) b ∧ Commute (cm y a) b ∧ Commute (cj (cm y a) a) b
      rw [show cj (cm y a) a⁻¹ = (cj y a⁻¹)⁻¹ * y by unfold cm cj; group,
        show cj (cm y a) a = (cj y a)⁻¹ * cj (cj y a) a by unfold cm cj; group]
      exact ⟨l.inv_left.mul_left m,m.inv_left.mul_left r,
        r.inv_left.mul_left (advance h l m r)⟩
  induction n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    exact rigid_pair h gen rig (Triangle.cm_one_iff.mp hn) (all k).2.1

theorem trivial (h : Five G) (gen : closure ({a, t} : Set G) = ⊤)
    (rig : Recover.Rigid G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ middle a t) : z = 1 := by
  let u := (cj a t)⁻¹
  obtain ⟨n, hn⟩ := engel_of_finite h z u (finite_step h f fa ft hz).1
  have mem (k : ℕ) : Engel.seq z u k ∈ middle a t := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      have q := close_action f fa ft ih
      rw [shear_action f fa ft (mem_middle.mp ih).1.1] at q
      exact (middle a t).mul_mem ((middle a t).inv_mem ih) q
  induction n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    exact fixed_case h gen rig f fa ft (mem k) (Triangle.cm_one_iff.mp hn)

private theorem span_power (h : Five G) {c : G} {k : ℕ} (hk : k % 5 ≠ 0)
    (H : Subgroup G) (hp : c ^ k ∈ H) : c ∈ H := by
  have inv : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val * j.val % 5 = 1 := by decide
  obtain ⟨j, hj⟩ := inv ⟨k % 5, Nat.mod_lt _ (by decide)⟩ hk
  change k % 5 * j.val % 5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  have m := H.pow_mem hp j.val
  rw [← pow_mul, ← Nat.mod_add_div (k * j.val) 5, pow_add, pow_mul, h, one_pow, mul_one,
    hj, pow_one] at m
  exact m

private theorem qfive : Five Q :=
  five_of_surjective Free.five project (QuotientGroup.mk'_surjective _)

private theorem qgen : closure ({first, shift} : Set Q) = ⊤ :=
  generated_of_surjective Free.generated project (QuotientGroup.mk'_surjective _)

private theorem fgFree : Group.FG Free.B := Group.fg_iff.mpr ⟨_, Free.generated, by simp⟩

/-- For any nonzero step, the intersection in the actual quotient is trivial. -/
theorem stride (k : ℕ) (hk : k % 5 ≠ 0) {x : Q}
    (l : cj x (first ^ k)⁻¹ ∈ edge) (m : x ∈ edge) (r : cj x (first ^ k) ∈ edge) :
    x = 1 := by
  have := fgFree
  let a := first ^ k
  have gen : closure ({a,shift} : Set Q) = ⊤ := by
    let L := closure ({a,shift} : Set Q)
    exact top_of_contains_pair qgen L (span_power qfive hk L (subset_closure (by simp [a])))
      (subset_closure (by simp))
  have p : closure ({first, a⁻¹ * shift} : Set Q) = ⊤ := by
    let L := closure ({first, a⁻¹ * shift} : Set Q)
    have h₁ : first ∈ L := subset_closure (by simp)
    have h₂ : a⁻¹ * shift ∈ L := subset_closure (by simp)
    have ht : shift ∈ L := by
      simpa only [mul_inv_cancel_left] using L.mul_mem (show a ∈ L from L.pow_mem h₁ k) h₂
    exact top_of_contains_pair qgen L h₁ ht
  obtain ⟨f, fx, ft⟩ := FC.pairLifts Free.five (FC.rigid Free.five) Free.free _ _ p
  change f first = first at fx
  have fa : f a = a := by rw [show a = first ^ k from rfl, map_pow, fx]
  have sub : edge ≤ nextEdge a shift := by
    have e (u : Q) : cj (u ^ k) shift = cj u shift ^ k := by
      simpa only [MulAut.conj_apply,inv_inv,cj] using map_pow (MulAut.conj shift⁻¹) u k
    unfold edge nextEdge a
    rw [e,e]
    apply (closure_le _).mpr
    exact Set.pair_subset_iff.mpr ⟨span_power qfive hk _ (subset_closure (by simp)),
      span_power qfive hk _ (subset_closure (by simp))⟩
  exact trivial qfive gen (FC.rigid Free.five) f fa ft
    (mem_middle.mpr ⟨⟨sub m,sub l⟩,sub r⟩)

private theorem expmod (n : ℕ) : first ^ (n % 5) = first ^ n := by
  calc
    _ = first ^ (n % 5 + 5 * (n / 5)) := by rw [pow_add,pow_mul,qfive,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- Every three of the five positions have trivial common stabilizer. -/
theorem three {x : Q} {i j k : Fin 5} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : cj x (first ^ i.val) ∈ edge) (hj : cj x (first ^ j.val) ∈ edge)
    (hk : cj x (first ^ k.val) ∈ edge) : x = 1 := by
  have comb : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      ∃ s d : Fin 5, d.val % 5 ≠ 0 ∧ ∀ u : Fin 3,
        (s.val + u.val * d.val) % 5 = i.val ∨ (s.val + u.val * d.val) % 5 = j.val ∨
        (s.val + u.val * d.val) % 5 = k.val := by decide +kernel
  obtain ⟨s,d,hd,v⟩ := comb i j k hij hjk hik
  have mem (u : Fin 3) : cj x (first ^ (s.val + u.val * d.val)) ∈ edge := by
    rw [← expmod]
    rcases v u with e|e|e
    · rwa [e]
    · rwa [e]
    · rwa [e]
  let y := cj x (first ^ s.val)
  have f0 : y ∈ edge := by simpa [y] using mem 0
  have f1 : cj y (first ^ d.val) ∈ edge := by
    simpa [y,cj,pow_add,mul_assoc] using mem 1
  have f2 : cj (cj y (first ^ d.val)) (first ^ d.val) ∈ edge := by
    simpa [y,cj,two_mul,pow_add,mul_assoc] using mem 2
  have back : cj (cj y (first ^ d.val)) (first ^ d.val)⁻¹ ∈ edge := by
    rwa [show cj (cj y (first ^ d.val)) (first ^ d.val)⁻¹ = y by unfold cj; group]
  have e := stride d.val hd back f1 f2
  have t := congrArg (fun u ↦ cj (cj u (first ^ d.val)⁻¹) (first ^ s.val)⁻¹) e
  dsimp only [y,cj] at t
  group at t
  exact t

def point (i : Fin 5) (g : Q) : Q ⧸ edge := (g * first ^ i.val : Q)

private theorem test {g h : Q} {i : Fin 5} (eq : point i g = point i h) :
    cj (g⁻¹ * h) (first ^ i.val) ∈ edge := by
  have v := QuotientGroup.eq.mp eq
  simpa only [cj, mul_inv_rev, mul_assoc] using v

/-- An ordered triple of orbit points records the whole element in Q. -/
theorem faithful (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Function.Injective (fun g : Q ↦ (point i g, point j g, point k g)) := by
  intro g h e
  simp only [Prod.mk.injEq] at e
  exact inv_mul_eq_one.mp (three hij hjk hik (test e.1) (test e.2.1) (test e.2.2))

end Burnside5.Burnside.TripleEdge
