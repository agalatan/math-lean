-- codex-8e3d, #402. See ReflectionStep.md for the adjacency input.
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Group

namespace ReflectionStep

variable {G : Type*} [Group G]

def cj (x y : G) : G := y⁻¹ * x * y
def cm (x y : G) : G := x⁻¹ * cj x y

def Together (x y : G) : Prop :=
  ∃ S : Subgroup G, Finite S ∧ x ∈ S ∧ y ∈ S

/-- The direction of Single.adjacent used here. -/
def Ascent (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Together x (cj x y) → Together x y

private theorem fromComm (adj : Ascent G) {x y : G}
    (h : Together (cm x y) y) : Together x y := by
  obtain ⟨S,hs,hc,hy⟩ := h
  have he : cj y x = y * (cm x y)⁻¹ := by unfold cm cj; group
  obtain ⟨T,ht,hy',hx⟩ := adj y x ⟨S,hs,hy,by rw [he]; exact S.mul_mem hy (S.inv_mem hc)⟩
  exact ⟨T,ht,hx,hy'⟩

private theorem pair (five : ∀ t : G, t^5 = 1) (adj : Ascent G)
    {P Q z : G} (f : cj z P = (cm P Q)⁻¹) (g : cj z Q = (cm P Q)⁻¹) :
    Together P Q := by
  let v := P⁻¹ * Q
  let d := cm P Q
  have fix : cj d v = d := by
    have e : cj (cj z P) v = cj z Q := by unfold v cj; group
    rw [f,g] at e
    change cj d⁻¹ v = d⁻¹ at e
    calc
      cj d v = (cj d⁻¹ v)⁻¹ := by unfold cj; group
      _ = d := by rw [e, inv_inv]
  have ord : IsOfFinOrder d := isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, five d⟩
  have mem : d ∈ Subgroup.zpowers d := Subgroup.mem_zpowers d
  have dv := adj d v ⟨Subgroup.zpowers d,ord.finite_zpowers,mem,by rwa [fix]⟩
  have eq : d = cm P v := by unfold d v cm cj; group
  rw [eq] at dv
  obtain ⟨S,hs,hP,hv⟩ := fromComm adj dv
  have hQ : Q = P * v := by unfold v; group
  exact ⟨S,hs,hP,by rw [hQ]; exact S.mul_mem hP hv⟩

private theorem orbit (five : ∀ t : G, t^5 = 1) (adj : Ascent G) {p q : G}
    (h : Together (cj p q) (cj p⁻¹ q⁻¹)) : Together p q := by
  obtain ⟨S,hs,hP,hQ⟩ := h
  have sh : cj (cj p q) (q⁻¹ * q⁻¹) = (cj p⁻¹ q⁻¹)⁻¹ := by unfold cj; group
  obtain ⟨T,ht,hu,hv⟩ := adj (cj p q) (q⁻¹ * q⁻¹)
    ⟨S,hs,hP,by rw [sh]; exact S.inv_mem hQ⟩
  have qeq : (q⁻¹ * q⁻¹)^2 = q := by
    calc
      _ = (q^5)⁻¹ * q := by group
      _ = q := by rw [five, inv_one, one_mul]
  have hq : q ∈ T := by rw [← qeq]; exact T.pow_mem hv 2
  have peq : p = q * cj p q * q⁻¹ := by unfold cj; group
  exact ⟨T,ht,by rw [peq]; exact T.mul_mem (T.mul_mem hq hu) (T.inv_mem hq),hq⟩

def left (X Y : G) := cj (cm X Y⁻¹) (Y*X)
def right (X Y : G) := cj (cm X Y⁻¹)⁻¹ (Y*X)⁻¹

theorem descent (five : ∀ t : G, t^5 = 1) (adj : Ascent G)
    {X Y z : G} (r : G →* G) (hx : r X = Y⁻¹) (hy : r Y = X⁻¹) (hz : r z = z⁻¹)
    (test : cj z (left X Y) = (cm (left X Y) (right X Y))⁻¹) :
    Together X Y := by
  have l : r (left X Y) = right X Y := by
    simp only [left,right,cj,cm,map_mul,map_inv,hx,hy]
    group
  have k : r (right X Y) = left X Y := by
    simp only [left,right,cj,cm,map_mul,map_inv,hx,hy]
    group
  have rr : cj z (right X Y) = (cm (left X Y) (right X Y))⁻¹ := by
    have t := congrArg r test
    simp only [cm,cj,map_inv,map_mul,hz,l,k] at t
    apply inv_injective
    simpa only [cm,cj,mul_inv_rev,inv_inv,mul_assoc] using t
  have pq := orbit five adj (pair five adj test rr)
  have e : cm X Y⁻¹ = cm X (Y*X)⁻¹ := by unfold cm cj; group
  rw [e] at pq
  obtain ⟨S,hs,hc,hq⟩ := pq
  obtain ⟨T,ht,hX,hv⟩ := fromComm adj (x := X) (y := (Y*X)⁻¹) ⟨S,hs,hc,S.inv_mem hq⟩
  have yeq : Y = ((Y*X)⁻¹)⁻¹ * X⁻¹ := by group
  exact ⟨T,ht,hX,by rw [yeq]; exact T.mul_mem (T.inv_mem hv) (T.inv_mem hX)⟩

theorem finish (five : ∀ t : G, t^5 = 1) (adj : Ascent G)
    {a b z : G} (r : G →* G)
    (hb : r b = (cj b (cj b a))⁻¹) (hy : r (cj b (cj b a)) = b⁻¹) (hz : r z = z⁻¹)
    (test : cj z (left b (cj b (cj b a))) =
      (cm (left b (cj b (cj b a))) (right b (cj b (cj b a))))⁻¹) :
    Together b a :=
  adj b a (adj b (cj b a) (descent five adj r hb hy hz test))

-- codex-8e3d, #425. Direct comparison with the second pentagon.
namespace Short

/-- Two reflected triple commutators force a finite pair. -/
theorem reflected (five : ∀ t : G, t^5 = 1) (adj : Ascent G) {r q : G}
    (h : cm (cm q r) q = (cm (cm r q) r)⁻¹) : Together r q := by
  let c := cm r q
  have invc : cm q r = c⁻¹ := by unfold c cm cj; group
  rw [invc] at h
  change cm c⁻¹ q = (cm c r)⁻¹ at h
  have fix : cj c (r⁻¹*q) = c := by
    calc
      cj c (r⁻¹*q) = cj c (q*c⁻¹*r⁻¹) := by unfold c cm cj; group
      _ = cj (c*(cm c⁻¹ q)⁻¹) r⁻¹ := by unfold cm cj; group
      _ = c := by rw [h]; unfold cm cj; group
  let z := cj c⁻¹ r⁻¹
  have l : cj z r = c⁻¹ := by unfold z cj; group
  have k : cj z q = c⁻¹ := by
    calc
      cj z q = (cj c (r⁻¹*q))⁻¹ := by unfold z cj; group
      _ = c⁻¹ := by rw [fix]
  exact pair five adj l k

def block (u v w t : G) := t*w⁻¹*t⁻¹*u*(v*v)

def pentagon (u v w : G) :=
  block u v w 1 * block u v w (v*v) * block u v w v⁻¹ *
    block u v w v * block u v w (v*v)⁻¹

def gap (v w : G) := v*(cj v w)⁻¹

def target (v w : G) :=
  cm (cm (gap v w) (cj (gap v w) v)) (gap v w)

private theorem compare (five : ∀ t : G, t^5 = 1) (adj : Ascent G) {u v w : G}
    (f : G →* G) (hu : f u = cj u⁻¹ (v*v*w))
    (hv : f v = cj v⁻¹ w) (hw : f w = w⁻¹)
    (test : pentagon u v w = target v w) : Together v w := by
  let r := gap v w
  have hr : f r = cj r v := by
    unfold r gap cj
    simp only [map_mul,map_inv,hv,hw,cj]
    group
  have hq : f (cj r v) = r := by
    rw [show f (cj r v) = cj (f r) (f v) by simp only [cj,map_mul,map_inv],hr,hv]
    unfold r gap cj
    group
  have hs : f (pentagon u v w) = (pentagon u v w)⁻¹ := by
    simp only [pentagon,block,map_mul,map_inv,map_one,hu,hv,hw,cj]
    group
  have hf : f (target v w) = cm (cm (cj r v) r) (cj r v) := by
    have e (x y : G) : f (cm x y) = cm (f x) (f y) := by simp only [cm,cj,map_inv,map_mul]
    change f (cm (cm r (cj r v)) r) = _
    rw [e,e,hr,hq]
  rw [test,hf] at hs
  obtain ⟨L,hL,h1,h2⟩ := adj r v (reflected five adj hs)
  have he : cj v w = r⁻¹ * v := by unfold r gap; group
  exact adj v w ⟨L,hL,h2,by rw [he]; exact L.mul_mem (L.inv_mem h1) h2⟩

def literal (a b : G) : G :=
  let A := a⁻¹
  let B := b⁻¹
  a * a * b * A * B * A * B * a * B * B * a * b * A * b * A * B * a * b * a * b * A *
    B * B * A * B * a * B * a * b * A * A * B * a * b * b * a * b * A * b * b * A * B

theorem literal_eq {a b : G} (h : b^5 = 1) :
    pentagon b (cj b a) (cj (cj b a) a) = cj (literal a b) (b*a*a) := by
  let A := a⁻¹
  let B := b⁻¹
  let x := A * A * B * a * a * b * A
  let y := A * B * a * B * B * a * b * A * b * A * B * a * b * a * b * A
  let z := A * B * a * B * a * b * A * A * B * a * b * b * a * b * A * b * b * a
  have h4 : b*b*b*b = B := by
    calc
      _ = b^5*b⁻¹ := by simp [pow_succ, mul_assoc]
      _ = B := by rw [h, one_mul]
  have h3 : b*b*b = B*B := by
    calc
      _ = b*b*b*b*B := by unfold B; group
      _ = B*B := by rw [h4]
  calc
    _ = x*(b*b*b*b)*y*(b*b*b)*z := by
      unfold x y z A B pentagon block cj
      group
      simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x*B*y*(B*B)*z := by rw [h4,h3]
    _ = cj (literal a b) (b*a*a) := by
      unfold x y z A B literal cj
      group

/-- The endomorphism is specified on the original marks only. -/
theorem finish (five : ∀ t : G, t^5 = 1) (adj : Ascent G)
    {a b : G} (f : G →* G)
    (ha : f a = cj (b⁻¹*b⁻¹*a) (cj b a*cj b a*cj (cj b a) a))
    (hb : f b = cj b⁻¹ (cj b a*cj b a*cj (cj b a) a))
    (test : cj (literal a b) (b*a*a) = target (cj b a) (cj (cj b a) a)) :
    Together b a := by
  have hv : f (cj b a) = cj (cj b a)⁻¹ (cj (cj b a) a) := by
    simp only [cj,map_mul,map_inv,ha,hb]
    group
  have hw : f (cj (cj b a) a) = (cj (cj b a) a)⁻¹ := by
    simp only [cj,map_mul,map_inv,ha,hb]
    group
    rw [mul_assoc, ← pow_two]
    exact congrArg (fun x => a^(-2 : ℤ)*b^(-1 : ℤ)*x) (zpow_natCast a 2).symm
  rw [← literal_eq (five b)] at test
  obtain ⟨L,hL,hv',ha'⟩ := adj (cj b a) a (compare five adj f hb hv hw test)
  have eq : b = a * cj b a * a⁻¹ := by unfold cj; group
  exact ⟨L,hL,by rw [eq]; exact L.mul_mem (L.mul_mem ha' hv') (L.inv_mem ha'),ha'⟩

end Short

end ReflectionStep
