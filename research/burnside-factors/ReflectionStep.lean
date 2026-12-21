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

end ReflectionStep
