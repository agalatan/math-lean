-- burnside-5/Burnside5/Transport/Transport.lean
import Burnside5.Core.FourTests

/-! A transporter test obtained by applying opposite shears to a point on one edge. -/
namespace Burnside.Transport
open Subgroup Residual Engel Edge
variable {G : Type} [Group G] {x y z : G}

def prev (x y : G) := cj x y⁻¹
def L (x y : G) := closure ({x,prev x y} : Set G)

theorem revgen (gen : closure ({x,y} : Set G) = ⊤) :
    closure ({cj x y,y⁻¹} : Set G) = ⊤ := by
  let T := closure ({cj x y,y⁻¹} : Set G)
  have hy : y ∈ T := by
    simpa only [inv_inv] using T.inv_mem (show y⁻¹ ∈ T from subset_closure (by simp))
  have p : closure ({cj x y,y} : Set G) ≤ T :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨subset_closure (by simp),hy⟩)
  rw [shift_gen gen] at p
  exact top_unique p

theorem revshear (sh : Shears x y) : Shears (cj x y) y⁻¹ := by
  intro i
  obtain ⟨f,fx,fy⟩ := sh (-i)
  have ft : f (cj x y) = cj x y := by
    rw [show f (cj x y) = cj (f x) (f y) by simp [cj],fx,fy,fix1]
  refine ⟨f,ft,?_⟩
  rw [map_inv,fy,twist,twist,show (cj x y)^i = cj (x^i) y by rw [← ev,← map_zpow,ev]]
  unfold cj
  group

theorem reverse_cross (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) (hz : z ∈ H x y) (e : Commute z (prev x y)) : z ∈ FC.radical G := by
  apply Edge.cross h (revgen gen) (revshear sh) (r:=0)
  · rw [show cj (cj x y) y⁻¹ = x by unfold cj; group,Set.pair_comm]
    exact hz
  · rw [zpow_zero,mul_one,show cj (cj x y) y⁻¹ = x by unfold cj; group]
    exact e

def follows (x y u : G) :=
  ∀ f : G →* G, f x = x → f y = x⁻¹*y → f u = cj u x

theorem prev_image (f : G →* G) (hx : f x = x) (hy : f y = x⁻¹*y) :
    f (prev x y) = cj (prev x y) x := by
  simp only [prev,cj,map_mul,map_inv,hx,hy]
  group

theorem in_follows (hu : z ∈ L x y) : follows x y z := by
  intro f hx hy
  have e : Set.EqOn f (inn x) (L x y : Set G) := by
    apply MonoidHom.eqOn_closure
    intro w hw
    rcases Set.mem_insert_iff.mp hw with a|a
    · subst w; rw [ev,hx]; simp [cj]
    · have : w = prev x y := a
      subst w
      exact (prev_image f hx hy).trans (ev _ _).symm
  exact (e hu).trans (ev _ _)

theorem displacement (sh : Shears x y) (hz : z ∈ H x y)
    (e : follows x y (cj (prev x y) z)) :
    Commute (x*z*(z*x)⁻¹) (prev x y) := by
  obtain ⟨f,fx,fy⟩ := sh (-1)
  have ft : f (cj x y) = cj x y := by
    rw [show f (cj x y) = cj (f x) (f y) by simp [cj],fx,fy,fix1]
  have dy : f y = x⁻¹*y := by rw [fy,twist,zpow_neg_one]
  have p := e f fx dy
  rw [show f (cj (prev x y) z) = cj (f (prev x y)) (f z) by simp [cj],
      prev_image f fx dy,Edge.mapped f fx ft hz,act,act] at p
  apply Commute.symm
  apply same.mpr
  rw [← act,p,act,mul_inv_cancel]
  simp [cj]

theorem central_mod_fc (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) (hz : z ∈ H x y) (e : follows x y (cj (prev x y) z)) :
    cm z x ∈ FC.radical G := by
  have hx : x ∈ H x y := subset_closure (by simp)
  have a := (H x y).mul_mem ((H x y).mul_mem hx hz)
    ((H x y).inv_mem ((H x y).mul_mem hz hx))
  have m := reverse_cross h gen sh a (displacement sh hz e)
  have p := (inferInstance : (FC.radical G).Normal).conj_mem' _ m (z*x)
  rw [show (z*x)⁻¹*(x*z*(z*x)⁻¹)*(z*x) = (cm z x)⁻¹ by unfold cm cj; group] at p
  exact (FC.radical G).inv_mem_iff.mp p

theorem finite_from_follows (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) (n : ℕ) (e : follows x y (cj (prev x y) (seq y x (n+1)))) :
    Finite G :=
  finite_from_fc h gen (n:=n+2) (central_mod_fc h gen sh (inside x y n) e)

theorem finite_from_mem (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) (n : ℕ) (e : cj (prev x y) (seq y x (n+1)) ∈ L x y) :
    Finite G := finite_from_follows h gen sh n (in_follows e)

end Burnside.Transport
#print axioms Burnside.Transport.finite_from_mem
