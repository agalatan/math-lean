-- codex-2f29
import Group
import Lines
namespace Six
open Frontier
def good (c : Code) := ∀ g, img g * mark c = mark c * img g
variable {x y z : Code}
theorem sum_good {c d : Code} (h : good c) (k : good d) : good (c+d) := by
  intro g
  rw [mark_add,←mul_assoc,h,mul_assoc,k,←mul_assoc]

theorem neg_good {c : Code} (h : good c) : good (-c) := by
  intro g
  have hc : mark c * mark (-c) = 1 := by rw [←mark_add,add_neg_cancel,mark_zero]
  have hc' : mark (-c) * mark c = 1 := by rw [←mark_add,neg_add_cancel,mark_zero]
  calc
    img g * mark (-c) = mark (-c) * mark c * (img g * mark (-c)) := by rw [hc',one_mul]
    _ = mark (-c) * img g := by rw [mul_assoc,←mul_assoc (mark c),←h,mul_assoc,hc,mul_one]

def tracking (S : AddSubgroup Code) : Subgroup F where
  carrier := {g | ∃ c : Code, c ∈ S ∧ good c ∧ img g = mark c}
  one_mem' := by
    refine ⟨0,S.zero_mem,?_,by rw [img_one,mark_zero]⟩
    intro g
    rw [mark_zero,mul_one,one_mul]
  mul_mem' := by
    rintro a b ⟨c,m,hc,e⟩ ⟨d,n,hd,f⟩
    exact ⟨_,S.add_mem n m,sum_good hd hc,by rw [img_mul,e,f,←mark_add]⟩
  inv_mem' := by
    rintro a ⟨c,m,hc,e⟩
    exact ⟨_,S.neg_mem m,neg_good hc,inv_img e⟩

instance (S : AddSubgroup Code) : (tracking S).Normal where
  conj_mem := by
    rintro a ⟨c,h,hc,e⟩ g
    refine ⟨c,h,hc,?_⟩
    rw [img_mul,img_mul,e,←hc,←mul_assoc,←img_mul,mul_inv_cancel,img_one,one_mul]

theorem outside {S : AddSubgroup Code} (ht : target ∉ S) :
    (term v)⁻¹ * term u ∉ tracking S := by
  rintro ⟨c,h,_,e⟩
  have hp := pair
  rw [img_mul,img_term,hp,←img_term v,mul_assoc,cancel,mul_one] at e
  exact ht ((mark_inj e).symm ▸ h)

def three (x y z : Code) : AddSubgroup Code where
  carrier := {c | inThree x y z c}
  zero_mem' := ⟨0,0,0,by simp⟩
  add_mem' := by
    rintro a b ⟨i,j,k,rfl⟩ ⟨l,m,n,rfl⟩
    refine ⟨i+l,j+m,k+n,?_⟩
    simp only [add_smul]
    abel
  neg_mem' := by
    rintro a ⟨i,j,k,rfl⟩
    refine ⟨-i,-j,-k,?_⟩
    simp only [neg_smul]
    abel
#print axioms outside
end Six
