-- codex-2f29
import Marked
import MarkedRows
namespace Burnside5.Burnside.Marked

def Rep (u : RP) (a : Matˣ) : Prop :=
  evalM u.1 = ↑a ∧ evalM u.2 = ↑(a⁻¹)

theorem represents {u v : RP} {a b : Matˣ} (hu : Rep u a) (hv : Rep v b) :
    Rep (prodR u v) (a*b) := by
  simp only [Rep,prodR,eval_mul,hu.1,hu.2,hv.1,hv.2,mul_inv_rev,Units.val_mul,and_self]

theorem represents_inv {u : RP} {a : Matˣ} (hu : Rep u a) : Rep u.swap a⁻¹ :=
  ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem represents_pow {u : RP} {a : Matˣ} (hu : Rep u a) (n : ℕ) :
    Rep (powR u n) (a^n) := by
  simp only [Rep,powR,eval_pow,hu.1,hu.2,← inv_pow,Units.val_pow_eq_pow_val,and_self]

theorem represents_cm {u v : RP} {a b : Matˣ} (hu : Rep u a) (hv : Rep v b) :
    Rep (commR u v) (cm a b) := by
  have e : cm a b = (b*a)⁻¹ * (a*b) := by unfold cm cj; group
  rw [e]
  exact represents (represents_inv (represents hv hu)) (represents hu hv)

theorem represents_z {u v : RP} {a b : Matˣ} (hu : Rep u a) (hv : Rep v b) :
    Rep (zR u v) (Last.z a b) := by
  simp only [zR,List.foldl_cons,List.foldl_nil,Last.z,Last.z33,Last.z28,Last.z22]
  repeat' first | assumption | apply represents_cm

theorem represents_fifth {u : RP} {a : Matˣ} (hu : Rep u a) (f : test (powM u.1 5) oneM = true) :
    a ^ 5 = 1 := by
  have h := test_sound f
  rw [eval_pow, hu.1, eval_one] at h
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact h

theorem rep_exists (u : Raw) (h : test (powM u 5) oneM = true) :
    ∃ a : Matˣ, Rep (pairR u) a := by
  have e := test_sound h
  rw [eval_pow, eval_one] at e
  let a : Matˣ := ⟨evalM u,evalM u^4,by rw [← pow_succ']; exact e,by rw [← pow_succ]; exact e⟩
  exact ⟨a,rfl,eval_pow u 4⟩

theorem passed_sound {u v : RP} {a b : Matˣ} (hu : Rep u a) (hv : Rep v b)
    (e : passed u v = true) : Laws a b := by
  simp only [passed,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at e
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := e
  have p := represents hu hv
  have q : Rep (c2 u v) (((a*b)^2)⁻¹ * (a^2*b^2)) :=
    represents (represents_inv (represents_pow p 2))
      (represents (represents_pow hu 2) (represents_pow hv 2))
  have s := represents (u := (prodR (powR (prodR u v) 3) (powR (c2 u v) 3)).swap)
    (represents_inv (represents (represents_pow p 3) (represents_pow q 3)))
    (represents (represents_pow hu 3) (represents_pow hv 3))
  have t := represents
    (represents_inv (represents (represents (represents_pow p 4) (represents_pow q 6))
      (represents_pow s 4)))
    (represents (represents_pow hu 4) (represents_pow hv 4))
  apply rows_laws
  exact ⟨represents_fifth hu e1,represents_fifth hv e2,represents_fifth p e3,
    represents_fifth q e4,represents_fifth s e5,represents_fifth t e6,
    mul_inv_cancel_left _ _,mul_inv_cancel_left _ _,mul_inv_cancel_left _ _⟩

theorem testB : powM (prodR Xr (powR Yr 2)).1 5 0 5 = 3 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem countermodel :
    ∃ a b : Matˣ, Laws a b ∧ Laws b a ∧
      cm (Last.z a b) a ≠ 1 ∧ cm (Last.z a b) b ≠ 1 ∧ (a * b^2)^5 ≠ 1 := by
  have E := testX
  simp only [passed,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at E
  obtain ⟨a,ha⟩ := rep_exists X E.1
  obtain ⟨b,hb⟩ := rep_exists Y E.2.1
  change Rep Xr a at ha
  change Rep Yr b at hb
  have z := represents_z ha hb
  refine ⟨a,b,passed_sound ha hb testX,passed_sound hb ha testY,?_,?_,?_⟩
  · intro e
    have H := test_sound testZ.1
    rw [(represents_cm z ha).1,e] at H
    have h := congrArg (fun m : Mat ↦ m 0 13) H
    change (1 : Mat) 0 13 = ((2 : ℕ) : ZMod 5) at h
    rw [Matrix.one_apply, ite_eq_right (by decide)] at h
    revert h
    decide +kernel
  · intro e
    have H := test_sound testZ.2.1
    rw [(represents_cm z hb).1,e] at H
    have h := congrArg (fun m : Mat ↦ m 0 13) H
    change (1 : Mat) 0 13 = ((3 : ℕ) : ZMod 5) at h
    rw [Matrix.one_apply, ite_eq_right (by decide)] at h
    revert h
    decide +kernel
  · intro e
    have H := (represents_pow (represents ha (represents_pow hb 2)) 5).1
    rw [e] at H
    have h := congrArg (fun m : Mat ↦ m 0 5) H
    change (↑(powM (prodR Xr (powR Yr 2)).1 5 0 5) : ZMod 5) = (1 : Mat) 0 5 at h
    rw [testB,Matrix.one_apply, ite_eq_right (by decide)] at h
    revert h
    decide +kernel

#print axioms countermodel
end Burnside5.Burnside.Marked
