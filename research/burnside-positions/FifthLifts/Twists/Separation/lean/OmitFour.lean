-- codex-2f29, #167. Four separate single omissions in the original negative list.
import OmitGrid

namespace Fifth.Omit
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Kernel (conjugate route)
open Table (starts)

/-- Each step multiplies a word on permitted marks by a conjugated equation.
An empty equation denotes either the identity or the target's fifth power. -/
structure Term where
  known : String
  start : ℕ
  code : String
  forward : Bool
  byWord : String

private def decode (s : String) : Syllable.Word :=
  s.toList.map fun c ↦ ((c.toNat - 65) / 4 + 1,(c.toNat - 65) % 4 + 1)

private def core (i : ℕ) (t : Term) : M :=
  if t.code = "" then
    if t.start = 0 then (FreeGroup.of i)^5 else 1
  else product label (corners t.start (decode t.code))

private def factor (i : ℕ) (t : Term) : M :=
  let v := read t.byWord
  read t.known * (v * (if t.forward then core i t else (core i t)⁻¹) * v⁻¹)

def ten : List ℕ := [52,57,82,107,182,207,525,529,556,808]
def choices : List ℕ := [207,556,82,107]

private def check (i : ℕ) (t : Term) : Bool :=
  t.known.toList.all (fun c ↦ decide (index c ∈ ten ∧ index c ≠ i)) &&
    (decide (t.code = "") || legal t.start (decode t.code))

private theorem sound (i : ℕ) (t : Term) (H : Subgroup T)
    (all : ∀ j ∈ ten, j ≠ i → mark j ∈ H) (ok : check i t = true) :
    value (factor i t) ∈ H := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have one : value (core i t) = 1 := by
    unfold core
    split
    · split
      · rw [map_pow,twistGroup_five]
      · rw [map_one]
    next e => exact vanishes _ _ (ok.2.resolve_left e)
  have pref (l : List Char) (h : ∀ c ∈ l, index c ∈ ten ∧ index c ≠ i) :
      value (FreeGroup.mk (l.map fun c ↦ (index c,c.isLower))) ∈ H := by
    unfold value
    rw [FreeGroup.lift_mk]
    induction l with
    | nil => exact H.one_mem
    | cons c l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons]
      apply H.mul_mem _ (ih (fun d hd ↦ h d (by simp [hd])))
      have m := all _ (h c (by simp)).1 (h c (by simp)).2
      change (bif c.isLower then mark (index c) else (mark (index c))⁻¹) ∈ H
      cases c.isLower
      · exact H.inv_mem m
      · exact m
  have mem : value (read t.known) ∈ H := pref _ ok.1
  dsimp only [factor]
  split <;> simpa only [map_mul,map_inv,one,inv_one,mul_one,mul_inv_cancel] using mem

private def proofJ : List Term := [
  ⟨"cGCkDELAHahafDELAHacdkcgdhafDELAHac",107,"PEPEPEPEPE",false,
    "CAhaledFAHDGCK"⟩,
  ⟨"",82,"PIPIPIPIPI",true,
    "CAhaledFAHD"⟩,
  ⟨"CAhaledFAHDGCD",7,"PMPMPMPMPM",true,
    "d"⟩,
  ⟨"ddAhaledKcgCCAhaleGCD",32,"PEPEPEPEPE",true,
    "dcgELAHacc"⟩,
  ⟨"dcgELAHacccgCkDELAHahafDGCD",82,"PMPMPMPMPM",false,
    "dcgdFAHAhaledKc"⟩,
  ⟨"dcgELAHaccGCkDELAHaDD",7,"PMPMPMPMPM",false,
    "d"⟩,
  ⟨"dcgdhafDELAHac",82,"PIPIPIPIPI",false,
    "CAhaledFAHD"⟩,
  ⟨"",107,"PEPEPEPEPE",true,
    "CAhaledFAHDGCK"⟩,
  ⟨"CAhaledFAHDGCKDCAhaledFAHAhaledKcgCCAhaledFAHDELAHacdhafkDELAHahafDkcgD",1,"",true,
    ""⟩]

private def proofF : List Term := [
  ⟨"AHkDELAHaha",82,"PMPMPMPMPM",true,
    "AHAhaledKc"⟩,
  ⟨"AHAhaledKcGCkkDELAHadha",56,"MLMLMLMLML",false,
    "AHD"⟩,
  ⟨"",57,"PMPMPMPMPM",true,
    "AHDC"⟩,
  ⟨"AHDCDJJGCDJCAhaledcgDJCAhaled",7,"PIPIPIPIPI",false,
    "DELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"",7,"PMPMPMPMPM",true,
    "DELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"DELAHacjdGCDELAHacjdcgjddAhaledKDJdcELAHacdha",6,"MLMLMLMLML",false,
    "AHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"",107,"PMPMPMPMPM",true,
    "AHDELAHacjdGCKhafDELAHacjdGCDELAHacjdcgELAHaccGCK"⟩,
  ⟨"AH",1,"",true,
    ""⟩]

private def proofG : List Term := [
  ⟨"CkkDELAHadhafDELAHacjd",56,"MLMLMLMLML",false,
    "DJCAhaledFAHD"⟩,
  ⟨"",57,"PMPMPMPMPM",true,
    "DJCAhaledFAHDC"⟩,
  ⟨"DJCAhaledFAHDCDJJ",7,"PIPIPIPIPI",false,
    "jd"⟩,
  ⟨"",7,"PMPMPMPMPM",true,
    "jd"⟩,
  ⟨"jddAhaledKDJdcELAHacdhafDELAHacjd",6,"MLMLMLMLML",false,
    "DJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"",107,"PMPMPMPMPM",true,
    "DJCAhaledFAHDELAHacjdGCKhafDELAHacjdGCDELAHacjdcgELAHaccGCK"⟩,
  ⟨"DJCAhaledFAHFAHkDELAHahafD",82,"PMPMPMPMPM",true,
    "dFAHAhaledKc"⟩,
  ⟨"dFAHAhaledKc",1,"",true,
    ""⟩]

private def proofK : List Term := [
  ⟨"",0,"",true,
    ""⟩,
  ⟨"",107,"PIPIPIPIPI",true,
    "DELAHahafcgDJCAhaledFAHcGCK"⟩,
  ⟨"DELAHahafcgDJCAhaledFAHcDJCAhaledhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH",107,"PMPMPMPMPM",false,
    ""⟩,
  ⟨"",107,"PMPMPMPMPM",true,
    ""⟩,
  ⟨"hafDELAHacjdGCDELAHacjdcgELAHaccGCDJdcELAHacdhafDELAHacjdGC",6,"MLMLMLMLML",false,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDELAHacjdGCDELAHacdhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨(
      "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAHDJGCDJCAhaledcgDJ" ++
      "CAhaledFAH"),7,"LILILILILI",true,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"",7,"LILILILILI",false,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"",31,"MLMLMLMLML",true,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"hafDELAHacjdGCDELAHacjdcgjddFAHcGCDJ",32,"PEPEPEPEPE",true,
    "dhafKhafDELAHacjdGCDELAHacjdcgELAHacc"⟩,
  ⟨"dhafcgDJCAhaledhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH",107,"PMPMPMPMPM",false,
    ""⟩,
  ⟨"hafDELAHacjdGCDELAHacjdcgdFAHDJGCDJCAhaledcgDJCAhaledFAH",7,"LILILILILI",false,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨(
      "hafDELAHacjdGCDELAHacjdcgjdhafDELAHacjdGCDELAHacjdcgELAHaccGCDJdcELAHacdhafD" ++
      "ELAHacjdGC"),6,"MLMLMLMLML",false,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaledcgDJCAhaledhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH",107,"PMPMPMPMPM",false,
    ""⟩,
  ⟨"",107,"PIPIPIPIPI",true,
    "DELAHahafcgDJCAhaledFAHcGCK"⟩,
  ⟨"DELAHahafcgDJCAhaledFAHcDJCAhaledhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH",107,"PMPMPMPMPM",false,
    ""⟩,
  ⟨"",107,"PMPMPMPMPM",true,
    ""⟩,
  ⟨"hafDELAHacjdGCDELAHacjdcgELAHaccGCDJdcELAHacdhafDELAHacjdGC",6,"MLMLMLMLML",false,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDELAHacjdGCDELAHacdhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨(
      "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAHDJGCDJCAhaledcgDJ" ++
      "CAhaledFAH"),7,"LILILILILI",true,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"",7,"LILILILILI",false,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"",31,"MLMLMLMLML",true,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨"hafDELAHacjdGCDELAHacjdcgjddFAHcGCDJ",32,"PEPEPEPEPE",true,
    "dhafKhafDELAHacjdGCDELAHacjdcgELAHacc"⟩,
  ⟨"dhafcgDJCAhaledhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH",107,"PMPMPMPMPM",false,
    ""⟩,
  ⟨"hafDELAHacjdGCDELAHacjdcgdFAHDJGCDJCAhaledcgDJCAhaledFAH",7,"LILILILILI",false,
    "hafDELAHacjdGCDELAHacjdcgjd"⟩,
  ⟨(
      "hafDELAHacjdGCDELAHacjdcgjdhafDELAHacjdGCDELAHacjdcgELAHaccGCDJdcELAHacdhafD" ++
      "ELAHacjdGC"),6,"MLMLMLMLML",false,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaledcgDJCAhaledhafDELAHacjdGC",6,"MLMLMLMLML",true,
    "cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH"⟩,
  ⟨"cgDJCAhaledFAHDCAhaleCDjdcgCCAhaleGCDJCAhaledcgDJCAhaledFAH",107,"PMPMPMPMPM",false,
    ""⟩,
  ⟨"",1,"",true,
    ""⟩]

private def steps (i : ℕ) :=
  if i = 207 then proofJ else if i = 556 then proofF else if i = 82 then proofG else proofK

private theorem certificate (i : ℕ) (hi : i ∈ choices) :
    (∀ t ∈ steps i, check i t = true) ∧ ((steps i).map (factor i)).prod = FreeGroup.of i := by
  have f : choices.all (fun j ↦
      (steps j).all (check j) && decide (((steps j).map (factor j)).prod = FreeGroup.of j)) =
        true := by native_decide
  simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using List.all_eq_true.mp f i hi

/-- Each of the four marks can separately be recovered from nine specified others. -/
theorem recover (i : ℕ) (hi : i ∈ choices) (H : Subgroup T)
    (all : ∀ j ∈ ten, j ≠ i → mark j ∈ H) : mark i ∈ H := by
  obtain ⟨ok,eq⟩ := certificate i hi
  have sub (l : List Term) (hl : ∀ t ∈ l, check i t = true) :
      value (l.map (factor i)).prod ∈ H := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons,List.prod_cons,map_mul]
      exact H.mul_mem (sound i t H all (hl t (by simp))) (ih (fun u hu ↦ hl u (by simp [hu])))
  have good := sub _ ok
  rwa [eq,value,FreeGroup.lift_apply_of] at good

#print axioms recover

end Fifth.Omit
