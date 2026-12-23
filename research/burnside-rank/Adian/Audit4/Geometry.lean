import Audit4.Goal

namespace Wheel125.Cubic
open BurnsideFrontier Wheel125.Polynomial Subgroup
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def etaCost : Cost := ⟨4,4,4,1⟩
private def chartEta (p : ℕ) (l : K) : Point :=
  ⟨↑(p/25),↑(p%25/5),↑(p%5),l⟩

def etaPoint (p : ℕ) := chartEta (p%125) ↑(p/125)

private theorem etaStep (p : ℕ) (c : Bool) :
    etaPoint (low p c) = step etaCost c (etaPoint p) := by
  have h : ∀ i : Fin 125, ∀ b : Bool,
      chartEta (net.move i.val b) ↑(inc i.val b) =
        step etaCost b (chartEta i.val 0) := by decide +kernel
  have he := h ⟨p%125,by omega⟩ c
  have hb : ∀ i : Fin 125, ∀ b : Bool, net.move i.val b < 125 := by decide +kernel
  have hu : net.step p c < 125 := hb ⟨p%125,by omega⟩ c
  have hm : low p c % 125 = net.step p c := by unfold low; omega
  have hd : low p c / 125 = (p/125+inc (p%125) c)%5 := by unfold low; omega
  unfold etaPoint
  rw [hm,hd,ZMod.natCast_mod,Nat.cast_add]
  have hs : ∀ z x, shift z (step etaCost c x) = step etaCost c (shift z x) := by
    intro z x
    cases c <;> cases x <;> simp [step,shift,add_assoc]
  have e := congrArg (shift (↑(p/125))) he
  rw [hs] at e
  simpa only [shift,chartEta,add_zero,Network.step] using e

theorem etaWalk (p : ℕ) (l : W) :
    etaPoint (walk low p l) = travel etaCost (etaPoint p) l := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih => rw [walk_cons,ih,etaStep,travel]

theorem etaD {g : Burnside25} (h : g ∈ D b25A b25B) :
    act etaCost g (base 0) = base 0 := by
  unfold D at h
  induction h using Subgroup.closure_induction with
  | one => exact actOne _ _
  | mul _ _ _ _ a b => rw [actMul,a,b]
  | inv x _ a =>
    exact (congrArg (act etaCost x⁻¹) a.symm).trans
      (by rw [← actMul,mul_inv_cancel,actOne])
  | mem g hg =>
    obtain ⟨j,rfl⟩ := hg
    change act etaCost (eval b25A b25B (mark j)) (etaPoint 0) = etaPoint 0
    rw [travelCorrect,← etaWalk,based]

abbrev E := closedOver (J b25A b25B)

theorem fixesE (k : Cost)
    (hj : ∀ g ∈ J b25A b25B, act k g (base 0) = base 0)
    {g : Burnside25} (hg : g ∈ E) : act k g (base 0) = base 0 := by
  have : Finite Point := finitePoint
  have fi : (J b25A b25B ⊔ (lifted k).ker).FiniteIndex :=
    finiteIndex_of_le (show (lifted k).ker ≤ _ from le_sup_right)
  have h : g ∈ J b25A b25B ⊔ (lifted k).ker :=
    mem_sInf.mp hg _ ⟨le_sup_left,fi⟩
  obtain ⟨d,hd,z,hz,rfl⟩ := mem_sup_of_normal_right.mp h
  have e := MonoidHom.mem_ker.mp hz
  rw [actMul,hj d hd]
  simp [act,e]

theorem posAll (g : Burnside25) : ∃ s, eval b25A b25B s = g := by
  have h : g ∈ closure ({b25A,b25B} : Set Burnside25) := by
    rw [burnside25_closure_ab]; exact mem_top _
  induction h using Subgroup.closure_induction with
  | one => exact ⟨[],rfl⟩
  | mul _ _ _ _ a b =>
    obtain ⟨s,rfl⟩ := a
    obtain ⟨t,rfl⟩ := b
    exact ⟨s++t,eval_append ..⟩
  | inv _ _ a =>
    obtain ⟨s,rfl⟩ := a
    exact ⟨flip s,flipEval s⟩
  | mem x hx =>
    rcases hx with rfl|hx
    · exact ⟨[false],by simp⟩
    rw [Set.mem_singleton_iff] at hx
    exact ⟨[true],by simp [hx]⟩

def serial (p q : Point) : ℕ :=
  p.i.val*25 + p.j.val*5 + p.k.val + p.l.val*125 + q.l.val*625

theorem number (s : W) :
    serial (act etaCost (eval b25A b25B s) (base 0))
      (act lam (eval b25A b25B s) (base 0)) = walk high 0 s := by
  have small (p : ℕ) (hp : p < 3125) (t : W) : walk high p t < 3125 := by
    induction t generalizing p with
    | nil => exact hp
    | cons c t ih => exact ih _ (highBound p c)
  have read (p : ℕ) (hp : p < 3125) : serial (etaPoint (p%625)) (pointOf p) = p := by
    simp only [serial,etaPoint,chartEta,ZMod.val_natCast]
    change _ + ((↑(p/625) : ZMod 5).val)*625 = p
    rw [ZMod.val_natCast]
    omega
  change serial (act etaCost _ (etaPoint 0)) (act ⟨1,0,3,0⟩ _ (pointOf 0)) = _
  rw [travelCorrect,travelCorrect,← etaWalk,← pointWalk]
  have t := walkProjection 0 s
  rw [show 0%625=0 from rfl] at t
  rw [← t]
  exact read _ (small 0 (by decide) s)

theorem coverWord (s : W) : eval b25A b25B s *
    (eval b25A b25B (hiRep (walk high 0 s)))⁻¹ ∈ E := by
  have h := chainVal (forcedEdge hiRep hReach) 0 s
  rw [hOrigin,eval_nil,one_mul] at h
  rw [← h]
  exact Subtype.property _

theorem exactClosure (s : W) : eval b25A b25B s ∈ E ↔ walk high 0 s = 0 := by
  constructor
  · intro h
    rw [← number,fixesE etaCost (fun _ a => etaD (memJ_iff.mp a).1) h,
        fixesE lam (fun _ a => (memJ_iff.mp a).2) h]
    rfl
  intro h
  have e := coverWord s
  rwa [h,hOrigin,eval_nil,inv_one,mul_one] at e

#print axioms exactClosure
def coset (i : Fin 3125) : Burnside25 ⧸ E :=
  ↑((eval b25A b25B (hiRep i.val))⁻¹)

theorem indexE : E.index = 3125 := by
  let r (i : Fin 3125) := eval b25A b25B (hiRep i.val)
  have different : Function.Injective coset := by
    intro i j eq
    have hg : ((r i)⁻¹)⁻¹ * (r j)⁻¹ ∈ E := QuotientGroup.eq.mp eq
    rw [inv_inv] at hg
    have h (k : Cost) (a : ∀ g ∈ J b25A b25B, act k g (base 0) = base 0) :
        act k (r i) (base 0) = act k (r j) (base 0) := by
      have e := congrArg (act k (r j)) (fixesE k a hg)
      rwa [← actMul,inv_mul_cancel_right] at e
    have hi (i : Fin 3125) : serial (act etaCost (r i) (base 0))
        (act lam (r i) (base 0)) = i.val := by
      unfold r
      rw [number,hReach,Nat.mod_eq_of_lt i.isLt]
    apply Fin.ext
    rw [← hi i,← hi j,h etaCost (fun _ a => etaD (memJ_iff.mp a).1),
      h lam (fun _ a => (memJ_iff.mp a).2)]
  have onto : Function.Surjective coset := by
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨s,hs⟩ := posAll g⁻¹
    have small (p : ℕ) (hp : p < 3125) (t : W) : walk high p t < 3125 := by
      induction t generalizing p with
      | nil => exact hp
      | cons c t ih => exact ih _ (highBound p c)
    refine ⟨⟨walk high 0 s,small 0 (by decide) s⟩,QuotientGroup.eq.mpr ?_⟩
    have h := E.inv_mem (coverWord s)
    rw [hs,mul_inv_rev,inv_inv,inv_inv] at h
    change ((eval b25A b25B (hiRep (walk high 0 s)))⁻¹)⁻¹ * g ∈ E
    rwa [inv_inv]
  rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective coset ⟨different,onto⟩),
    Nat.card_fin]

theorem closureGap : J b25A b25B ≠ E ↔ ¬ (D b25A b25B).FiniteIndex := by
  constructor
  · intro hn fi
    apply hn
    apply le_antisymm
    · exact le_sInf (fun _ h => h.1)
    have hD : J b25A b25B ≤ D b25A b25B := fun _ h => (memJ_iff.mp h).1
    intro g hg
    exact inJ (mem_sInf.mp hg _ ⟨hD,fi⟩)
      (fixesE lam (fun _ a => (memJ_iff.mp a).2) hg)
  intro no he
  have fi : E.FiniteIndex := ⟨by rw [indexE]; decide⟩
  apply no
  apply finiteIndex_of_le (H := E)
  rw [← he]
  exact fun _ h => (memJ_iff.mp h).1

#print axioms indexE
#print axioms closureGap

end Wheel125.Cubic
