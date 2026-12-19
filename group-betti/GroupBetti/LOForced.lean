-- group-betti/GroupBetti/LOForced.lean
import GroupBetti.LODetect
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic

/-! # Forced relations annihilate finite-model cocycles

Map a finitely generated group of real coefficients to a finite cyclic
group and extend the given model by the corresponding regular module.
Its order is still a prime power, and a relation in the kernel of the
cocycle still holds in the extension.
-/
noncomputable section
namespace GroupBetti.MW.LO
open BP
open scoped Classical

variable {l k : ℕ} {Q : Type} [Group Q] {A : AddSubgroup ℝ}

private abbrev ModuleAt (Q : Type) (m : ℕ) := Q → Multiplicative (ZMod m)

private def perm (Q : Type) [Group Q] (m : ℕ) : Q →* MulAut (ModuleAt Q m) where
  toFun g := {
    toFun := fun v x => v (g⁻¹*x)
    invFun := fun v x => v (g*x)
    left_inv := fun v => by funext x; simp
    right_inv := fun v => by funext x; simp
    map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro v
    funext x
    change v ((1:Q)⁻¹*x) = v x
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro v
    funext x
    change v ((g*h)⁻¹*x) = v (h⁻¹*(g⁻¹*x))
    simp [mul_assoc]

private abbrev Extension (Q : Type) [Group Q] (m : ℕ) :=
  SemidirectProduct (ModuleAt Q m) Q (perm Q m)

private theorem ext_finite [Finite Q] (m : ℕ) [NeZero m] :
    Finite (Extension Q m) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

private theorem ext_isp [Finite Q] (hp : l.Prime) (hq : IsPGroup l Q) (k : ℕ) :
    IsPGroup l (Extension Q (l^k)) := by
  let : Fact l.Prime := ⟨hp⟩
  let : NeZero (l^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hq
  apply IsPGroup.of_card (n:=k*Nat.card Q+n)
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
  unfold ModuleAt
  have hc : Nat.card (Multiplicative (ZMod (l^k))) = l^k := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_eq_fintype_card,ZMod.card]
  rw [Nat.card_fun,hc,pow_add,pow_mul,hn]

private theorem kill_mod (hp : l.Prime) {D : Rules} {M : Model l}
    (hs : Sat D M) {c : F → H M.Q} (hc : Coc M.φ c) (hk : Kills D c)
    {w : F} (hw : Forced l D w) (ha : ∀ u x, c u x ∈ A)
    (f : A →+ ZMod (l^k)) (x : M.Q) :
    f ⟨c w x,ha w x⟩ = 0 := by
  let : NeZero (l^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d (u : F) (z : M.Q) : A := ⟨c u z,ha u z⟩
  have hd (u v : F) (z : M.Q) : d (u*v) z = d u z + d v ((M.φ u)⁻¹*z) :=
    Subtype.ext (hc u v z)
  have he (u : F) (hu : c u = 0) : (fun z => Multiplicative.ofAdd (f (d u z))) = 1 := by
    funext z
    have hz : d u z = 0 := Subtype.ext (show c u z = 0 by rw [hu]; rfl)
    rw [hz,map_zero]
    rfl
  have hc1 : c 1 = 0 := by
    apply lp.ext
    funext z
    change c 1 z = 0
    have hz := hc 1 1 z
    simp only [one_mul,map_one,inv_one] at hz
    exact (add_left_cancel (hz.symm.trans (add_zero _).symm))
  let ψ : F →* Extension M.Q (l^k) := {
    toFun := fun u => ⟨fun z => Multiplicative.ofAdd (f (d u z)), M.φ u⟩
    map_one' := SemidirectProduct.ext (he 1 hc1) (map_one M.φ)
    map_mul' := by
      intro u v
      refine SemidirectProduct.ext ?_ (map_mul M.φ _ _)
      funext z
      change Multiplicative.ofAdd (f (d (u*v) z)) =
        Multiplicative.ofAdd (f (d u z)) * Multiplicative.ofAdd (f (d v ((M.φ u)⁻¹*z)))
      rw [hd,map_add]
      rfl }
  let N : Model l := {
    Q := Extension M.Q (l^k)
    fin := ext_finite _
    isp := ext_isp hp M.isp k
    φ := ψ }
  have hs' : Sat D N := by
    intro r hr
    change ψ r.1 ^ r.2 = 1
    rw [← map_pow]
    exact SemidirectProduct.ext (he _ (hk r hr)) ((map_pow M.φ _ _).trans (hs r hr))
  have hz : ψ w = 1 := hw N hs'
  exact congrArg (fun z : Extension M.Q (l^k) => Multiplicative.toAdd (z.left x)) hz

/-- A word trivial in every finite l-group model satisfying D is killed
by every real cocycle on every such model that kills the given relations. -/
theorem forced_kill (hp : l.Prime) {D : Rules} {M : Model l}
    (hs : Sat D M) {c : F → H M.Q} (hc : Coc M.φ c) (hk : Kills D c)
    {w : F} (hw : Forced l D w) : c w = 0 := by
  obtain ⟨A,hfg,ha⟩ := coc_fg hc
  apply lp.ext
  funext x
  change c w x = 0
  by_contra hne
  have hn : (⟨c w x,ha w x⟩ : A) ≠ 0 := fun h => hne (congrArg Subtype.val h)
  obtain ⟨k,f,hf⟩ := detect hp A hfg hn
  exact hf (kill_mod hp hs hc hk hw ha f x)

end GroupBetti.MW.LO
