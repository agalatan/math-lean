-- burnside-5/Burnside5/Pentagon/OrbitProduct.lean
import Burnside5.Pentagon.RootInvariant
import Burnside5.Pentagon.Braid

/-! A one-letter test on the original pair map, including central obstructions. -/
namespace Pentagon.Period
open Realization Primitive Commuting Function
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G]

def walk (p : (G × G) × G) : (G × G) × G :=
  (T p.1, p.2 * p.1.1⁻¹)

private def inverted := ev five (flip (x,y))

private theorem invertedRoot (v : B) : inverted (rootMap v) = rootMap (inverted v) := by
  have E : inverted.comp rootMap = rootMap.comp inverted := by
    apply hom_ext <;>
      simp only [inverted,rootMap,MonoidHom.comp_apply,ev_x,ev_y,R,flip,map_mul,map_inv,
        map_pow,mul_inv_rev,inv_inv,← inv_pow,mul_assoc]
  exact DFunLike.congr_fun E v

private theorem invertedTwice (v : B) : inverted (inverted v) = v := by
  have E : inverted.comp inverted = MonoidHom.id B := by
    apply hom_ext <;>
      simp only [inverted,MonoidHom.comp_apply,ev_x,ev_y,flip,map_inv,inv_inv,MonoidHom.id_apply]
  exact DFunLike.congr_fun E v

private theorem em_root_sq (v : B) :
    emb (rootMap (rootMap v)) = c * emb (inverted v) * c⁻¹ := by
  have E : act (rootMap (rootMap v)) = inverted v := by
    have e := congrArg (fun p => ev five p v) (R2F five (x,y))
    change ev five (R (R (F (x,y)))) v = inverted v at e
    rw [evR,MonoidHom.comp_apply,evR five (F (x,y)),MonoidHom.comp_apply] at e
    exact e
  rw [← E, em_act]
  group

private def halfWord : ℕ → B
  | 0 => 1
  | n+1 => (x*y⁻¹) * rootMap (rootMap (halfWord n))

private theorem halfEven (n : ℕ) :
    emb (halfWord (2*n)) =
    ((a * (k a s)⁻¹ * c) * (a⁻¹ * (k a s) * c)) ^ n * ((c^2)^n)⁻¹ := by
  induction n with
  | zero => simp [halfWord]
  | succ n ih =>
    rw [Nat.mul_succ,halfWord,map_mul,em_root_sq,halfWord,map_mul inverted,
      invertedRoot,invertedRoot,map_mul emb (inverted _) _,em_root_sq,invertedTwice,ih]
    simp only [inverted,ev_x,ev_y,flip,map_mul,map_inv,em_x,em_y,marked_eq,inv_inv]
    rw [pow_succ' _ n,pow_succ (c^2) n]
    unfold a
    group

private def over (p : G × G) := R (rev p)

private theorem next (h : Five G) (p : G × G) : over (T p) = R (over p) := by
  have e := congrArg rev (change_R (rev p))
  rw [rev_ok h, undo h] at e
  exact congrArg R e

private theorem stepTwo (h : Five G) (p : G × G) :
    ev h (over p) (x * y⁻¹) = p.1⁻¹ * (T p).1⁻¹ := by
  simp only [over,R,rev,T,map_mul,map_inv,ev_x,ev_y]
  have e : (p.2^2)⁻¹ * (p.2^2)⁻¹ = p.2 := by rw [←pow_two,inv_pow,fourth h,inv_inv]
  have f : ((p.1 * p.2)^2)⁻¹ = (p.1 * p.2)^3 := by
    rw [inv_eq_iff_mul_eq_one,←pow_add]
    exact h _
  rw [fourth h,inv_inv,f,← mul_assoc,← mul_assoc,e]
  simp only [pow_succ,pow_zero,one_mul]
  group

private theorem walkWord (h : Five G) (n : ℕ) (p : G × G) (v : G) :
    (walk^[2*n] (p,v)).2 = v * ev h (over p) (halfWord n) := by
  induction n generalizing p v with
  | zero => simp [halfWord]
  | succ n ih =>
    rw [Nat.mul_succ,iterate_add_apply]
    change (walk^[2*n] (T (T p), v * p.1⁻¹ * (T p).1⁻¹)).2 = _
    rw [ih,next h,next h,evR,MonoidHom.comp_apply,evR,MonoidHom.comp_apply,
      halfWord,map_mul,stepTwo h]
    simp only [mul_assoc,rootMap]

private theorem halfTen : halfWord 10 = (z^2)⁻¹ := by
  apply em_inj
  rw [show (10:ℕ) = 2*5 by rfl,halfEven,orbit_cancel,one_mul,map_inv,map_pow,em_z,← c_five]
  group

theorem walk20 (h : Five G) (p : G × G) (v : G) :
    walk^[20] (p,v) =
    (byConj ((ev h (rev p) z)^2) p, v * ((ev h (rev p) z)^2)⁻¹) := by
  apply Prod.ext
  · have S : Semiconj Prod.fst (walk (G:=G)) T := fun _ => rfl
    exact (S.iterate_right 20 (p,v)).trans (twentieth h p)
  · change (walk^[2*10] (p,v)).2 = v * ((ev h (rev p) z)^2)⁻¹
    rw [walkWord h,halfTen,map_inv,map_pow,over,root_invariant h]

theorem walk_exact (h : Five G) (p : G × G) (v : G) :
    walk^[20] (p,v) = (p,v) ↔ ev h (rev p) z = 1 := by
  rw [walk20 h]
  constructor
  · intro e
    have q : v * ((ev h (rev p) z)^2)⁻¹ = v := congrArg Prod.snd e
    have r := inv_eq_one.mp (mul_left_cancel (q.trans (mul_one v).symm))
    have s := fourth h (ev h (rev p) z)
    rw [r,one_pow] at s
    exact inv_eq_one.mp s.symm
  · intro e
    rw [e,one_pow,byConj_one,inv_one,mul_one]

theorem walk_all :
    (∀ p : (B × B) × B, walk^[20] p = p) ↔ g a s ^ 5 = 1 := by
  constructor
  · intro e
    have q := (walk_exact five (changePair (x,y)) 1).mp (e _)
    have E : ev five (x,y) = MonoidHom.id B := by apply hom_ext <;> simp
    rw [undo five,E,MonoidHom.id_apply] at q
    exact target.mp q
  · rintro e ⟨p,v⟩
    rw [walk_exact five,target.mpr e,map_one]

def twist (p : G × G) : G × G := ((p.2 * p.1)^2, p.1⁻¹ * p.2^2 * p.1)

theorem twist20 (h : Five G) (p : G × G) : twist^[20] p = p := by
  let f : (G × G) × G → G × G := fun q => byConj q.2 q.1
  have E : Semiconj f walk twist := by
    rintro ⟨⟨u,v⟩,t⟩
    apply Prod.ext <;> simp only [f,walk,byConj,T,twist,pow_two] <;> group
  have t := E.iterate_right 20 (p,1)
  rw [walk20 h] at t
  change byConj (1 * _) (byConj _ p) = twist^[20] (byConj 1 p) at t
  rw [one_mul,byConj_mul,inv_mul_cancel,byConj_one] at t
  exact t.symm

theorem walk100 (h : Five G) (q : (G × G) × G) : walk^[100] q = q := by
  rcases q with ⟨p,v⟩
  let w := ev h (rev p) z
  have H (n : ℕ) : ev h (rev (T^[n] p)) z = w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', T_invariant h, ih]
  have E (n : ℕ) : walk^[20*n] (p,v) = (T^[20*n] p, v * ((w^2)⁻¹)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,iterate_add_apply,ih,walk20 h,
        twentieth h,H,pow_succ _ n,mul_assoc]
  rw [show (100:ℕ) = 20*5 by rfl,E,h,hundredth h,mul_one]

private def pivot : S := (a * (k a s)⁻¹ * c) * (a⁻¹ * (k a s) * c)

private theorem em_four (v : B) :
    emb (halfWord 2 * rootMap (rootMap (rootMap (rootMap v))) * (halfWord 2)⁻¹) =
      pivot * emb v * pivot⁻¹ := by
  have E : emb (halfWord 2) = pivot * (c^2)⁻¹ := by
    simpa only [pivot,Nat.mul_one,pow_one] using halfEven 1
  rw [map_mul,map_mul,map_inv,E,em_root_sq,invertedRoot,invertedRoot,em_root_sq,invertedTwice]
  group

private theorem fixed_pivot (h : Five G) (p : G × G) (e : twist^[4] p = p) :
    ∃ f : B →* G, f marked = p.2⁻¹ ∧
      ∀ v w : B, pivot * incl v * pivot⁻¹ = incl w → f v = f w := by
  let l := ev h (over p)
  let d := l (halfWord 2)
  have E : byConj d (T^[4] p) = p := by
    let j : (G × G) × G → G × G := fun q => byConj q.2 q.1
    have H : Semiconj j walk twist := by
      rintro ⟨⟨u,v⟩,t⟩
      apply Prod.ext <;> simp only [j,walk,byConj,T,twist,pow_two] <;> group
    have S : Semiconj Prod.fst (walk (G:=G)) T := fun _ => rfl
    have H4 := H.iterate_right 4 (p,1)
    have H2 : (walk^[4] (p,1)).2 = d := by rw [show (4:ℕ)=2*2 by rfl,walkWord h,one_mul]
    change byConj (walk^[4] (p,1)).2 (walk^[4] (p,1)).1 = twist^[4] (byConj 1 p) at H4
    rw [H2, S.iterate_right 4 (p,1), byConj_one,e] at H4
    exact H4
  have P : byConj d (R (R (R (R (over p))))) = over p := by
    have O (q : G × G) : over (byConj d q) = byConj d (over q) := by
      rw [over,over,← R_conj d (rev q)]
      congr 1
      apply Prod.ext <;> simp only [byConj,rev,pow_two] <;> group
    have M : Semiconj (over (G:=G)) T R := next h
    have e' := congrArg over E
    rw [O,M.iterate_right 4 p] at e'
    exact e'
  refine ⟨l.comp transport.toMonoidHom, ?_, ?_⟩
  · rw [MonoidHom.comp_apply,toMH,transport_marked]
    exact (ev_y h (over p)).trans (fourth h p.2)
  intro v w eq
  have t (r : B) : emb (transport r) = incl r := by
    change incl (transport⁻¹ (transport r)) = _
    rw [← MulAut.mul_apply,inv_mul_cancel,MulAut.one_apply]
  have F : halfWord 2 * rootMap (rootMap (rootMap (rootMap (transport v)))) *
        (halfWord 2)⁻¹ = transport w := by
    apply em_inj
    rw [em_four,t,t,eq]
  change l (transport v) = l (transport w)
  rw [← F,map_mul,map_mul,map_inv]
  have J := congrArg (fun q => ev h q (transport v)) P
  change ev h (byConj d (R (R (R (R (over p)))))) (transport v) = _ at J
  rw [eval_byConj,evR,MonoidHom.comp_apply,evR h,MonoidHom.comp_apply,
    evR h,MonoidHom.comp_apply,evR h,MonoidHom.comp_apply] at J
  exact J.symm

private def neighbor := x * y * x⁻¹
private def residue := neighbor * y * neighbor * y⁻¹ * neighbor⁻¹ * y⁻¹

private theorem braid_form :
    ∃ r : B, pivot = incl r * (incl residue * s^2) * (incl r)⁻¹ := by
  obtain ⟨d,E⟩ := orbit_conj
  have v4 : u a s 4 = incl neighbor * s := by
    have e : u a s 4 = u a s (-1) := by rw [show (4:ℤ) = -1+5 by decide,u_period cover]
    rw [e,u_neg_one cover.toShear,neighbor,map_mul,map_mul,map_inv]
  have v1 : u a s 1 = (incl y)⁻¹ * s := u_one cover.toShear
  have N : beta neighbor = neighbor := by simp only [neighbor,map_mul,map_inv,beta_x,beta_y]; group
  have Z : beta residue = residue := by simp only [residue,map_mul,map_inv,N,beta_y]
  have eq (w : B) (h : beta w = w) : Commute s (incl w) := by
    have z := incl_beta w
    rw [h,MulAut.conj_apply] at z
    exact (mul_inv_eq_iff_eq_mul.mp z)
  have w : (incl neighbor * s) * ((incl y)⁻¹ * s)⁻¹ *
      (incl neighbor * s) * ((incl y)⁻¹ * s) * (incl neighbor * s)⁻¹ *
      ((incl y)⁻¹ * s) = incl residue * s^2 := by
    have I := (eq y beta_y).inv_right.eq
    have J := (eq neighbor N).inv_right.eq
    simp only [residue,map_mul,map_inv,mul_inv_rev,inv_inv]
    calc
      _ = incl neighbor * incl y * incl neighbor * (s * (incl y)⁻¹) *
          (incl neighbor)⁻¹ * (incl y)⁻¹ * s := by group
      _ = _ := by
        rw [I,← mul_assoc _ (incl y)⁻¹ s,mul_assoc _ s (incl neighbor)⁻¹,J,← mul_assoc _ (incl neighbor)⁻¹,
          mul_assoc _ s (incl y)⁻¹,I]
        simp only [pow_two,mul_assoc]
  refine ⟨d.left, ?_⟩
  rw [pivot,E,v4,v1,w]
  obtain ⟨n,en⟩ := cyclic d.right
  have ed : incl d.left * s^n = d := by
    rw [s,← map_pow,← en]
    exact SemidirectProduct.inl_left_mul_inr_right d
  have H := ((eq residue Z).mul_right ((Commute.refl s).pow_right 2)).pow_left n
  conv => lhs; rw [← ed]
  rw [mul_assoc (incl d.left),H.eq]
  group

theorem twist_four (h : Five G) (p : G × G) (e : twist^[4] p = p) : p.2 = 1 := by
  obtain ⟨f,H,W⟩ := fixed_pivot h p e
  obtain ⟨r,E⟩ := braid_form
  have act_eq (v : B) : f v = f (residue * beta (beta v) * residue⁻¹) := by
    have e0 : f (r*v*r⁻¹) = f (r*(residue * beta (beta v) * residue⁻¹)*r⁻¹) := by
      apply W
      simp only [E,map_mul incl,map_inv incl,← incl_beta,MulAut.conj_apply,pow_two]
      group
    rw [map_mul,map_mul,map_mul f (r*_),
      map_mul f r (residue * beta (beta v) * residue⁻¹)] at e0
    exact mul_left_cancel (mul_right_cancel e0)
  have Y : Commute (f residue) (f y) := by
    have l := act_eq y
    rw [beta_y,beta_y,map_mul,map_mul,map_inv] at l
    exact mul_inv_eq_iff_eq_mul.mp l.symm
  have P : Commute (f residue) (f neighbor) := by
    have N : beta neighbor = neighbor := by simp only [neighbor,map_mul,map_inv,beta_x,beta_y]; group
    have l := act_eq neighbor
    rw [N,N,map_mul,map_mul,map_inv] at l
    exact mul_inv_eq_iff_eq_mul.mp l.symm
  have R : f residue * f x = f x * f y^2 * f residue := by
    have l := act_eq (x*y^2)
    have j : beta (beta (x*y^2)) = x := by simp only [map_mul,map_pow,map_inv,beta_x,beta_y]; group
    rw [j,map_mul,map_pow,map_mul,map_mul,map_inv] at l
    exact mul_inv_eq_iff_eq_mul.mp l.symm
  have y0 : f y = 1 := by
    apply braid_obstruction h (f x) (f y)
    · simpa only [residue,neighbor,map_mul,map_inv] using Y
    · simpa only [residue,neighbor,map_mul,map_inv] using P
    · simpa only [residue,neighbor,map_mul,map_inv] using R
  apply inv_eq_one.mp
  rw [← H, marked, MulAut.conj_apply, pow_two, MulAut.mul_apply, P_y]
  simp [Primitive.p,y0]

#print axioms twist_four
#print axioms twist20
#print axioms walk100
#print axioms walk20
#print axioms walk_all
end Pentagon.Period
