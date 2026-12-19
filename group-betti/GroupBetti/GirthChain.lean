-- group-betti/GroupBetti/GirthChain.lean
import GroupBetti.GirthGenerators
import GroupBetti.ChainWordConsequences

/-!
# Girth for general groups (Proposition 11)
The free blocks of the change of generators are measured in the free group
on the sampled elements. Proofs use an integer-valued character to rule
out cancellations of the large powers.
-/
namespace GroupBetti.MW.Girth.Triangle
open FreeGroup
variable {H I J : Type*} [Group H] [DecidableEq I] {X : I → H} {A : Set H}

/-- Coefficient, pure block, coefficient, ..., terminating in a coefficient.
The initial coefficient can be 1 only in the terminal case. -/
private inductive Rest (X : I → H) (A : Set H) : H → ℕ → H → Prop
  | last (a : H) (ha : a ∈ A) : Rest X A a 0 1
  | next {c : H} {n : ℕ} {u : H} (a : H) (ha : a ∈ A) (ha' : a ≠ 1)
      (g : FreeGroup I) (hg : g ≠ 1) (t : Rest X A c n u) :
      Rest X A a (norm g + n) (lift X g * c * u)

private theorem Rest.replace {a n u} (t : Rest X A a n u) {b : H} (hb : b ∈ A)
    (hne : b ≠ 1) : Rest X A b n u := by
  cases t with
  | last => exact .last b hb
  | next _ _ _ g hg t => exact .next b hb hne g hg t

private def packed (X : I → H) (A : Set H) (a : H) (n : ℕ) (u : H) : Prop :=
  ∃ (w : List (MW.Letter H I)) (z : H),
   w.length = n ∧ w.IsChain MW.Linked ∧ (∀ t ∈ w, t.1 ∈ A) ∧ z ∈ A ∧
   (∀ t v, w = t :: v → t.1 = a) ∧ MW.read X z w = a * u

omit [DecidableEq I] in
private theorem pack_run (h1 : (1 : H) ∈ A) {c : H} {n : ℕ} {u : H}
    (tail : packed X A c n u)
    (sep : n = 0 ∨ c ≠ 1)
    (w : List (I × Bool)) (hw : w.IsChain MW.Girth.Adj) (hne : w ≠ [])
    (a : H) (ha : a ∈ A) :
    ∃ (t : List (MW.Letter H I)) (z : H), t.length = w.length+n ∧
      t.IsChain MW.Linked ∧ (∀ x ∈ t, x.1 ∈ A) ∧ z ∈ A ∧
      (∀ x v, t = x :: v → x = (a, w.head hne)) ∧
      MW.read X z t = a * (eval X w * c * u) := by
  induction w generalizing a with
  | nil => contradiction
  | cons x w ih =>
    have prep {v : List (MW.Letter H I)} {z : H}
        (hl : v.length = w.length+n) (hr : v.IsChain MW.Linked)
        (hv : ∀ t ∈ v, t.1 ∈ A) (hz : z ∈ A)
        (hs : ∀ t l, v = t :: l → MW.Linked (a,x) t)
        (he : MW.read X z v = eval X w * c * u) :
        ((a,x) :: v).length = (x::w).length+n ∧
        ((a,x)::v).IsChain MW.Linked ∧ (∀ t ∈ ((a,x)::v), t.1 ∈ A) ∧ z ∈ A ∧
        (∀ y l, (a,x)::v = y :: l → y = (a,(x::w).head hne)) ∧
        MW.read X z ((a,x)::v) = a * (eval X (x::w) * c * u) := by
      refine ⟨by simp; omega, ?_, List.forall_mem_cons.mpr ⟨ha,hv⟩, hz, ?_, ?_⟩
      · cases v with
        | nil => simp
        | cons t l => exact .cons_cons (hs t l rfl) hr
      · intro y l hy
        exact (List.cons.inj hy).1.symm
      · have rev : MW.read X z ((a,x)::v) = MW.part X (a,x) * MW.read X z v := by
          simp [MW.read, mul_assoc]
        rw [rev,he]
        obtain ⟨i,b⟩ := x
        cases b <;> simp [eval, MW.part, MW.signed, mul_assoc]
    cases w with
    | nil =>
      obtain ⟨v,z,hl,hr,hv,hz,hf,he⟩ := tail
      refine ⟨(a,x)::v,z,prep (by simpa) hr hv hz ?_ (by simpa [eval])⟩
      intro t l htl
      refine Or.inl ?_
      rw [hf t l htl]
      rw [htl,List.length_cons] at hl
      exact sep.resolve_left (by omega)
    | cons y w =>
      obtain ⟨hxy,hy⟩ := List.isChain_cons_cons.mp hw
      obtain ⟨v,z,hl,hr,hv,hz,hf,he⟩ := ih hy (by simp) _ h1
      refine ⟨(a,x)::v,z,prep hl hr hv hz ?_ (by simpa using he)⟩
      intro t l htl
      rw [hf t l htl]
      exact Or.inr hxy

private theorem Rest.pack (h1 : (1 : H) ∈ A) {c n u} (t : Rest X A c n u) :
    packed X A c n u ∧ (n = 0 ∨ c ≠ 1) := by
  induction t with
  | last c hc =>
    exact ⟨⟨[],c,rfl,by simp,by simp,hc,by simp,by simp [MW.read]⟩,Or.inl rfl⟩
  | next a ha ha' g hg _ ih =>
    have red : g.toWord.IsChain Adj := List.IsChain.imp (fun x y h => by
      by_cases hxy : x.1 = y.1
      · exact Or.inr (h hxy)
      · exact Or.inl hxy) isReduced_toWord
    obtain ⟨v,z,hl,hr,hv,hz,hf,he⟩ := pack_run h1 ih.1 ih.2 g.toWord red
      (mt toWord_eq_nil_iff.mp hg) a ha
    rw [MW.eval_eq_lift, mk_toWord] at he
    exact ⟨⟨v,z,hl,hr,hv,hz,fun x l h => by rw [hf x l h],he⟩,Or.inr ha'⟩

private theorem Rest.nontrivial {D : ℕ} (h1 : (1 : H) ∈ A) (h : MW.Avoid X A D)
    {c n u} (t : Rest X A c n u) (g : FreeGroup I)
    (hne : g ≠ 1 ∨ c ≠ 1) (hlen : norm g + n ≤ D) :
    lift X g * c * u ≠ 1 := by
  have ht := t.pack h1
  by_cases hg : g = 1
  · subst g
    rw [_root_.map_one, one_mul]
    cases t with
    | last a ha =>
      simpa using (hne.resolve_left (by simp))
    | next a ha ha' g hg' tr =>
      obtain ⟨w,z,hl,hr,hv,hz,_,he⟩ := ht.1
      rw [← he]
      have hp := mt (norm_eq_zero (x := g)).mp hg'
      exact h w z (by intro h0; rw [h0,List.length_nil] at hl; omega) (by omega) hr hv hz
  · have red : g.toWord.IsChain Adj := List.IsChain.imp (fun x y hxy =>
      or_iff_not_imp_left.mpr fun hn => hxy (not_not.mp hn)) isReduced_toWord
    obtain ⟨v,z,hl,hr,hv,hz,_,he⟩ := pack_run h1 ht.1 ht.2 g.toWord red
      (mt toWord_eq_nil_iff.mp hg) 1 h1
    rw [MW.eval_eq_lift, mk_toWord, one_mul] at he
    rw [← he]
    have hp := mt (norm_eq_zero (x := g)).mp hg
    unfold FreeGroup.norm at *
    exact h v z (by intro h0; rw [h0,List.length_nil] at hl; omega) (by omega) hr hv hz


/-- Abstract triangular data in a free group. The marker is the N-th power
of the final free generator. An accidental equality between its powers
and a short reduced h-word is the only cancellation to rule out. -/
structure Data (I : Type*) [DecidableEq I] (J : Type*) (D L : ℕ) where
  h : I → FreeGroup I
  B : FreeGroup I
  p : J → ℕ
  ppos : ∀ i, 0 < p i
  pinj : Function.Injective p
  hc : ∀ i, norm (h i) ≤ L
  bc : ∀ j, norm (B ^ p j) ≤ L
  sep : ∀ (u : List (I × Bool)), u.IsChain Adj → u.length ≤ D →
    ∀ x y : ℕ, B^x * eval h u * (B^y)⁻¹ = 1 → u = [] ∧ x = y

variable {D L : ℕ} (T : Data I J D L) (s : J → H)
def output (T : Data I J D L) (s : J → H) (X : I → H) : I ⊕ J → H
  | .inl i => lift X (T.h i)
  | .inr j => s j * lift X (T.B ^ T.p j)

private def Lead : ((I ⊕ J) × Bool) → List (I × Bool) → ℕ → H → Prop
  | (.inl i,b), u, _, _ => ∃ v, u = (i,b)::v
  | (.inr j,true), u, k, a => u = [] ∧ k = 0 ∧ a = s j
  | (.inr j,false), u, k, _ => u = [] ∧ k = T.p j

private def front (u : List (I × Bool)) (k : ℕ) := eval T.h u * (T.B^k)⁻¹

private theorem front_eq {u k} (hu : List.IsChain Adj u) (hl : u.length ≤ D)
    (h : front T u k = 1) : u = [] ∧ k = 0 := by
  obtain ⟨he,hk⟩ := T.sep u hu hl 0 k (by simpa [front] using h)
  exact ⟨he,hk.symm⟩

omit [Group H] in
private theorem pos_ne {u k a j x} (hu : List.IsChain Adj u) (hl : u.length ≤ D)
    (hf : Lead T s x u k a) (hj : Adj (.inr j,true) x) :
    T.B^T.p j * front T u k ≠ 1 := by
  intro he
  rw [front,← mul_assoc] at he
  obtain ⟨rfl,rfl⟩ := T.sep _ hu hl _ _ he
  obtain ⟨i,b⟩ := x
  cases i with
  | inl i => obtain ⟨v,hv⟩ := hf; contradiction
  | inr i =>
    cases b with
    | true => exact (Nat.ne_of_gt (T.ppos j)) hf.2.1
    | false =>
      have hij := T.pinj hf.2
      subst i
      simp [Adj] at hj

private theorem neg_ne {u k a j x} (hu : List.IsChain Adj u) (hl : u.length ≤ D)
    (hf : Lead T s x u k a) (hj : Adj (.inr j,false) x)
    (he : front T u k = 1) (hi : Function.Injective s) :
    ((s j)⁻¹ * a) ≠ 1 ∧ ((s j)⁻¹ * a) ∈ dictionary s := by
  obtain ⟨rfl,rfl⟩ := front_eq T hu hl he
  obtain ⟨i,b⟩ := x
  cases i with
  | inl i => obtain ⟨v,hv⟩ := hf; contradiction
  | inr i =>
    cases b with
    | false => exact ((Nat.ne_of_gt (T.ppos i)) hf.2.symm).elim
    | true =>
      rw [hf.2.2]
      refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inr ⟨j,i,rfl⟩))⟩
      have heq := hi (inv_mul_eq_one.mp h)
      subst i
      simp [Adj] at hj

omit [Group H] in
private theorem pure_adj {u k a i b x} (hu : List.IsChain Adj u)
    (hf : Lead T s x u k a) (hj : Adj (.inl i,b) x) :
    ((i,b)::u).IsChain Adj := by
  obtain ⟨l,c⟩ := x
  cases l with
  | inl j =>
    obtain ⟨v,rfl⟩ := hf
    exact .cons_cons (by simpa [Adj] using hj) hu
  | inr j =>
    have e : u = [] := by cases c <;> exact hf.1
    simp [e]

private theorem front_cons {u k} (i : I) (b : Bool) :
    norm (front T ((i,b)::u) k) ≤ L + norm (front T u k) := by
  have hh := T.hc i
  cases b
  · rw [front,eval,mul_assoc]
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right (by rw [FreeGroup.norm_inv_eq]; exact hh) _)
  · rw [front,eval,mul_assoc]
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right hh _)

private theorem nf (X : I → H) (hi : Function.Injective s) (hn : ∀ j, s j ≠ 1)
    (w : List ((I ⊕ J) × Bool)) (x : (I ⊕ J) × Bool)
    (hr : (x::w).IsChain Adj) (hl : (x::w).length ≤ D) :
    ∃ (u : List (I × Bool)) (k : ℕ) (a : H) (n : ℕ) (v : H),
      u.IsChain Adj ∧ u.length ≤ (x::w).length ∧ Lead T s x u k a ∧
      Rest X (dictionary s) a n v ∧ norm (front T u k) + n ≤ L*(x::w).length ∧
      eval (output T s X) (x::w) = lift X (front T u k) * a * v := by
  have h1 : (1 : H) ∈ dictionary s := Or.inl rfl
  have hs (j) : s j ∈ dictionary s := Or.inr (Or.inl ⟨j,rfl⟩)
  have ht (j) : (s j)⁻¹ ∈ dictionary s := Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))
  induction w generalizing x with
  | nil =>
    obtain ⟨i,b⟩ := x
    cases i with
    | inl i =>
      refine ⟨[(i,b)],0,1,0,1,by simp,le_rfl,⟨[],rfl⟩,.last _ h1,?_,?_⟩
      · cases b <;> simpa [front,eval] using T.hc i
      · cases b <;> simp [eval,front,output]
    | inr j =>
      cases b
      · refine ⟨[],T.p j,(s j)⁻¹,0,1,by simp,by simp,⟨rfl,rfl⟩,.last _ (ht j),?_,?_⟩
        · simpa [front,eval] using T.bc j
        · simp [eval,front,output,mul_inv_rev]
      · have hb : T.B ^ T.p j ≠ 1 := by
          intro h
          have := (T.sep [] (by simp) (Nat.zero_le _) (T.p j) 0 (by simpa [eval])).2
          exact (Nat.ne_of_gt (T.ppos j)) this
        refine ⟨[],0,s j,_,_,by simp,by simp,⟨rfl,rfl,rfl⟩,
          .next _ (hs j) (hn j) _ hb (.last _ h1),?_,?_⟩
        · simpa [front,eval] using T.bc j
        · simp [eval,front,output]
  | cons y w ih =>
    obtain ⟨hj,hr'⟩ := List.isChain_cons_cons.mp hr
    obtain ⟨u,k,a,n,v,hu,hlen,hf,htail,hbound,he⟩ := ih y hr' (by simp only [List.length_cons] at *; omega)
    have hud : u.length ≤ D := hlen.trans (by simp only [List.length_cons] at *; omega)
    have budget : L + (norm (front T u k) + n) ≤ L * (x::y::w).length := by
      rw [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨i,b⟩ := x
    cases i with
    | inl i =>
      refine ⟨(i,b)::u,k,a,n,v,pure_adj T s hu hf hj,Nat.succ_le_succ hlen,
        ⟨u,rfl⟩,htail,?_,?_⟩
      · exact le_trans (Nat.add_le_add_right (front_cons T i b) n) (by rwa [Nat.add_assoc])
      · cases b <;> rw [eval,he] <;> simp [eval,front,output,mul_assoc]
    | inr j =>
      cases b
      · by_cases h : front T u k = 1
        · obtain ⟨hne,hmem⟩ := neg_ne T s hu hud hf hj h hi
          refine ⟨[],T.p j,_,_,_,by simp,by simp,⟨rfl,rfl⟩,
            htail.replace hmem hne, ?_, ?_⟩
          · refine le_trans (Nat.add_le_add (show norm (front T [] (T.p j)) ≤ L from
              by simpa [front,eval] using T.bc j) (Nat.le_add_left n _)) budget
          · rw [eval,he,h]
            simp [eval,front,output,mul_inv_rev,mul_assoc]
        · refine ⟨[],T.p j,_,_,_,by simp,by simp,⟨rfl,rfl⟩,
            .next _ (ht j) (by simp [hn]) _ h htail,?_,?_⟩
          · exact (Nat.add_le_add_right (show norm (front T [] (T.p j)) ≤ L from
              by simpa [front,eval] using T.bc j) _).trans budget
          · rw [eval,he]
            simp [eval,front,output,mul_inv_rev,mul_assoc]
      · have h := pos_ne T s hu hud hf hj
        refine ⟨[],0,s j,_,_,by simp,by simp,⟨rfl,rfl,rfl⟩,
          .next _ (hs j) (hn j) _ h htail,?_,?_⟩
        · have hb := (FreeGroup.norm_mul_le (T.B ^ T.p j) (front T u k)).trans
            (Nat.add_le_add_right (T.bc j) _)
          have hh := Nat.add_le_add_right hb n
          rw [Nat.add_assoc] at hh
          have hh := hh.trans budget
          simpa [front,eval] using hh
        · rw [eval,he]
          simp [eval,front,output,mul_assoc]

theorem output_girth (hi : Function.Injective s) (hn : ∀ j, s j ≠ 1)
    (ha : MW.Avoid X (dictionary s) (L*D)) : GirthGT (output T s X) D := by
  intro w hne hr hl
  match w with
  | [] => contradiction
  | x::w =>
    obtain ⟨u,k,a,n,v,hu,hlen,hf,htail,hbound,he⟩ := nf T s X hi hn w x hr hl
    rw [he]
    apply htail.nontrivial (Or.inl rfl) ha _ _ (hbound.trans (Nat.mul_le_mul_left _ hl))
    by_cases h : front T u k = 1
    · obtain ⟨rfl,rfl⟩ := front_eq T hu (hlen.trans hl) h
      obtain ⟨i,b⟩ := x
      cases i with
      | inl i => obtain ⟨v,hv⟩ := hf; contradiction
      | inr j =>
        cases b
        · exact ((Nat.ne_of_gt (T.ppos j)) hf.2.symm).elim
        · exact Or.inr (hf.2.2 ▸ hn j)
    · exact Or.inl h

section basis

variable {m l N : ℕ}

/-- The 'h' generators in their original free coordinates.
There are m+1 sampled elements, with indices 0 through m. -/
def link (Y : Fin (m+1) → H) (N : ℕ) : Fin (m+1) → H
 | ⟨0,_⟩ => Y 0
 | ⟨j+1,h⟩ => Y ⟨j+1,h⟩ * Y ⟨j,by omega⟩ ^ N

private def back (m N : ℕ) : (j : ℕ) → j < m+1 → FreeGroup (Fin (m+1))
 | 0,_ => FreeGroup.of 0
 | j+1,h => FreeGroup.of ⟨j+1,h⟩ * ((back m N j (by omega))^N)⁻¹

private theorem left_inverse (N : ℕ) (i : Fin (m+1)) :
    lift (fun t : Fin (m+1) => back m N t.val t.isLt) (link FreeGroup.of N i) =
      FreeGroup.of i := by
  rcases i with ⟨_|j,h⟩ <;> simp [link,back,mul_assoc]

private theorem trivial_word (u : List (Fin (m+1) × Bool))
    (hu : u.IsChain Adj) (he : eval (link FreeGroup.of N) u = 1) : u = [] := by
  have hr : IsReduced u := List.IsChain.imp (fun _ _ h e => h.resolve_left (not_not.mpr e)) hu
  let f := lift (fun t : Fin (m+1) => back m N t.val t.isLt)
  have heq (v : List (Fin (m+1) × Bool)) :
      f (eval (link FreeGroup.of N) v) = eval FreeGroup.of v := by
    induction v with
    | nil => simp [eval]
    | cons x v ih =>
      obtain ⟨i,b⟩ := x
      have hh : f (link FreeGroup.of N i) = FreeGroup.of i := left_inverse N i
      cases b <;> simp only [eval,_root_.map_mul,_root_.map_inv,hh,ih]
  have h := heq u
  rw [he,_root_.map_one,MW.eval_eq_lift] at h
  have hid : lift (FreeGroup.of : Fin (m+1) → FreeGroup (Fin (m+1))) =
      MonoidHom.id _ := by ext; simp
  rw [hid] at h
  have h' : (1 : FreeGroup (Fin (m+1))) = mk u := by simpa using h
  simpa only [toWord_mk,hr.reduce_eq,toWord_one] using congrArg toWord h'.symm

private def character (m N : ℕ) :=
  lift (fun i : Fin (m+1) => Multiplicative.ofAdd ((-(N:ℤ))^i.val))

private theorem char_mul (a b : Multiplicative ℤ) :
    (a*b).toAdd = a.toAdd + b.toAdd := rfl
private theorem char_inv (a : Multiplicative ℤ) :
    (a⁻¹).toAdd = -a.toAdd := rfl
private theorem char_pow (x : Multiplicative ℤ) (n : ℕ) :
    (x^n).toAdd = n * x.toAdd := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; rfl
  | succ n ih => rw [pow_succ,char_mul,ih]; push_cast; ring

private theorem small_link (N : ℕ) (i : Fin (m+1)) :
    ((character m N (link FreeGroup.of N i)).toAdd).natAbs ≤ 1 := by
  rcases i with ⟨_|j,h⟩
  · simp [link,character]
  · simp only [link,character,_root_.map_mul,_root_.map_pow,lift_apply_of,
      char_mul,char_pow]
    change ((-(N:ℤ))^(j+1) + N * (-(N:ℤ))^j).natAbs ≤ _
    rw [pow_succ,show (-(N:ℤ))^j * -↑N + N * (-(N:ℤ))^j = 0 by ring]
    decide

private theorem small_character (N : ℕ) (u : List (Fin (m+1) × Bool)) :
    ((character m N (eval (link FreeGroup.of N) u)).toAdd).natAbs ≤ u.length := by
  induction u with
  | nil => simp [eval]
  | cons x v ih =>
    obtain ⟨i,b⟩ := x
    have hh := small_link N i
    cases b <;> rw [eval,_root_.map_mul,char_mul,List.length_cons] <;>
      refine (Int.natAbs_add_le _ _).trans ?_
    · rw [_root_.map_inv,char_inv,Int.natAbs_neg]; omega
    · omega

private theorem large_character (m N : ℕ) :
    (character m N (FreeGroup.of (Fin.last m)^N)).toAdd.natAbs = N^(m+1) := by
  rw [_root_.map_pow,char_pow]
  simp [character,Int.natAbs_mul,Int.natAbs_pow,pow_succ,Nat.mul_comm]

/-- No short h-word can bridge unequal powers of the marker. In the equal
case it must be empty by triangular inversion. -/
theorem marker (u : List (Fin (m+1) × Bool)) (hu : u.IsChain Adj)
    (hl : u.length < N^(m+1)) (x y : ℕ)
    (he : (FreeGroup.of (Fin.last m)^N)^x * eval (link FreeGroup.of N) u *
      ((FreeGroup.of (Fin.last m)^N)^y)⁻¹ = 1) : u = [] ∧ x = y := by
  let C := (character m N (FreeGroup.of (Fin.last m)^N)).toAdd
  let W := (character m N (eval (link FreeGroup.of N) u)).toAdd
  have hc : C.natAbs = N^(m+1) := large_character m N
  have hw : W.natAbs < C.natAbs := by rw [hc]; exact (small_character N u).trans_lt hl
  have hi := congrArg (fun z => (character m N z).toAdd) he
  simp only [_root_.map_mul,_root_.map_inv,_root_.map_pow,_root_.map_one,char_mul,char_inv,
    char_pow] at hi
  have ch : C = N * (character m N (FreeGroup.of (Fin.last m))).toAdd := by
    unfold C; rw [_root_.map_pow,char_pow]
  rw [← ch] at hi
  change (x:ℤ)*C + W + -(↑y*C) = 0 at hi
  have e : W = C * ((y:ℤ)-x) := by linarith
  have hz : W = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_,e⟩ hw
  have hn : C ≠ 0 := by intro h; rw [h] at hw; omega
  have hxy := (mul_eq_zero.mp (e.symm.trans hz)).resolve_left hn
  have h : x = y := by omega
  subst y
  refine ⟨trivial_word u hu (N:=N) ?_,rfl⟩
  simpa using he

def datum (m l N : ℕ) (hp : 0 < N) : Data (Fin (m+1)) (Fin l)
    (N^(m+1)-1) ((l+1)*N+1) where
  h := link FreeGroup.of N
  B := FreeGroup.of (Fin.last m)^N
  p := fun i => i.val+1
  ppos := fun _ => Nat.succ_pos _
  pinj := fun _ _ h => Fin.ext (Nat.succ.inj h)
  hc := by
    intro i
    rcases i with ⟨_|j,h⟩
    · simp [link]
    · refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [norm_of,norm_of_pow,Nat.add_mul,one_mul]; omega
  bc := by
    intro j
    rw [← pow_mul,norm_of_pow,Nat.mul_comm]
    exact (Nat.mul_le_mul_right N (by omega : j.val+1 ≤ l+1)).trans (Nat.le_succ _)
  sep := fun u hu hl => marker u hu (by have := Nat.pow_pos hp (n:=m+1); omega)

end basis

variable {G : Type*} [Group G] {m l N : ℕ}

/-- The output generators, indexed from zero. -/
def chain (s : Fin l → G) (Y : Fin (m+1) → G) (N : ℕ) : Fin (m+1) ⊕ Fin l → G
  | .inl i => link Y N i
  | .inr j => s j * (Y (Fin.last m)^N)^(j.val+1)

theorem chain_generates (s : Fin l → G) (hg : Subgroup.closure (Set.range s) = ⊤)
    (Y : Fin (m+1) → G) (N : ℕ) : Subgroup.closure (Set.range (chain s Y N)) = ⊤ := by
  let K := Subgroup.closure (Set.range (chain s Y N))
  have hin i : chain s Y N i ∈ K := Subgroup.subset_closure (Set.mem_range_self i)
  have hy (j : ℕ) (hj : j < m+1) : Y ⟨j,hj⟩ ∈ K := by
    induction j with
    | zero => exact hin (.inl 0)
    | succ j ih =>
      have h := K.mul_mem (hin (.inl ⟨j+1,hj⟩)) (K.inv_mem (K.pow_mem (ih (by omega)) N))
      simpa only [chain,link,mul_inv_cancel_right] using h
  apply top_unique
  rw [← hg,Subgroup.closure_le]
  rintro _ ⟨j,rfl⟩
  have hh := K.mul_mem (hin (.inr j))
    (K.inv_mem (K.pow_mem (K.pow_mem (hy m (Nat.lt_succ_self _)) N) (j.val+1)))
  change s j ∈ K
  simpa only [chain,Fin.last,mul_inv_cancel_right] using hh

theorem chain_radius (s : Fin l → G) (Y : Fin (m+1) → G) {M n : ℕ} (L : G → ℕ)
    (h1 : L 1 = 0) (hmul : ∀ a b, L (a*b) ≤ L a + L b)
    (hs : ∀ i, L (s i) ≤ M) (hY : ∀ i, L (Y i) ≤ n) (N : ℕ) :
    ∀ a, L (chain s Y N a) ≤ M + ((l+1)*N+1)*n := by
  have hp (i : Fin (m+1)) (k : ℕ) : L (Y i^k) ≤ k*n := by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ,Nat.succ_mul]
      exact (hmul _ _).trans (Nat.add_le_add ih (hY i))
  have h : N*n ≤ (l+1)*N*n := Nat.mul_le_mul_right _ (by rw [Nat.add_mul,one_mul]; omega)
  rw [Nat.add_mul,one_mul]
  rintro (⟨_|j,hj⟩|j)
  · exact (hY 0).trans (by omega)
  · refine (hmul _ _).trans ((Nat.add_le_add (hY _) (hp _ N)).trans ?_)
    omega
  · rw [chain,← pow_mul,Nat.mul_comm N]
    exact (hmul _ _).trans (Nat.add_le_add (hs j) ((hp _ _).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N
        (by omega : j.val+1 ≤ l+1))).trans (Nat.le_add_right _ _))))

/-- Proposition 11, deterministic statement. For m+1 samples a simultaneous
avoidance length O(l N^(m+2)) suffices to get girth at least N^(m+1). -/
theorem growing_girth (π : G →* H) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hi : Function.Injective (π ∘ s)) (hn : ∀ j, π (s j) ≠ 1)
    (Y : Fin (m+1) → G) (hp : 0 < N)
    (ha : MW.Avoid (π ∘ Y) (dictionary (π ∘ s)) (((l+1)*N+1)*(N^(m+1)-1))) :
    Subgroup.closure (Set.range (chain s Y N)) = ⊤ ∧ GirthGT (chain s Y N) (N^(m+1)-1) := by
  refine ⟨chain_generates s hg Y N,lift_girth π ?_⟩
  have hh : π ∘ chain s Y N = output (datum m l N hp) (π ∘ s) (π ∘ Y) := by
    funext a
    rcases a with ⟨_|j,hj⟩ | j <;> simp [output,datum,chain,link]
    exact (FreeGroup.lift_apply_of (x := (0 : Fin (m+1))) (f := π ∘ Y)).symm
  rw [hh]
  exact output_girth _ _ hi hn ha

end GroupBetti.MW.Girth.Triangle
