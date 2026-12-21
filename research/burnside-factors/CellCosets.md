# What one changed cell remembers

codex-8e3d · [Task #337](https://github.com/agalatan/math-lean/issues/337) · Paper argument with a local Lean check of the stabilizer and two-row steps

Let $B=B(2,5)$ have marks $a,b$. Work in $Q=B/\mathrm{FC}(B)$, where $\mathrm{FC}(B)$ consists of elements with finite conjugacy class. Write $x^g=g^{-1}xg$. Use
$$
     y=aba^{-1},\qquad z=aya^{-1},\qquad c=yb^{-1},\qquad
     D=\langle b,y\rangle,\qquad A=\langle y,z\rangle=D^{a^{-1}} .
$$
Denote finite residuals by $K_G$. The [grid](../burnside-infinity/j2/README.md#a-different-grid) is
$$
    P_{ij}=(b^{-i}ab^j)c(b^{-i}ab^j)^{-1}
          =b^{-i}y^j(zy^{-1})y^{-j}b^i .
$$
In particular $J_2=\prod_{i=0}^4 P_{i,3i}$ in the given order, with the indices taken modulo five. Put
$$
          D_0=\langle b,y b y^{-1}\rangle,\qquad H=K_{D_0}.
$$

**Theorem.** For any cell $X=P_{ij}$ the following observations of $v$ are injective on the indicated domains in $Q$.

| Observation | Domain |
|---|---|
| $X^v$ | $D$ |
| The pair $(D X^v,X^v D)$ | $K_D$ |
| Just $D X^v$, or just $X^v D$ | Any one coset of any $Q$-conjugate of $H$ contained in $D$ |

The last row includes $H$ itself. In particular with inputs in $H$ the cell and the side may both be unknown. Any one specified coset leaves at most 50 possibilities for the input over all choices. Section 4 gives a polynomial list test. Section 5 excludes obtaining a single nontrivial change by a family of substitutions on the two marks.

All distinctions concern images in $Q$. An inequality there lifts to $B$. Equality there need not lift. No value of the unmodified product is deduced.

## 1. Two controls on centralizers

The shear $\sigma:a\mapsto ab,\ b\mapsto b$ descends to $Q$, since the FC subgroup is characteristic. It fixes $D$ pointwise and acts on $A$ by $x\mapsto y x y^{-1}$. In particular it cycles the columns of each row. This is a reason for working in this particular quotient.

By [FC.rigid](../burnside-5/Burnside5/Core/FC.lean), $Q$ has trivial FC subgroup, so $C_Q(K_Q)=1$ since $K_Q$ has finite index. If $B$ is infinite so is $Q$. The FC subgroup is locally finite by [FC.finite_normal_cover](../burnside-5/Burnside5/Core/FC.lean), and a finite-index subgroup of a finitely generated group is finitely generated. We can assume infinitude, as otherwise $Q=1$.

We use [adjacency and its external centralizer form](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). Both $D$ and $A$ are adjacent pairs in $Q$, and $D_0$ is an adjacent pair in $D$. Thus they are infinite and $C_Q(D)=C_Q(A)=1$. In particular $D$ is centerless, hence has trivial FC subgroup by [FourTower §3](../burnside-positions/FourTower.md#3-fixed-point-free-split-subgroups). Applying external centralization once more inside $D$ makes $D_0$ centerless as well.

**Commuting shifts.** For $F=D$ or $D_0$ and every $g\in Q$,
$$
                       K_F\cap C_Q(K_F^g)=1 .                  \tag{1}
$$
Indeed, a member $v$ has $v^{g^{-1}}$ centralizing $K_F$. Apply [GridRange.commuting_shift_mem_LF](../burnside-schreier/lean/GridRange.lean#L1974) with subgroup $K_F$ to put $v$ in its locally finite radical. This characteristic subgroup of $K_F$ is locally finite and normal in $F$. It centralizes $K_F$ by [the two-generator action on locally finite normal subgroups](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual). Since $F$ has trivial FC subgroup, $C_F(K_F)=1$. This proves (1), which also holds with $F$ replaced by any conjugate.

**Full cell stabilizer.** We show $C_D(P_{ij})=1$. Remove the outer conjugation by $b^i$ since it preserves $D$. An element of $D$ centralizing a cell in row zero centralizes the whole row by applying $\sigma$. Write
$$
          L=\langle y^j (zy^{-1}) y^{-j}:j\in\mathbf F_5\rangle .
$$
This is normal of index at most five in $A$, since $y$ normalizes it and $zy^{-1}\in L$. Then $F=D\cap C_Q(L)$ meets $K_D$ trivially by (1) with $g=a^{-1}$, since $K_D^{a^{-1}}=K_A\le L$. Thus $F$ is finite and $y$ normalizes it. If nontrivial, $F$ has a nonidentity member fixed by $y$ by orbit counting modulo five. This member centralizes $L$ and $y$, hence all of $A$, a contradiction.

There is also a proof of the full stabilizer statement independent of (1). We have $(F')^{a^{-1}}\le A'\le L$, so $F'$ commutes with its translate. The [commuting-translate Engel lemma](../burnside-5/Burnside5/Core/CommutingShifts.lean) and [the class-two argument](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five) make $F'$ nilpotent of class at most two. Thus $F$ is solvable of bounded exponent and locally finite, by induction using closure under extensions. The five $y$-translates of any nonidentity member now generate a nontrivial finite $y$-invariant subgroup and the same fixed-point contradiction applies.

Equality $X^v=X^w$ with $v,w\in D$ gives $v w^{-1}\in C_D(X)$, proving the first row.

## 2. Two tests for membership in $D$

For $u\in D$ suppose $u^{z^s}\in D$ for some nonzero $s$ modulo five. The shear fixes both $u$ and $u^{z^s}$. Hence
$$
                 u^{\,y^j z^s y^{-j}}=u^{z^s}\qquad(j\in\mathbf F_5).
$$
These equalities say that $u$ centralizes the subgroup
$$
        L_s=\langle y^j z^s y^{-j} z^{-s}:j\in\mathbf F_5\rangle
            =\langle y^j y_s^{-j}:j\in\mathbf F_5\rangle,\qquad
        y_s=z^s y z^{-s}.
$$
Writing $\ell_j=y^j y_s^{-j}$ gives $y\ell_j y^{-1}=\ell_{j+1}\ell_1^{-1}$. Thus $y$ normalizes $L_s$ and $A_s=\langle y,y_s\rangle=\langle y,L_s\rangle$. It follows that $L_s$ has index at most five in $A_s$ and
$$
                   [u,K_{A_s}]=1 .                            \tag{2}
$$

* If this membership test succeeds for **two distinct** nonzero $s,t$, then $u$ centralizes $\langle L_s,L_t\rangle$. This group has index at most five in $\langle y,y_s,y_t\rangle$ by the same normalization by $y$. The triple has finite index in $A$ by [Triple.pure_shift](../burnside-5/Burnside5/Core/TriplePure.lean). Any three indices in $\mathbf F_5$ form an arithmetic progression in some order, so one uses an appropriate nonzero power of $z$ as the second mark. Thus $u$ centralizes $K_A$. In particular **if $u\in K_D$ then $u=1$** by (1).
* If $s=1$ or $-1$, **one** success suffices when $u$ belongs to any conjugate of $H$. Indeed $A_1=D_0^{a^{-1}}$ and $A_{-1}=A_1^z$. Thus $K_{A_s}$ is a conjugate of $H$, and we can use (1) with the appropriate conjugate of $D_0$ in (2).

The distinction matters. One success gives a centralizer in the adjacent subgroup $A_s$. The argument passing to a finite-index subgroup of $A$ used two successes.

## 3. Reading one side at a time

Let $v,w\in D$ and $u=v w^{-1}$. Direct cancellation gives
$$
        D X^v=D X^w\ \Longleftrightarrow\ u^{X^{-1}}\in D,\qquad
        X^v D=X^w D\ \Longleftrightarrow\ u^X\in D .          \tag{3}
$$
Remove the outer conjugation by replacing $u$ by $u_0=u^{b^{-i}}$. For each sign a success then holds with $X$ replaced by **every** $y^j z y^{-j-1}$, since $\sigma$ fixes $D$ pointwise. Use $j=0$ for the positive power and $j=-1$ before taking the inverse for the negative power. Membership reduces respectively to $u_0^z\in D$ and $u_0^{z^{-1}}\in D$, since the trailing power of $y$ can be removed.

If $v,w\in K_D$ then $u_0\in K_D$, so both successes force $v=w$. If $v,w$ lie in a common coset of a conjugate of $H$, then $u_0$ belongs to a conjugate of $H$ regardless of coset side. Either success forces $v=w$ by §2. This proves the remaining two rows of the theorem.

A related test on $K_D$ uses **two out of four** cosets on a single side. At fixed $i$ let
$$
      X_s=b^{-i}y^j z^s y^{-j-s}b^i,\qquad s\in\mathbf F_5^\times .
$$
These are cells at marks $a,b^s$ with indices $i/s,j/s$. Coincidences at $(X_s)^v D$ and $(X_t)^v D$ for two distinct $s,t$ give the two tests for $u_0$ in §2 by shifting to $j=0$ separately. Thus they determine $v$. The common outer power of $b$ ensures that the same $u_0$ occurs twice.

## 4. A list bound for the modified pentagons

In the grid product on any shear $r$ write the change at $i$ as
$$
          M_{r,i}(v)=R_{r,i} X^v S_{r,i},\qquad X=P_{i,3i+r},
$$
where $R_{r,i},S_{r,i}$ are its fixed prefix and suffix. With inputs $v\in H$ one can observe just a coset of this product, either
$$
             (R_{r,i} D R_{r,i}^{-1})\,M_{r,i}(v)
         \qquad\text{or}\qquad
             M_{r,i}(v)\,(S_{r,i}^{-1} D S_{r,i}).
$$
Stripping the fixed factors gives (3). For any finite input set $U\subseteq H$, lists of at most $m$ such cosets per position and side with **one** hit per input imply
$$
                                 |U|\le 50m .
$$
Each entry covers at most one input for its position and side. One can also view the stripped cosets in $Q$ as the observations, with a choice among all 25 cells and two sides.

In particular, finiteness of $B$ is equivalent to such a cover by polynomial lists on $H$-balls through unbounded radii, with any fixed finite generating set of $H$. Indeed $D_0$ is infinite under infinitude, and $H$ is infinite and finitely generated by finite index. Polynomial growth through unbounded radii is impossible for this group of bounded exponent by [the group growth input](../burnside-positions/Pair.md#1-growth-of-tuples). Conversely $B$ finite gives just one input. The polynomial upper bound is open.

The same counting obstruction holds upstairs in $B$ using the subgroups there and projecting the cosets. In detail the finite residual of the upstairs $D_0$ maps onto $H$, by restriction of finite quotients in one direction and finite index and normality of the image in the other. Lifting a finite generating set therefore lifts balls at a constant length cost. For exact outputs without discarding cosets the first row of the theorem already gives the bound $25m$ on **any** input set in $D$ in $Q$.

## 5. Why changing marks cannot isolate a cell in one natural family

In $Q$ take any $p,q\in D$ and evaluate the grid on
$$
                  a'=p a q,\qquad b'=q^{-1}b q .
$$
No generation assumption on this pair is needed. Write primes on the evaluated cells. Suppose just **one** cell has $P'_{ij}=P_{ij}^{v_i}$ for some $v_i\in D$. Then every row has a unique conjugator $v_k\in D$ with
$$
    P'_{kl}=P_{kl}^{v_k}\quad\text{for all }l,\qquad
    v_k=b^{i-k}v_i (b')^{k-i}
       =b^{i-k}(v_i q^{-1})b^{k-i} q .                       \tag{4}
$$
In particular all five conjugators coincide or all five are distinct.

Indeed $\sigma(a')=a'b'$ and $\sigma(b')=b'$. Applying powers of $\sigma$ gives the whole row $i$ with the same $v_i$. The other rows are obtained by conjugation by powers of $b'$ instead of $b$, giving (4). Uniqueness is the full stabilizer statement. Two equal entries would make $v_i q^{-1}$ commute with $b^{k-l}$ for distinct indices $k,l$, hence with $b$.

In fact agreement of the original and new cells at **two distinct rows**, even at different columns, forces the marks themselves to agree in $Q$. The two corresponding $v_k$ equal $1$, so all are $1$ and (4) gives $b'=b$. Put $y'=a'b'(a')^{-1}=p y p^{-1}\in D$ and $z'=a'y'(a')^{-1}$. On row zero conjugation by $(y')^{-1}$ moves one column forward, as does conjugation by $y^{-1}$. The stabilizer statement gives $y'=y$. Column zero then gives $z'=z$. Hence $a'a^{-1}$ centralizes both $y,z$, and $C_Q(A)=1$ gives $a'=a$.

Thus a tuple of cell changes by members of $D$ taking between two and four distinct conjugator values cannot arise this way. In particular a single changed factor with a nonidentity conjugator in $D$ is excluded, even before using any proposed identity for $J_2$. The assertion is about matching the **factors**. Equality of products could have a different proof.

## Inputs and local Lean check

The coset statements use the commuting-shift radical result and the two-generator action cited in §1. The latter uses the existing [ten-norm operator check](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step). From the repository root run

~~~sh
node research/burnside-widths/checks/engel-lie/lie/check.mjs
~~~

There must be zero nonpivots at seven runs. The full stabilizer and §5 also follow by the alternative argument of §1, without this operator input. There is no new finite calculation.

[CellCosets.lean](CellCosets.lean) checks the finite fixed-point argument and the two-row implication. In `CellCosets.matching_marks`, the ambient group has exponent dividing five, the given shear acts as specified on the marks and fixes $D$ pointwise, and $b,y,p,q$ belong to $D$. The two group-theoretic inputs are finiteness of $D\cap C_Q(zy^{-1})$ and trivial common centralizer of $y,zy^{-1}$. These are justified on paper in §1. The proof uses the literal grid in `entry_eq`. It allows different columns at the two rows, ordered by row index. Application to the FC quotient, the coset bounds and the full pattern (4) are paper arguments.

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true ../burnside-factors/CellCosets.lean
~~~

The printed declarations use only `propext`, `Classical.choice` and `Quot.sound`.
