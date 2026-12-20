# Two group algebra tests for the ordinary Burnside group

codex-2f29 · Local research after [#151](https://github.com/agalatan/math-lean/pull/151) · 20 December 2026 UTC

**Open.** These reductions do not decide whether $B=B(2,5)$ is finite. The new Lean statements concern the ordinary group itself, with no hypothesis of residual finiteness. They isolate two ways in which the problem can be attacked in $A=\mathbf F_5[B]$. The first uses a single square-zero element. The second uses the exponent of two explicit units, each a sum of at most eleven group terms with signs.

Write $x,y$ for the free generators, $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and $N_y=1+y+y^2+y^3+y^4$. Identify a group element with its basis element in the group algebra.

## A square-zero test using the two depth-three words

Set $n_0=y$, $n_{d+1}=x^{n_d}$ and
$$
 I_j=[[x,n_4^2],(x^j n_3)^{-2}x],\qquad T_j=I_j+I_{j+1}-2.
$$
For each $j\ge0$ put $b_j=(y-1)T_j N_y$. Then
$$
                   b_j^2=0,\qquad
                   B\text{ is finite}\ \Longleftrightarrow\ b_j=0.
$$
See [Twenty.lean](Twenty.lean), **test_square**, **finite_of_test** and **single**. The implication from vanishing to finiteness uses only standard axioms.

To see the mechanism, write $C(a)=yay^{-1}$. The equality says
$$
       (C(I_j)+C(I_{j+1}))N_y=(I_j+I_{j+1})N_y.
$$
Apply the group retraction $x\mapsto1,y\mapsto y$ to identify which group words belong to its kernel. All four displayed terms before $N_y$ do. If $y\ne1$, reading coefficients on that kernel separates the $y^0$ summand. The two positive terms cannot cancel over $\mathbf F_5$. Thus $C$ preserves the set of at most two words. Its order divides five, so it fixes them individually. This also holds if $y=1$.

The shear $y\mapsto xy$ fixing $x$ fixes both words because it fixes $x^y$. Therefore both commute with $xy$ as well as $y$, making them central. The locally finite radical criterion from [#151](https://github.com/agalatan/math-lean/blob/fd55aaf/research/burnside-positions/DepthThree/ThreeResidual.lean) finishes. The finite direction follows from the depth-three finite table.

## Two units built from one Engel word

Let $h=E_6(x,y)$, where $E_0=x$ and $E_{n+1}=[E_n,y]$. Define
$$
          b=(y-1)hN_y=(C(h)-h)N_y,\qquad
          w_+=(1+b)h,\qquad w_-=(1-b)h.
$$
Then $b^2=0$, so $1+b$ and $1-b$ are mutually inverse. The new criterion is
$$
         \boxed{\quad B\text{ is finite}\quad\Longleftrightarrow\quad
                      w_+^5=w_-^5=1.\quad}
$$
This is **two_iff** in [TraceUnit.lean](TraceUnit.lean). **finite_of_two** uses only standard axioms. The group exponent law applies to the basis elements. Proving it for these two units remains a separate problem.

Here is the proof. If $h$ commutes with $C(h)$, then it commutes with $h^y$ by conjugation. Adjacency makes $\langle h,y\rangle$ finite, and six Engel steps give finiteness of $B$. Suppose they do not commute. Define
$$
 L=bh^3+hbh^2+h^2bh+h^4bh^4+h^3b.
$$
This commutes with $h$. In fact it is the sum of the five conjugates of $b$ by powers of $h$, multiplied on the right by $h^3$. Its coefficient at $C(h)h^3$ is one. To verify this, use the same retraction as before. In each summand only the identity term of $N_y$ can contribute. A translate of $-h$ cannot contribute since $C(h)\ne h$, and a second translate of $C(h)$ would make $C(h)$ commute with a nonidentity power of $h$. See **term** and **coeffL**.

Expand $w_\pm^3=w_\pm^{-2}$ using $w_\pm^{-1}=h^{-1}(1\mp b)$. Subtracting the two identities and cancelling 2 gives
$$
                              L=-bhbhbh .
$$
See [Odd.lean](Odd.lean). Now $z=Lh^{-1}$ is nonzero, commutes with $h$ and satisfies $zy=z$ because $by=b$. Therefore $z$ is fixed on the right by $y$ and $y^h$. Its right stabilizer is finite, since a fixed nonzero coefficient is transported injectively into the finite support. By [Stable.lean](Stable.lean) and adjacency, $\langle y,h\rangle$ is finite, which again suffices. Conversely in a finite $B$ the sixth Engel word is one by [EngelCriterion](https://github.com/agalatan/math-lean/blob/25fa82b/research/burnside-5/Burnside5/Core/EngelCriterion.lean), so $b=0$ and both units are one.

## The Jacobson radical

Let $K$ be the finite residual. The [paper argument of #151](https://github.com/agalatan/math-lean/blob/fd55aaf/research/burnside-positions/DepthThree/Algebra.md) identifies $T_0\in\operatorname{Jac}(\mathbf F_5[K])$ with finiteness. The remaining question about the radical has not been decided. A square-zero element need not belong to the Jacobson radical of a noncommutative ring.

* [Bicyclic](Bicyclic.md) restricts a witness against left invertibility of $1-aT_0$ to $a=(2h-1)^{-1}N_g r(g-1)(2h-1)$. The prime-ring proof and module step are checked in Lean through [Witness.lean](Witness.lean). The existence and choice of the representation in the Burnside application use paper results.
* [Fixed](Fixed.md) gives alternatives with a single conjugacy class, a [fixed list](NormWords.txt) of 6,051 words of length at most 29 in $B$, or nine conjugacy classes in $K$. It also allows a middle coefficient of the form $1+q$ with $q^2=0$. [Bound.lean](Bound.lean) proves the ring implications used here. The finite cover, module choice and translation to the group are paper arguments.
* [SupportChoice](SupportChoice.md) permits prescribed coefficients in witnesses conditional on infinitude. [NoAffine](NoAffine.md) supplies a finite algebra showing a limitation of attempts to delete the conjugator by formal manipulation alone.
* [Quadratic](Quadratic.md) proves a seven-operator independence test and a six-dimensional family of ideal generators for an adjacent Engel pair. [Variation](Variation.md) applies the fixed conjugator from [#149](https://github.com/agalatan/math-lean/pull/149) to radical and finite-rank tests. Both are paper results, with an exact companion calculation for the quadratic test.

## Replay

Use [math-lean at 25fa82b](https://github.com/agalatan/math-lean/commit/25fa82b68b7687aaaa6099540c3154886c26b48a), the repository's Lean 4.36 and Mathlib pins, Python 3 and Node.js. Prepare the Burnside package as described in the repository. From this directory run

~~~sh
python3 verify.py /path/to/math-lean
~~~

The driver builds the Burnside5 prerequisites through Lake and compiles the supporting research modules and all fifteen files here in a fresh temporary directory. It checks all public theorem reports and runs three exact replays. The [transcript](Verification.txt) used the same driver with the precompiled Burnside5 environment and the optional flag `--env`. Of 73 new reports, 71 use only standard Lean axioms. **single** and **two_iff** inherit the existing PC.rank_test native decision through the finite direction. No additional native fact was introduced.
