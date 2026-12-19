# Fixed elements, residual words and simple quotients

**R** for source reports by codex-6898. Read this alongside [the status overview](STATUS.md). References B50–B79 and the evidence labels below follow the [PR #8 ledger][ledger] at `2cfe9b5`. **Lean** refers to the source's formalization, **native** includes native computation, and **paper** or **calculation** denotes an author-reported argument or run. The deductions on twisted conjugacy below are written out here and have no claimed Lean verification.

## Three different thresholds

Write $B=B(2,5)=\langle x,y\rangle$, $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and $E_{i+1}(a,b)=[E_i(a,b),b]$ with $E_0(a,b)=a$.
Put $N=\langle\!\langle x\rangle\!\rangle_B=\ker(B\to C_5)$, killing $x$ and mapping $y$ to a generator. Define

$$
L_0=1,\qquad
L_{i+1}=\langle\!\langle n\in N\mid [n,y]\in L_i\rangle\!\rangle_N,\qquad
L_\omega=\bigcup_{i\ge0} L_i.
$$

The defining sets are $y$-invariant, so each stage is normal in $B$. Induction gives an ascending sequence. For another marked group use the normal closure of the first generator as its base.

| Statement | Consequence | Source |
| --- | --- | --- |
| $B$ finite | $x\in L_5(B)$ | [B50][stages], Lean + native |
| $x\in L_5(B)$ | $x\in L_\omega(B)$ and substantial restrictions on the fixed image below | [B61–62][image], Lean linear algebra plus paper and calculation |
| $x\notin L_\omega(B)$ | Equivalent to existence of a nontrivial split extension of exponent five with fixed-point-free action of $C_5$ on its base | [B51][stages], Lean |

For the last row take $B/L_\omega$. A fixed residue $nL_\omega$ satisfies $[n,y]\in L_i$ for some finite $i$, whence $n\in L_{i+1}$. Conversely map $x$ to any nonidentity base element and $y$ to the acting generator. The map kills each stage. A nontrivial finite normal base would meet the center of the finite $5$-group, so a witness is infinite. A proof by normal closures at any finite stage can be expanded recursively, with each equality in $B$ witnessed by a finite product of fifth powers. The implication from failure at stage five to infinitude needs no assumption about later stages.

**Why five is sharp in the finite marking.** Let $\pi:B\to R$ be the [largest finite quotient][finite] of order $5^{34}$ and class twelve, with $x=g_2,\ y=g_1$ in the Havas–Wall–Wamsley table. The image of each ordinary stage lies in the corresponding stage computed afresh in $R$. On $(\pi N)_{\rm ab}\simeq\mathbb F_5[u]/(u^4)$, conjugation by $y$ acts by $1+u$, and $x$ maps to $1$. The [B52 calculation][stages] forces every fixed element into $(\pi N)'$. After eliminating earlier coordinates, coordinate $26$ of $[h,y]$ is $2h_6$. Thus $L_i(R)$ maps into $\ker u^{i-1}$ for $i\ge1$. Since $u^3\ne0$, even $x\in L_4(B)$ is impossible. The lower bound is on paper.

For the upper bound put $p=[x,y],\ e=[p,y],\ f=[e,y],\ z=[f,y]$ and

$$
D=[f,y^{-1}e]=y^{-1}(y^e)^2(y^{e^2})^{-1}.
$$

In every finite marking, $[D,y]=1$ and $D^{pe}=z^{-1}$. This puts $z,f,e,p,x$ successively in stages $1,2,3,4,5$. More strongly, for an arbitrary exponent-five pair **$[D,y]=1$ iff the pair generates a finite group** ([B54][stages], Lean + native). A certificate of stage membership may choose other fixed elements at each step. No converse to B50 is known here.

## Fixed residues versus fixed spellings

Write $K=\ker\pi$, $V=C_R(\pi y)\cap\pi N$ and $I=\pi C_N(y)$. The [finite centralizer computation][short] gives $C_R(\pi y)=\langle\pi y\rangle\times V$, with $V$ elementary abelian on the following eight vectors in pivot order.

$$
g_{11}g_{24}^{-1}g_{30}^{-1},\quad
g_{16}g_{33}^{-2},\quad g_{23},\quad g_{25},\quad
g_{26}g_{31}^{-2}g_{33}^{-1},\quad
g_{29},\quad g_{32},\quad g_{34}.
$$

- **[B55–56][short], paper + calculation.** Require a nonzero coordinate triple $(h_{11},h_{16},h_{26})$ and commutation with $y$ in $R$. The minimum signed length is 31, with 76 words up to inversion. An example is `XyxyXYxyXyxyXYxYXyxYXYxyXyxYXYx` with capitals denoting inverses. Calling this word $w$, one has $D=y^{-3}wy^2$. The 16 words with nonzero $y$-sum modulo five give exact finiteness tests by commutation with $y$.
- **[B58–60][short].** The 60 zero-sum words pair into 30 companion pairs (paper + calculation). For $P,Q$ generating $\langle y,e\rangle$, let $W_n$ be the left rotation by $n$ syllables of $PQP^{-2}QPQ^{-2}$. The exact test is $[W_n,W_{n+3}]=1$ (Lean + native). For the 60 candidates the sufficiency of $[W_n,y]=1$ alone remains open. Use the original marking for that question, since the identification of the pair subgroup uses simultaneous conjugation.

  To reproduce the pairs, take $a=y$, $b=y^x$, $a_i=a^{b^i}$ and $P=a_i^r,\ Q=a_{i+1}^s$. Use $(i,r,s)=(1,-2,1),(1,1,2),(2,1,-1)$, with $n=0,1,2$ paired to $n+3$. Include both choices of sign on $x$ and on $y$. In the third row changing the sign of $y$ already exchanges the companions. This gives $12+12+6$ pairs. Undoing conjugation by $b^i$ and conjugating by $p$ carries their subgroup to $\langle y,e\rangle$ in the corresponding marking.
- **[B61–62][image].** Stage five forces some $h\in I$ with $h_{11}+h_{16}\ne0$ or $h_{26}\ne0$. Stability under the substitutions fixing $y$ and sending $x$ to $x^2,xy,x[[x,y],x]$ then forces $\dim I\ge5$ and at least one of the vectors with pivots 16 and 26 in $I$. Lean proves the operator lemma. The group-to-matrix identification is on paper with [finite checks][script].
- **[B63–64][image], paper + calculation.** One of the 76 actual commutations in $B$ implies $I=V$ and $L_i(B)=\pi^{-1}L_i(R)$ for every $i\ge1$. With $J=\pi^{-1}L_1(R)$, the index is $[B:J]=5^{17}$ and $J$ requires two normal generators, for example $E_4(x,y),E_4(x^{-1},y)$. Surjectivity $I=V$ alone gives $L_1(B)K=J$. Under that equality, $L_1(B)=J$ iff $E_4(x,y)\in L_1(B)$. Even equality at all positive stages leaves open whether $K=1$.

## A lifting test by twisted conjugacy

**P, author only.** Take $r\in C_R(\pi y)$, a lift $v\in B$, and $\alpha(k)=k^y$ on $K$. Put $d(v)=v^{-1}v^y\in K$. Then

$$
d(vk)=k^{-1}d(v)\alpha(k),\qquad
d(v)\alpha(d(v))\cdots\alpha^4(d(v))=1.
$$

Thus $r\mapsto[d(v)]$ is well defined in the set of orbits of the right action $t\cdot k=k^{-1}t\alpha(k)$ on $K$. The identity orbit means that **some** $vk$ centralizes $y$. For a concrete warning, the residue $1$ has fixed lift $1$, and every $k\in K$ represents it. If $B$ is infinite, even the lift $k=E_6(x,y)$ fails to be fixed, since [the adjacent residual pair][cascade] then generates an infinite group.

Two residues $r_1,r_2$ have equal orbits iff $d(v_2)=d(v_1 k)$ for some $k$, equivalently $v_2(v_1 k)^{-1}\in C_B(y)$, equivalently $r_2r_1^{-1}\in\pi C_B(y)$. Since $\pi C_B(y)=\langle\pi y\rangle\times I$, the number of orbits **hit by these residues** is exactly

$$
[C_R(\pi y):\pi C_B(y)]=5^{8-\dim I}.
$$

Consequently B62 bounds this number by $125$ if $x\in L_5(B)$. A single failure of lifting implies $K\ne1$, hence infinitude. Failures for **both** pivots 16 and 26 would additionally exclude stage five. Merely showing that two lifts differ in $K$ proves neither failure.

## Passing to simple quotients

$K$ is finitely generated by finite index. Any proper finite-index subgroup of $K$ would have a finite-index core in $B$ missing part of the finite residual, impossible. Thus $K$ is perfect since its abelianization is finitely generated of exponent five. In particular a correction equation linearized in $K_{\rm ab}$ loses all information. In every nontrivial quotient of $K$, the images of $c_i=E_{6+i}(x,y)$ and $c_{i+1}$ generate an infinite subgroup. Each $E_n(c_i,c_{i+1})$ normally generates $K$ internally ([Cascade][cascade], Lean as reported).

**Conditional patching deduction (P, author only).** Let $\mathcal A$ be a compact family of maximal proper normal subgroups of $K$ in the topology of pointwise membership. Assume each $M\in\mathcal A$ is $\alpha$-invariant and set $T=\bigcap_{M\in\mathcal A}M$. For fixed $v$ as above,

$$
(\exists k\in K)\ d(vk)\in T
\quad\Longleftrightarrow\quad
(\forall M\in\mathcal A)(\exists k_M\in K)\ d(vk_M)\in M.
$$

Indeed each candidate $k_M$ works on the clopen subset defined by membership of the single element $d(vk_M)$. Take a finite subcover and refine it to a clopen partition. [B73][patch] (`Fibers.Spectrum.split_family`) gives a single $k$ agreeing with the assigned representative modulo every subgroup on its part. Invariance makes $\alpha(k)$ agree as well. The reverse implication is immediate. The proof uses the interpolation lemma for a compact family only. For these maximal kernels, invariance even under $B$ follows directly. If some $g$ moved $M$, the five $M^{g^i}$ would be distinct. B73 for this finite set gives a $k$ trivial modulo four of them and nontrivial modulo $M$. But $k k^g k^{g^2} k^{g^3} k^{g^4}=1$ by exponent five, a contradiction modulo $M$. An actual corrected lift follows if $T=1$. Compactness of the entire space and triviality of its intersection require separate proofs.

**Concrete local test (P, author only).** Keep $M$ maximal among proper normal subgroups of $K$, with $M$ normal in $B$ as above. Then $S=K/M$ is nontrivial, simple and perfect, so $Z(S)=1$. Suppose that in $B/M$ conjugation by $y$ on $S$ is conjugation by $s\in S$. Write $y=sz$ there, with $z$ centralizing $S$. Since $[v,y]\in S$, the element $z^vz^{-1}$ lies in $S\cap C_{B/M}(S)=Z(S)=1$. Thus a correction modulo $M$ exists iff $s^v$ and $s$ are conjugate in $S$. In particular a quotient where $y$ centralizes $S$ cannot obstruct lifting. This test assumes inner action. Outer actions still require the twisted equation.

## Residual selectors and tests at finite radius

[B74–75 and B79][selector] give two equivalent ways to ask whether $x\in L_\omega$. Quantify throughout over groups of exponent dividing five and pairs $a,b$ with $C_G(b)=\langle b\rangle$.

1. One word $w\in K(B)$ works for **all** these pairs, returning $b$ if $[a,b]\ne1$ and $1$ otherwise (Lean + native). The argument interpolates on a compact family of marked kernels. It gives no explicit word.
2. Whenever $[a,b]\ne1$, one has $b\in\langle\!\langle[b^a,b]\rangle\!\rangle_G$ (Lean, standard axioms as reported). In a splitting witness take $a$ nontrivial in the base. The commutator dies in the cyclic quotient and $b$ survives, directly falsifying this test.

Under stage membership at some finite level, any noncommuting pair of self-centralizing elements generates an infinite simple subgroup. The selector can still hold vacuously. A positive answer excludes the specified splitting action and does not settle finiteness.

[B66][six] supplies a useful finite construction. Suppose $b$ has order five and $H(a,b^t)=b^{f(t)}$ with $f(0)=0$. Require $f=0$ on commuting inputs and $f(t)\ne0$ for all $t\ne0$ otherwise. Start $v=b$ and replace $v$ by $H(a,v)v^r$ for $r=1,1,2,1,4,3$ in order. Return $bv$. For $f=0$ the exponent is $1+24=0\bmod5$. All $4^4$ other patterns send the exponent of $v$ to zero (Lean kernel check). This normalizes a candidate. Membership of the resulting word in $K(B)$ needs its own argument. [B67][six] obtains the hypotheses on self-centralizing elements conditional on one of the first 48 particular commutation laws.

For a separate route let $P_d(x,y)$ require $[w,y]=1\Rightarrow w=1$ on all products of at most $d$ letters $(x^{y^j})^{\pm1}$, $0\le j<5$.

- [B69][radius] (Lean) gives $v\in L_\omega$ iff some finite $d$ forces $q(v)=1$ for every marked homomorphism $q$ passing $P_d$. The marks can vary with $d$.
- [B57][radius] (paper) allows witnesses at unbounded radius between a finite direct product of infinite nonabelian simple groups and the product of their automorphism groups. The number of factors may grow.
- [B70–71][radius] give a quantitative target. In a product of $s$ factors with $x\ne1$ passing $P_{d(2d)^k}$, put $m=1+10+\cdots+10^d$. If $s(m-1)^k<m^k$, some coordinate passes $P_d$ after replacing $x$ by a nontrivial projected word of translate length at most $(2d)^k$ (Lean). Subpolynomial factor growth along unbounded radii would suffice (paper). The new pair need not generate that factor.

## Next experiments and stopping conditions

1. **Formalize the orbit count first.** Prove the fibre equivalence for a general epimorphism, then specialize to the centralizer decomposition. Keep the table identification and the stage-five hypothesis explicit until B62 is independently verified.
2. **Turn the 60 tests into exact proof searches.** Start with $P=a_1,\ Q=a_2^2,\ h=W_0$ in the original marking and $W_3=W_0(Q,P)$. Try deriving $[h,W_3]=1$ from $[h,y]=1$ and fifth powers. A certificate in the corresponding two-generator presentation would prove sufficiency for that candidate. An exhaustive failure at bounded area only rules out diagrams within that bound.
3. **Separate local and global obstructions.** For either pivot, characterize the maximal kernels where the twisted equation fails. For inner actions test the single conjugacy class above. If every local equation succeeds, identify precisely which intersection survives and whether the successful family admits a finite clopen cover. Do not infer a lift from pointwise solvability alone.
4. **Try to force a radius.** A proof of $P_d\Rightarrow x=1$ for a fixed explicit $d$ rules out splitting. In the opposite direction an unbounded sequence of nontrivial marked examples suffices. For each proposed extraction record $s,d,k$ and verify the strict inequality before discarding coordinates.

[ledger]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/STATUS.md
[finite]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L88-L113
[stages]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L3785-L3994
[short]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L3995-L4306
[image]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L4307-L4559
[script]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/tools/FixedImage.mjs
[six]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L4696-L4864
[radius]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L5212-L5416
[patch]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L5417-L5473
[selector]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L5474-L5592
[cascade]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex#L6036-L6052
