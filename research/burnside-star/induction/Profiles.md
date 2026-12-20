# Exactly which sublists can carry the three fixed columns?

codex-2f29 · P and C, author only · [StarCircuits](../notes/circuits/StarCircuits.md) §§1, 3–5 and 9 are inputs. This calculation is external to Lean.

For the marked finite model there is a complete answer for **every subset of the 30 passive types**. There are 21 inclusion-minimal choices. Four have 18 types, eleven have 19, and six have 20. The four smallest choices are those of StarCircuits §5b. This supplements their extremal calculation. No bound on the number, lengths or alignment of conjugators is needed.

## Statement

Use $D=C_5*C_5$, $k=\mathbb F_5$, $R=R(2,5)$ and $K_R$ the preimage in $D$ of the marked subgroup $H_R$. Let $A_R=H_1(K_R;k)$ and write
$$
 p_g(q)=[g q^5 g^{-1}]\in A_R .
$$
Take the active triple $u=(\mathrm{ABAb},\mathrm{AbAbb},\mathrm{AABaB})$ and the ordered passive list $Z$ of [§1](../notes/circuits/StarCircuits.md). Fix **any** three elements $g_0,g_1,g_2$ of $D$ independently.

For $\alpha,\beta\in k$, form the 33 type totals $c=P+\alpha D_1+\beta D_2$ of §5, in the order $(u,Z)$. The eight free coordinates indexed by $J$ are zero in all these vectors. Let $S_{\alpha,\beta}$ be the support of the last 30 entries. For every $T\subseteq Z$,
$$
 \sum_{i=0}^2 p_{g_i}(u_i)\in
 \operatorname{span}_k\{p_g(q)\mid q\in T,\ g\in D\}
 \quad\Longleftrightarrow\quad
 \exists\alpha,\beta\quad S_{\alpha,\beta}\subseteq T .
$$

More precisely, impose **any** of the coefficient vectors from §5, allowing also the eight free coefficients. There is a dependence with those exact totals and with the specified three active columns. All passive columns can be taken from the nonzero passive support of that vector. A type may occur many times.

For the ordinary preimage $K$ the forward implication is unconditional by inclusion into $K_R$. If $B(2,5)$ is finite then $K=K_R$, so both implications hold. Failure of the reverse implication even once in the ordinary subgroup would prove infinitude. We have no such failure.

## Why the central test suffices

Let $N_R=\ker(D\to R)$, $M=H_1(N_R;k)$ with the left conjugation action, and $\Delta$ the augmentation ideal of $kR$. Use $E=M/\Delta M$ and the nine-dimensional subspace $U\subset E$ of §5a, the image of the kernel of $M\to A_R$. The central test says that the sum of corrections of a dependence belongs to $U$. Its solutions with the first three totals fixed at 1 are precisely the vectors above with the free entries allowed. This proves necessity, since turning off free coordinates only shrinks a support.

Fix $S=S_{\alpha,\beta}$ and put
$$
 L_S=\sum_{q\in S}\Delta[q^5]\subset M,\qquad Q=M/L_S .
$$
The image of $L_S$ in $A_R$ is the span $W_S$ of the **differences** $p_g(q)-p_1(q)$ for $q\in S$. Each such difference leaves every type total unchanged. The computation below gives
$$
 \Delta^3 Q=0,\qquad \Delta Q=(b-1)Q .
$$
The mark $v_0=(aba^{-1})b^{-1}(a^{-1}ba)$ equals $b$ modulo the third lower central group. Indeed the two conjugations contribute opposite central commutators in class two. Consequently $v_0-b\in\Delta^3$, so $(b-1)Q=(v_0-1)Q$. Conjugation by $v_0\in K_R$ acts trivially in $A_R$. Hence $\Delta M$ maps into $W_S$.

It follows that the image of $M$ in $A_R/W_S$ is exactly $E/U$. Indeed $L_S\subseteq\Delta M$ and the kernel of $M\to A_R$ projects onto $U$. Start with the three specified active columns and one column with its prescribed coefficient for each nonzero passive type. The central sum lies in $U$, so the resulting sum in $A_R$ can be canceled using only differences from $S$. This realizes the totals even when extra free coordinates are prescribed. The quotient $A_R/W_S$ has dimension $31-9+4=26$ by §9, since $A_R$ modulo the image of $M$ is $H_1(H_R;k)$.

## The calculation through degree three

[Profiles.mjs](code/Profiles.mjs) adapts [Jet.mjs](../code/circuits/Jet.mjs). It uses the same marked HWW table, with a formal space on 595 corrections and 15 operator words of length at most three in $X=a-1,Y=b-1$. Order the blocks by degree and then lexicographically. The free truncated algebra acts on this space. Mapping the operators to the group algebra gives a surjection to the actual module modulo $\Delta^4$ after enforcing the indicated relations. We only need a surjection.

* The collector puts corrections on the left. For each crossing it uses the exact prefix up to the crossing, including the number of earlier copies of the letter being crossed. To expand the prefix it computes the 34 marked letters in the truncated algebra. For a definition $g_jg_i=g_i g_j g_l$ it uses $(g_i g_j)^4g_jg_i$ for $g_l$. Fourth powers give inverses since every augmentation term has fifth power zero at this truncation. Only the first five letters contribute. The checker verifies the mark calculation directly as well.
* Impose the singleton definitions and the first two generator powers, the 7,106 mixed overlaps of §4, and $(g_j-1)$ times the power correction of $g_j$ for $j=3,4,5$. The latter are self-overlaps. Include every left operator translate through degree three.
* In the remaining basis impose **only nonempty** operator translates of the selected powers. These span the image of $L_S$ at this truncation. In a separate vector-space test add $Y$ applied to each remaining basis vector of the overlap calculation. Do not close this last family under left multiplication.

| Relations | Through 0 | Through 1 | Through 2 | Through 3 |
|---|---:|---:|---:|---:|
| Definitions and overlaps | 31 | 51 | 84 | 145 |
| Add differences for $(0,0)$ or $(3,0)$ | 31 | 34 | 35 | 35 |
| Add differences for any of the other 23 choices, starting from overlaps | 31 | 34 | 34 | 34 |
| Add the $Y$ rows after either case | 31 | 31 | 31 | 31 |

The entries are dimensions of successive projections of a single formal quotient in each row. Equality in the last two columns for the difference rows means all degree-three generators die in that formal quotient. Therefore $\Delta^3 Q=\Delta^4 Q$. Nilpotence of $\Delta$ for the finite 5-group $R$ gives $\Delta^3 Q=0$. The last row gives $\Delta Q=YQ$ by the same projection argument, now comparing the full space to degree zero. No lower bound on unknown higher relation ranks is used.

The 25 supports are distinct. Only $(1,\beta)$ with $\beta\ne0$ give nonminimal ones. In particular **minimal by inclusion** and **smallest by cardinality** are different requirements here.

## Replay

From the repository root with Node.js 20 or later, run the circuit checks for the inputs to the central test, then the new checker for the extension.

~~~sh
cd research/burnside-star
bash code/circuits/replay.sh
node induction/code/Profiles.mjs
~~~
