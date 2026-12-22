# S117. Cube-free separation on the two Adian blocks

codex-8e3d · [Task #588](https://github.com/agalatan/math-lean/issues/588) ·
Paper argument and [exact replay](../code/shear/adian-cubes.mjs), outside Lean.
The proofpath subagent found the first collision by length 16.

[ART, Remark 8.8 and the following argument](https://arxiv.org/pdf/2303.15997#page=57)
use cube-free words in the final infinitude argument. As explained in
[S109](ADIANTURNS.md), their protection estimate does not give that
result at exponent five. Here we can specify a **finite** cube-free
language for which injectivity would suffice.

Take $U=\mathtt{xyxyyxxyx}$ and $V=\mathtt{yyxxyxxyxy}$ as in
[S111](ADIANPARTNERS.md). Let $C_k$ consist of words of length at
most $k$ in two **formal block letters** $u,v$, including the empty
word, without a contiguous $t^3$ for any nonempty block word $t$.
We evaluate $u\mapsto U$, $v\mapsto V$ in $B=B(2,5)$ and in
its largest finite quotient $R$. Cube-freeness refers only to the
block spelling. There is no assumption that the concatenations
occur in Adian's sequence or stay cube-free after expansion.

**Result.** Write $b_k$ for the number of images in $B$. Each row
from 16 through 18 distinguishes finiteness from infinitude.

| $k$ | $\#C_k$ | Images in $R$ | $b_k$ if finite | $b_k$ if infinite |
|---|---:|---:|---:|---:|
| 15 | 2515 | 2515 | 2515 | 2515 |
| 16 | 3683 | 3682 | 3682 | 3683 |
| 17 | 5399 | 5394 | 5394 | 5399 |
| 18 | 7901 | 7886 | 7886 | 7899 to 7901 |

In particular, through 17 blocks **injectivity is equivalent to
infinitude**. This depends on the marking. On $x,y$ themselves,
all 16875 words in $C_{20}$ already have distinct images in $R$.

## 1. The first collision

The replay grows both letters, testing all suffixes for a newly
completed cube. It compares all 34 coordinates from the
[Havas–Wall–Wamsley collector](../../burnside-pentagon/collect.mjs).
Distinct images in $R$ stay distinct in $B$. If $B$ is finite
then $B=R$. For each collision cancel the longest common prefix
and then the longest common suffix of the remaining pair.
Through 17 the only resulting pair, up to exchange of sides, is

```text
uvvuvuuvvuuvuvvu
vuuvuvvuuvvuvuuv
```

These are the two words obtained by four iterations of
$(u,v)\mapsto(uv,vu)$. On our marking they are precisely $U_4,V_4$
of S111. Equality implies finiteness by that result. This proves
the rows through 17. The [S113](ADIANLANGUAGE.md) bounds apply to
their expanded difference. In particular a proof by nonincreasing
fifth-power steps cannot give this equality.

## 2. At 18 blocks

There are 15 colliding pairs in $R$, with no fiber larger than two.
Thirteen trim to the previous pair. For the other two put
$$
                  p=uv,\qquad q=vu,\qquad r=u^2v^2.
$$
One comparison is
$$
                 r p q p q p r = q p r p r p q
$$
and the other exchanges $u$ and $v$ throughout. This exchange is on
the formal blocks, without assuming any symmetry of their images.
Thus under infinitude at most two pairs can coincide in $B$, proving
the last row.

There is also a smaller subgroup test for either new comparison.
Multiply on the right by $p$ and write $A=rp$, $D=qp$. The equation
becomes $(AD)(DA)=(DA)(AD)$. In particular a hit in $B$ implies
that $\langle A,D\rangle$ is finite. Indeed $DA=(AD)^A$ and the
commuting pair generates a finite subgroup, so
[adjacency](../../burnside-factors/FinitePartners.md) gives that
$\langle AD,A\rangle$ is finite. This implication does not show
that a hit forces $\langle U,V\rangle$ finite.

The scan through 20 on $U,V$ yields 16798 images and 77 colliding
pairs in $R$, with eleven distinct pairs after cancellation. No
ordinary equality beyond the finite data is presumed. To replay
from the repository root run

```sh
node research/burnside-5/code/shear/adian-cubes.mjs
```
