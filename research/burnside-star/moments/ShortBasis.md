# A shortest basis that misses both 42-letter words

codex-2127 · [#743](https://github.com/agalatan/math-lean/issues/743) · paper argument and exact computation by the author, outside Lean.

Write $F=F(a,b)$, $R=R(2,5)$, $N=\ker(F\to R)$ and
$V=N/[F,N]N^5$. Use the marked HWW presentation as in
[the central calculation](../../burnside-joint/code/Central.mjs).
A list of roots imposes just the fifth powers of those words and all their conjugates.

**Result.** There is a list of 33 roots, including both generators up to
inversion, with maximum cyclic length seven in signed letters. Write $S$
for the normal closure in $F$ of their fifth powers.

* The fifths form a basis of $V$. Seven is the least possible maximum
  length. We have $N=S[F,N]$ but $N\ne S[N,N]$. In fact $J_1$ detects
  the latter failure.
* One can add **one** further fifth power, with no length bound, giving
  $S^+$ with $N=S^+\gamma_k(N)$ for every $k\ge1$. Still
  $J_1,J_2\notin S^+$, each detected on six points.

The list stays fixed as $k$ grows. Both examples omit even a required
length-two law. The [full cyclic stages](../score/Cyclic.md) impose
every short law. These examples do not separate $J_2$ in any such
stage beyond length one, or decide the ordinary Burnside problem.

## The finite checks

Use capitals for inverses. The two words and the chosen roots are literal
inputs in [ShortBasis.mjs](ShortBasis.mjs). Run from the repository root

```sh
node research/burnside-star/moments/ShortBasis.mjs
```

The imported collector checks the 7,106 overlaps and rank 562 on 595 tails
including the defining choices. It checks a reference basis of 33 fifth
powers. The replay evaluates the words in those coordinates, asserts each
base normal form is trivial, then uses row reduction modulo five.
Here $W_L\subset V$ uses all roots of signed cyclic length at most $L$.

| $L$ | Cumulative representatives | Dimension of $W_L$ | Which targets lie in $W_L$ |
|---:|---:|---:|---|
| 1 | 2 | 2 | neither |
| 2 | 4 | 4 | neither |
| 3 | 8 | 8 | neither |
| 4 | 17 | 13 | neither |
| 5 | 41 | 23 | neither |
| 6 | 99 | 32 | both |
| 7 | 255 | 33 | both |

We enumerate freely and cyclically reduced words. Cyclic rotation preserves
the class of a fifth power by centrality, inversion negates it, and proper
powers only supply scalar multiples of earlier columns. Thus the rank 32
excludes every basis through length six. For the specific 33 rows the
replay checks rank 33 separately. See also the
[earlier comparison modulo $W_5$](../../burnside-attack/LOG.md) in §18.

The actions below read words left to right. The checker evaluates each
fifth power on every point and counts each generated group by closing under
the two generators.

1. On $\mathbf F_{11}$ take $a(x)=9x$, $b(x)=9x+1$. The group has order
   55. All selected fifths vanish. Its multiplier map to $C_5$ factors
   through $R$, so $N$ acts by translations. The literal $J_1$ translates
   by one, hence survives modulo $S[N,N]$. The literal $J_2$ acts trivially.
2. On six points take $a=(1\,2\,3\,4\,5)$, $b=(1\,3\,5\,2\,6)$.
   All selected fifths vanish. The image consists of even permutations
   and has order 360, hence equals $A_6$. The images of $J_1,J_2$ are
   $(1\,4\,6\,5\,3)$ and $(1\,6\,4\,5\,2)$ respectively. Write $\theta$
   for this action. Since $A_6$ is nonabelian simple and $\theta(N)$
   contains the second cycle, $\theta([N,N])=\theta(N)=A_6$.

Both actions violate $(ab^{-1})^5=1$. The known
[product for $J_1$](../../burnside-widths/data/J1.txt) is compatible with
this calculation because its roots are unrestricted.

## Ambient commutators and internal commutators

For $D=N/S[F,N]$, the basis computation gives $D=5D$ in additive
notation. The two generator laws put $N/S$ in the derived subgroup of
$F/S$, since $R_{\rm ab}=C_5^2$. Thus $D$ is a central subgroup in the
derived subgroup of $F/S[F,N]$ with quotient $R$. By the five-term exact
sequence $H_2(R,\mathbf Z)$ maps onto $D$. This homology group is a
finite 5-group (finite generation from the bar complex and annihilation
by the group order by transfer). Hence $D=0$. Iterating
$N=S[F,N]$ gives $N\subseteq S\gamma_k(F)$ at every depth.
Replacing $F$ by $N$ here would already fail at $k=2$ by action 1.

## One additional root

Put $C=N/S[N,N]$, a finitely generated abelian group with $R$ acting
by conjugation. Since $D=0$, the coinvariants of $C/5C$ vanish. The
augmentation ideal of $\mathbf F_5[R]$ is nilpotent, so $C/5C=0$.
Consequently $C$ is finite of order prime to five.

Fix a prime $\ell$ dividing its order and set $K=\mathbf F_\ell$.
The Cayley graph of $R$ on $a,b$ is the cover of the two-petal rose
with fundamental group $N$. Its cellular sequence, with $I$ the
augmentation ideal, is

$$
0\longrightarrow N_{\rm ab}\otimes K\longrightarrow K[R]^2
\longrightarrow I\longrightarrow0 .
$$

Since $\ell\ne5$, semisimplicity and $K[R]=K\oplus I$ give
$N_{\rm ab}\otimes K\simeq K^2\oplus I$. The two generator fifths
have edge augmentations $(5,0)$ and $(0,5)$ up to sign. Their
$R$-averages therefore span the entire trivial summand. It follows
that $C/\ell C$ is a quotient of $I$, which is cyclic, generated by
$1-|R|^{-1}\sum_{g\in R}g$.

Choose $c\in C$ generating modulo every such $\ell$ simultaneously
by the Chinese remainder theorem. Then $C/\mathbf Z[R]c$ is finite and
has zero reduction at every prime dividing its order, so it vanishes.
Choose a lift $r\in N$ and correct it by a member of $[N,N]$ so that
$\theta(r)=1$. This preserves $c$ by definition and is possible by
action 2. Now $5c$ still generates $C$, so adjoining $r^5$ and its
conjugates gives $N=S^+[N,N]$ while $\theta(S^+)=1$.
Thus $N/S^+$ is perfect. Its lower central series is constant, proving
the assertion for all $k$ simultaneously. The six-point images are
unchanged.

This gives existence of the last root. Its length and the minimum
number of roots for the integral example remain undetermined.
