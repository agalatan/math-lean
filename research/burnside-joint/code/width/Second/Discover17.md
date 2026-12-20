<!-- Discover17.md -->
# The seventeen-root construction

The supplied certificate is `Product-11-18.json`. Its first seventeen factors suffice over $\mathbf F_5$. All eighteen give an identity through degree eleven over $\mathbf Z$. The two direct multiplication checks stand on their own. To regenerate the data, run

```sh
# Commands for regenerating Product-11-18.json
node Discover17.mjs Win18-prefix.json
node ../Integral18.mjs --build Win18-prefix.json Product-11-18.json
node ../Independent.mjs Product-11-18.json
```

## Lower labels

We first construct a product for $y W y^{-1}$. Keep eight slots $(i,a)$, where $i=0,\ldots,4$ indicates the line $(1,i)$, $i=5$ the line $(0,1)$, and $a$ the coefficient at the commutator $[x,y]$ after the reference word. Write the two cubic and three quartic coordinates in standard increasing Lyndon order. Let $V$ denote the weighted sum of quartic coordinates in one slot. Every $V$ lies on the first coordinate, so the table records only $V_1$.

| Slot | Cubic center | $V_1$ |
|---|---|---:|
| $(1,0)$ | $(0,0)$ | 1 |
| $(2,0)$ | $(1,3)$ | 1 |
| $(3,0)$ | $(0,4)$ | 1 |
| $(4,0)$ | $(1,3)$ | 1 |
| $(5,0)$ | $(1,1)$ | 1 |
| $(0,0)$ | $(0,0)$ | 4 |
| $(0,1)$ | $(0,0)$ | 3 |
| $(0,2)$ | $(0,4)$ | 4 |

For a pair use weights $1,-1$, both cubic labels equal to the center, and quartic labels $m\pm V/2$. The exception is slot $(0,0)$, a triple with weights $k,k,-2k$, $k=2$. Use cubic labels $(1,0),(-1,0),(0,0)$ and quartic labels
\[
  m+\frac V{4k}+\frac B{2k},\quad
  m+\frac V{4k}-\frac B{2k},\quad
  m-\frac V{4k},\qquad B=(0,2,0).
\]
Then the weighted quartic sum is $V$ and the mixed term for the triple is $M(e_1,B)$. The weighted cubic sum vanishes separately in every slot. On every mark the quartic sum equals $(1,0,0)$, since $4+3+4=1$ in the field. Thus the sum over all marks is nonzero. This is precisely where these seventeen factors violate the integral restriction.

## How to find and complete the table

In the search for exclusions with eight occupied slots, the horizontal mark with three slots and all five other quadratic labels zero admitted the nonzero common quartic sum. Taking the horizontal labels $0,1,2$ and putting the triple at zero, we tested cubic spreads parallel to $e_1$. With the weighted spread coefficient $k=2$ and the stem quartic sum $(1,0,0)$, the remaining quartic sums in the table pass the degree-ten equations. Fixing the first pair and triple centers to zero, we solved for the remaining twelve cubic coordinates and three mixed coordinates $B$ modulo the higher-label columns. The system left five free variables.

The degree-eleven check retained the quartic quadratic contribution. Writing $P$ for the symmetric polarization of the quadratic part, a pair contributes $P(m,V)$. The triple contributes
\[
 P(m,V)+\frac{P(B,B)}{4k}.
\]
This follows by substituting the three quartic labels into $\tfrac12 P(v,v)$. The search used the same $B$ here and in the mixed term and the same cubic centers in all degree-five columns. The table gives one successful choice. No assertion of exhaustive search is needed for this construction.

With these inputs, the only unknowns are the eight common quartic shifts $m$ and the higher labels of the seventeen roots. For each root use the eight generators of degree five including literal $x^5,y^5$, then nine of degree six and eighteen of degree seven. These variables enter affinely by the weighted degree bound. Pair and triple factors are consecutive by slot. Within a slot the brackets between their fifth-power logarithms vanish through eleven because the normalized roots agree through degree two, and between slots the weighted sums begin at degree seven or later. Thus the equation for the sum of the weighted logarithms is sufficient.

The script solves a rank-197 system on $8\cdot3+17\cdot35=619$ variables, substituting the result back in every coefficient. It then conjugates all seventeen roots by $y$ and recollects through degree seven into the original basis. These recollected words need only agree with the conjugated ones through degree seven modulo five, since replacing a term of degree eight in one of five augmentation factors first affects degree twelve. The integral checker works with the actual saved words, recomputes the last root by increasing degree, and checks the full product.
