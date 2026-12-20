# Class 21 is optimal if every fifth-power root uses only a and u

Use $u=x_{28}=[b,a,b,b,a,b,a,b,b]$ and $w=[a,[u,a,a,a]]$ with left-normed brackets and $[s,t]=s^{-1}t^{-1}st$.

**Claim.** For every finite list of words $r_i\in\langle a,u\rangle$ in the free group $F(a,b)$,
$$ w\not\equiv\prod_i r_i^5\pmod{\gamma_{23}(F(a,b))}. $$
Together with [the three roots](Three.md) this gives exact maximal nilpotent precision 21 with this restricted alphabet. Any unrestricted exact factorization must introduce a root outside $\langle a,u\rangle$. This is an obstruction on individual final roots. Conjugating a root by an element outside that subgroup can take it outside.

## Proof

First treat $a,u$ as abstract letters. Work over $\mathbf F_5$ with their Magnus expansions $1+A,1+U$. For any series $R=1+L+Q+\dots$ with ordinary linear and quadratic parts $L,Q$, the series $R^5=1+(R-1)^5$ starts in degree five beyond its constant. Its degree-six part is
$$\sum_{j=0}^4 L^j Q L^{4-j}.$$
Consequently the degree-six parts add across any finite product of fifth powers. In the displayed expression the coefficient of a word is obtained by choosing the adjacent pair read by $Q$, with the other four letters read by $L$. Two words with the same letter counts and same multiset of adjacent pairs have equal coefficients. In particular
$$ [AUUAAA]R^5=[AAAUUA]R^5 $$
since both words have two AA, one AU, one UA and one UU. This condition survives all the products.

By direct expansion, the corresponding integral coefficients of $w$ are $-3$ and $-1$. They are different modulo five. Both monomials have weighted degree 22 for weights $1,9$ on $A,U$.

To transfer this discrepancy to the original generators substitute $U=M(u)-1$ in the ordinary Magnus variables $A,B$. This substituted series starts in degree nine, with least monomial $A^3B^6$ of coefficient $-1$ or $1$ in lexicographic order $A<B$. This follows recursively by replacing Lie brackets by differences of the two products of the previous leading terms. The two concatenations differ at every bracket. On the first nonzero weighted degree of a difference of series, substitution cannot cause cancellation of its least resulting monomial. Indeed the code $A\mapsto A$, $U\mapsto A^3B^6$ is uniquely decodable by locating consecutive runs of six B's. Therefore the difference survives in degree at most 22 in $A,B$. Every element of $\gamma_{23}$ has trivial Magnus expansion through degree 22, by the elementary commutator filtration rule, which proves the claim. This direction requires no converse Magnus theorem.

Run `python3 optimal.py` for the coefficient calculation and `python3 three.py` for the matching product.
