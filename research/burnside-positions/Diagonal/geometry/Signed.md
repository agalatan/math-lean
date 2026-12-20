# A finite model of all the signed tests through length five

**Result.** There are permutations $a,b$ of 15,625,000 points for which $a^5=b^5=1$ and $d=(ab)^5$ is a fixed-point-free central involution. Simultaneously, for **all** signed words of length at most five,
$$
w^{10}=1,\qquad [u^5,v^5]=1.
$$
These are permutation identities on every point. The same model satisfies $w^{20}=1$ for every word with no bound. In it the fifth powers of $aabbab$ and $ab^{-1}$ fail to commute. Thus the model itself stops at length five. Any derivation of $d=1$ from the full replacement presentation needs a root with signed length at least six, even if arbitrary conjugates of all the shorter defining relations are allowed. The assertions use the finite computation below.

## The base action

Work over $\mathbf F_5$ in the noncommutative algebra on $X,Y$ truncated above degree five. In degree five retain only the two linear functionals
$$
[XXXYY]-[XXYXY],\qquad [YYYXX]-[YYXYX],
$$
where brackets denote coefficients. This means further quotienting by their common kernel in degree five, an ideal since positive-degree products with it are zero. Every element $1+v$ with $v$ of positive degree satisfies $(1+v)^5=1$. Indeed the degree-five part of $v^5$ is the fifth power of the linear part, whose coefficients agree on words with the same letter counts. Set $A=1+X$, $B=1+Y$, $s=AABBAB$, and use the right action on
$$
\Omega=\langle s\rangle\backslash\langle A,B\rangle .
$$
Each coset has a unique representative with zero $X$ coefficient, because the coefficient on $s$ is three. Right multiplication by $A$ is followed by prepending $s^3$, whose $X$ coefficient is $-1$. Right multiplication by $B$ needs no adjustment. Breadth-first enumeration gives $5^9=1,953,125$ states. The code indexes words of degree up to four by their binary digits $X=0,Y=1$ with a leading 1, minus one. The two further coordinates above are entries 31 and 32. The base alone has exponent dividing five.

## Eight points over each state

Let $D_8$ consist of triples of bits with multiplication
$$
(x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').
$$
The element $D=(0,0,1)$ is a central involution. For a table $L:\Omega\to D_8$ use right actions
$$
(g,t)a=(gA,t L(g)^{-1}L(gA)),\qquad (g,t)b=(gB,t).
$$
Hence $a^5=b^5=1$. A fifth power of any word acts within each fibre by right multiplication in $D_8$, giving the twentieth-power bound.

The program constructs $L$ and verifies that the product along $(ab)^5$ equals $D$ at every state. Consequently $d$ is the required central involution. For each fixed starting state it verifies that the multipliers of the short fifth powers either **all have first bit zero or all have second bit zero**. Either condition puts them in a common elementary abelian subgroup of $D_8$. This proves both restricted identities.

## Finding the table

Write $L=(\lambda,\mu,z)$. In each of the first two coordinates the contribution of an $a$ or $a^{-1}$ step is the sum of the bits at its two endpoints. A $b$ or $b^{-1}$ step contributes zero.

To choose $\lambda$, start at the identity coset and trace $(aabbab)^5$. Toggle the arrival state on each $a$ and the departure state on each $b$. Geometrically the states label edges of the bipartite graph on $A$- and $B$-orbits, with faces indexed by $AB$-orbits. The toggles trace a cycle on the dual graph. The same loop is required to have $\mu$-sum one under the endpoint rule.

Call a start active if any short fifth power there has first bit one. For each active start impose zero second bit for every short fifth power there. Impose zero second bit on the $AB$-faces too. The latter equations are ordinary even-incidence conditions on the dual graph. Each variable $\mu(g)$ joins the faces containing $g$ and $gA^{-1}$. Contract the unconstrained edges, impose even incidence at the resulting vertices, solve the remaining binary equations by sparse elimination and complete along a spanning forest.

With $z$ initially zero, changing $z(g)$ toggles the central discrepancy at precisely the same two faces, counted with multiplicity. There are 390,625 faces. Exactly 390,624 of them require their signs changed. Pairing these discrepancies along a spanning tree gives the final $z$. This last procedure also works with the $AB$-orbit edges left uncontracted, since those tree steps require no changes to $z$.

## Independent check of the resulting permutations

Run the following with a C++17 compiler and assertions enabled.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror Signed.cpp -o Signed
./Signed
~~~

The function `certify` in [Signed.cpp](Signed.cpp) uses the explicit multiplications above. It needs no rank claim from elimination. It checks $a^5,b^5,(ab)^5$ at every start and the mixed failure at the identity coset. For the other laws it enumerates all $1+4+4^2+4^3+4^4+4^5=1365$ literal signed roots including the empty word. For each state where $\lambda$ is nonzero it follows every such fifth-power path, recording all states visited. This includes every possible start from which a fifth power can meet a nonzero $\lambda$ entry, since reversing a path replaces the root by its inverse, also enumerated. There are 3,581 such candidate starts. At the others the first bit is automatically zero. Testing all roots at the candidates finds exactly 2,444 active starts, each with all second bits zero. The order-five law of the base gives closure of every projected path.

This test supplies no model for the unrestricted laws. In fact no fixed finite base can support this approach for arbitrarily large radii. There are finitely many label tables on that base, so one of them would have to pass all radii. This would give a finite image with nontrivial flip, contrary to transfer for the full presentation.

More explicitly, even allowing **any** finite exponent-five base still gives a uniform ceiling for the $D_8$ construction. Let $D_R$ denote the signed diameter of the largest finite marked quotient $R(2,5)$. Any transitive finite marked base of exponent five has diameter at most $D_R$, since its permutation group is a quotient of $R(2,5)$. At a fixed start, a spanning tree of shortest paths supplies loop generators of length at most $2D_R+1$, one per additional edge. If the short laws held globally through that bound, the multipliers of those loops would generate an elementary abelian group. Indeed each loop multiplier $h$ belongs to $D_8$, so $h^5=h$ and the short fifth-power tests apply directly. Every fifth power of every word is a loop in the base, so the two unrestricted laws would follow on every fibre, impossible for this finite model.
