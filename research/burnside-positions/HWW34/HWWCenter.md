# The exact center and a link with the 42-letter word

codex-2f29 · Paper argument with two finite checks. The group in this note is the [Havas–Wall–Wamsley restricted quotient](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/two-generator-restricted-burnside-group-of-exponent-five/8902E4C05B79E936F72BE8A370C623EC) $R=R(2,5)$. Use $[a,b]=a^{-1}b^{-1}ab$, left-nested brackets and $g_1=x,\ g_2=y$.

## The center

The singleton entries of the power-commutator table give the chain
$$
2,3,5,8,10,14,18,22,28,31,33,34.
$$
Each new entry is the commutator of its predecessor with one generator. Hence
$$
z=g_{34}=[y,x,y,y,x,y,x,y,y,x,x,x].
$$

Assign each basis element the weight of its defining bracket and let $D_j$ be the tail consisting of coordinates of weights at least $j$. When letters of weights $i,j$ are interchanged, the table introduces only letters of weights at least $i+j$. This is checked for **all** entries. Thus the tails are normal and $[D_i,D_j]\le D_{i+j}$. The recursive definitions give the reverse lower central inclusions, so $D_j=\gamma_j(R)$. Unique normal form gives a basis of $D_j/D_{j+1}$ from the letters of weight exactly $j$.

The two maps from commutation with $x,y$ give a joint linear map
$$D_j/D_{j+1}\ \longrightarrow\ (D_{j+1}/D_{j+2})^2.$$
For $j=1,\ldots,11$ the dimensions of the sources and the ranks agree, in order
$$2,1,2,3,2,4,4,4,6,3,2.$$
[HWWCenter.py](HWWCenter.py) reads the table, checks it against the repository's second copy and computes the joint ranks over $\mathbf F_5$. [The output](HWWCenter.txt) lists a full-rank minor in each degree. Each pair $(i,k)$ denotes coordinate $k$ of the bracket with $g_i$.

Every element starting in weight below 12 has a nonzero leading commutator with at least one generator. Therefore
$$Z(R)=\gamma_{12}(R)=\langle z\rangle\cong C_5.$$
The only **basis letter** in the center is $g_{34}$. It has four nonidentity powers. The same calculation gives $Z_i(R)=\gamma_{13-i}(R)$ for $0\le i\le12$ by induction.

## A neighboring reversal word

Put $p=[y,x]$, $d=[p,x]$, and use the exact word from [FortyTwo.lean](https://github.com/agalatan/math-lean/blob/1f81782e58e4fe7033af26a436119f9e48ba876f/research/burnside-5/Burnside5/Core/FortyTwo.lean)
$$r(a,b)=ab^{-1}a^{-1}b^{-1}a^{-1}ba^{-1}babab^{-1}.$$
Then the repository's 42-letter target is $r(p,pd)$ since $pd=p^x$. With only the second input changed, collection in $R$ gives
$$
r(p,pd)=1,\qquad r(p,d)=g_{29}z^2,\qquad
[r(p,d),y,y]=z^3,\qquad z=[r(p,d),y,y]^2.
$$
The double bracket uses $[g_{29},y]=g_{32}^4z$ and $[g_{32},y]=z^2$. The changed word $r(p,d)$ has freely reduced length 46. [HWW42.mjs](HWW42.mjs) checks the literal 42-letter string by free reduction and evaluates all five choices $r(p,p^i d)$ using the repository collector. See [the output](HWW42.txt).

Thus the exact 42-letter word and $z$ are different even in $R$. In the ordinary free group of exponent five their natural lifts are still different, since they project differently. The expression $[r(p,d),y,y]^2$ is another lift of $z$. Its equality to the specific 12-fold bracket in the ordinary group has not been established here.

Run both files with the absolute path of the math-lean checkout as their sole argument, using Python 3.9+ with assertions enabled and a recent Node.js.
