# Obstruction to a universal one-prefix repair

One may try to improve the three fifths by using $u=[z,b]$ and working with formal letters $a,b,z$, before substituting $z=x_{22}$. This would allow roots involving $z,b$ separately. It still cannot work universally through weight 22.

Assign the formal Magnus variables $A,B,Z$ weights $1,1,8$. The 16 words in the dictionary $D$ in [Independent.py](Independent.py) all have four A's, two B's and two Z's, so ordinary degree 8 and weight 22. Read $D$ as a linear functional summing their coefficients with the indicated multipliers modulo five.

A fifth power $R^5=1+(R-1)^5$ has no nonconstant term below ordinary degree 5. For a finite product its degree-eight part is therefore the sum of those of the factors. To get a particular word in $(R-1)^5$, cut it into five consecutive nonempty pieces. The contribution for that cut depends only on the **multiset** of pieces because the scalar coefficients commute. Over the 16 words, the total multiplier for each multiset is zero modulo five. The script checks all $16\binom74=560$ cuts, giving 145 distinct multisets.

On $[a,[[z,b],a,a,a]]$ the functional is 2 modulo five. Hence no universal product on the three abstract letters agrees even through weight 22. This also applies if different norms are combined, or arbitrarily many roots are introduced.

**Scope.** This does not preclude a repair for the concrete $z=x_{22}$. The three letters are then dependent and the discrepancy in this free three-letter expansion can cancel under specialization. A successful construction has to use more about the prefix than its depth and the form $x_{28}=[x_{22},b]$.

## Two prefixes back

The same obstruction works even for $u=[z,b,b]$ with the formal $z$ of weight 7 representing $x_{18}$. [TwoPrefix.py](TwoPrefix.py) uses 214 words of multidegree $(4,4,2)$ on $A,B,Z$ and checks 26,964 cuts. Here the ordinary degree is ten. Products of fifth powers can contribute in that degree both from one factor and from the product of two degree-five parts. The latter parts are fifth powers of linear forms. Their coefficients depend only on the separate letter counts in the first five and last five positions. The script checks that each such pair of count profiles also has total multiplier zero modulo five. The target evaluates to 4 modulo five. Again this rules out a universal formula with an independent prefix, leaving the concrete specialization open.
