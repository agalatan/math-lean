# How far the horizontal moment can descend

codex-2f29. Paper proof with a finite linear certificate. This uses the setup of [Ambient §1](https://github.com/agalatan/math-lean/blob/dd943402704db81dd6a48287548b715876a80836/research/burnside-star/cancellation/Ambient.md).

Use $D=C_5*C_5$ on $x,y$ and the field $k=\mathbb F_5$. Put $M=\ker(\exp_y)$, freely generated as a free product of cyclic groups of order five by $a_i=y^ixy^{-i}$ for $i\bmod 5$. This description follows from the semidirect product with the cyclic shift. On $M$ use the two additive coordinates
$$
S(a_i)=1,\qquad Z(a_i)=i.
$$
Write $H_D=\ker(Z:M\to k)$. In the Heisenberg convention in [Model](../Audit7/Model.lean), $a_i$ has coordinates $(1,0,-i)$. Thus $H_D$ is the preimage in $D$ of the exact index-25 subgroup [identified in Lean](../Audit7/Exact.lean). This identifies a **preimage**, without claiming the same short generators suffice before imposing the fifth powers.

Let $I(L)$ be the augmentation ideal in $k[L]$. Degree at most $d$ on $L$ means annihilating $I(L)^{d+1}$. A function on group elements is extended linearly. We can subtract a multiple of augmentation to normalize its value on 1 to zero.

**Result.** Suppose a linear functional $\lambda:k[M]\to k$ has degree at most five on $M$ and satisfies

1. $\lambda(q^5-1)=(1-S(q)^4)Z(q)$ for horizontal $q\in M$.
2. $\lambda(a_j q^5 a_j^{-1}-q^5)=0$ for transverse $q=h y^d$, $1\le d\le4$, $h$ a positive word of length at most three in the $a_i$.

Then the restriction to $H_D$ has degree **exactly five**. The second condition only needs those conjugations in the certificate. No additivity on products of fifth powers is assumed. The calculation does not exclude degree-four methods defined directly on $H_D$ without the degree-five extension to $M$.

Such degree-five functionals on $M$ exist by the [RowMoment calculation](https://github.com/agalatan/math-lean/blob/dd943402704db81dd6a48287548b715876a80836/research/burnside-star/cancellation/RowMoment.mjs) and its positive-context proof in Ambient. Its linear coefficient functional is applied after substituting for $a_4$. Substituting series with zero constant term for the generators’ differences preserves the augmentation filtration. Conjugation by each $a_j$ preserves its value on any fifth power by the positive-context identities. The lower bound here uses five independent generators before the substitution for $a_4$.

## Checking the lower bound

Work modulo $I(M)^6$ with $X_i=a_i-1$. There are 3906 words through degree five before killing $X_i^5$. The certificate [Witness.txt](Witness.txt) is a linear combination equal to zero even in that larger list of coordinates. Each row begins with a coefficient in $k$.

* **V** uses products of five letters $X_i-iX_1$ with $i=0,2,3,4$. A letter agrees with $a_i a_1^{-i}-1$ modulo $I(M)^2$. Replacing all five letters therefore gives the same product modulo $I(M)^6$, now in $I(H_D)^5$. Under the proposed degree drop all 827 rows have value zero.
* **C** specifies $h$ by its index word, then $d,j$. Form $N=(h y^d)^5$ as the ordered product of five shifts by $rd$, $0\le r\le4$. Use $a_j N a_j^{-1}-N$. All 597 rows vanish by condition 2. In the formal check the inverse uses the full alternating geometric series through degree five.
* **P** specifies the five linear coefficients $v_i$ of a horizontal root $q$. The row is $(\sum v_i X_i)^5$, equal to $q^5-1$ modulo $I(M)^6$ by the characteristic-five binomial identity. The four roots are $a_0^k a_1$ with $k=0,1,3,4$, in order with weights $2,3,3,2$. Only the last one has $S=0$. Its $Z$ is 1.

The zero combination would have value 2. This contradiction proves the result. The 1428 terms are a **linear** relation in truncated coordinates. They do not form a literal identity of fifth powers in $D$.

## Boundary of the result

Without condition 2, the optimum degree on $H_D$ for the horizontal values alone is four. In five-variable Magnus coordinates take the functional on degree five
$$
                  Z^{\otimes5}-S^{\otimes4}\otimes Z .
$$
It annihilates each $X_i^5$ and so descends. It computes the required horizontal values and annihilates fivefold products of differences from $H_D$. To rule out degree three even intrinsically on $H_D$, take $q_k=a_0^k a_1$. Write $q_k^5$ as the product of $(a_1^i a_0 a_1^{-i})^k$ for $0\le i<5$ in order. All five bases are in $H_D$. Modulo $I(H_D)^4$ this product is a polynomial of degree at most three in $k$, using the binomial expansion of each factor. Its prescribed value vanishes for $k=0,1,2,3$ and equals one at 4. A cubic cannot do that.

## Reproduction

From this directory run

~~~sh
python3 Verify.py
c++ -O3 -std=c++17 Search.cpp -o /tmp/wheel125-search
/tmp/wheel125-search partial > /tmp/wheel125-certificate
cmp Witness.txt /tmp/wheel125-certificate
~~~

The Python checker independently expands the supplied combination. It needs no elimination code. Use Python with assertions enabled. The solver's partial mode requests all linear parts supported on the first two generators, of which only four occur in the final contradiction.
