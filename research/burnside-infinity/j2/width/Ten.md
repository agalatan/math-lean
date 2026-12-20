# A lower bound for fifth-power proofs of J₂

Use uppercase for inverses. The word here is

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

**Claim.** If this word is a product $r_1^5\cdots r_n^5$ in the ordinary free group $F(a,b)$, the nonzero exponent-sum vectors of the roots modulo five occupy at least five of the six lines in $\mathbb F_5^2$. Each occupied line occurs at least twice. In particular $n\ge 10$, and at least eight roots have nonzero $a$-exponent modulo five. The statement also covers conjugates and negative powers since $g r^{\pm 5}g^{-1}=(g r^{\pm1}g^{-1})^5$.

This lower bound says nothing about whether a finite expression exists. The proof below uses no assumption about the size of the Burnside group. [Ten.py](Ten.py) checks the finite arithmetic. This part is an ordinary mathematical proof with a Python check.

## A test on three coefficients

Use noncommuting $X,Y$ over $\mathbb F_5$, discarding degrees above seven. For a linear form $T$ put
$$P(T)=1+T+3T^2+T^3+4T^4.$$
Map $a,b$ to $P(U),P(V)$ where $U,V$ are any two independent linear forms. For negative letters use the actual multiplicative inverses in this truncated algebra. In particular, replacing $T$ by $-T$ in $P$ would only give the inverse through degree four.

Let $F$ denote the resulting homomorphism on the free group. Define the linear test
$$\Phi(f)=[XYYXYYY]f-[XXYYYYY]f+[XXXXXXY]f,$$
where brackets extract a coefficient.

Set $C=XY-YX$, $D=XC-CX$, $E=YC-CY$. For any word $r$, put $Z=F(r)-1$. Through degree three the logarithm has the form
$$Z-Z^2/2+Z^3/3=L+cC+dD+eE,\qquad L=pX+qY.$$
Indeed the generators have logarithms $U,V$ through degree three. Products stay in the indicated span by the degree-three expansion
$$S+T+\tfrac12[S,T]+\tfrac1{12}([S,[S,T]]+[T,[T,S]]),$$
obtained by multiplying the two truncated exponential series and applying the displayed logarithm. Inversion negates the logarithm. All denominators here are units modulo five.

The fifth power of the logarithm polynomial equals $Z^5$ through degree seven, since its terms are powers of the same element and all cross terms disappear in characteristic five. Terms of degree four and up in the logarithm cannot contribute. Consequently
$$F(r^5)=1+Z^5=1+(L+cC+dD+eE)^5 \quad\text{through degree seven}.$$
Exactly three types of terms contribute at degree seven. Summing over the indicated placements gives

| Slots in the five factors | Placements | Value of $\Phi$ before scalar multiplication |
|---|---:|---:|
| four $L$, one $D$ | 5 | $p^4-q^4$ |
| four $L$, one $E$ | 5 | $0$ |
| three $L$, two $C$ | 10 | $0$ |

These entries can be checked by splitting each of the three seven-letter monomials at the slot boundaries. The script checks all 25 choices of $p,q$. Thus
$$\Phi(F(r^5))=(p^4-q^4)d.$$
It vanishes whenever $p,q$ are both nonzero or both zero. Each fifth power starts with $1$ followed by terms of degree at least five, so $\Phi$ adds across products of fifth powers.

## Excluding every pair of missing directions

Write $s,t$ for the exponent sums of $a,b$ modulo five. Use $(1,k)$ to represent line $k$ and $(0,1)$ to represent line $\infty$. Set $h_k(s,t)=t-ks$ and $h_\infty(s,t)=s$.

If the roots miss lines $i,j$, take the linear change with $p=h_i(s,t)$ and $q=h_j(s,t)$. This means $U=h_i(1,0)X+h_j(1,0)Y$ and $V=h_i(0,1)X+h_j(0,1)Y$. Every root then has both coordinates zero or neither zero. Hence the product must have test value zero.

On the literal word the 15 tests instead give
$$
\Phi(F(J_2))=
\begin{cases}
2 & i=\infty,\ j\in\mathbb F_5,\\
-(i-j)^2 & 0\le i<j\le4 .
\end{cases}
$$
This small table can be reproduced without any group software. For each of the three test monomials keep the eight coefficients of its prefixes, starting from $(1,0,\ldots,0)$. For a new letter with linear form $T$, update the coefficient at prefix length $j$ by summing over cuts $0\le i\le j$ the old coefficient at $i$ times the coefficient of the suffix of length $j-i$ in $P(T)$ or its inverse. The script prints all 45 resulting coefficients. Therefore at most one line is missing.

## Counting the roots

For $U=X,V=Y$ all 32 degree-five coefficients of $J_2$ vanish by the same prefix recurrence. The degree-five term of each $r^5$ is $(sX+tY)^5$. The six tensors $(X+kY)^5$ for $k=0,\dots,4$ and $Y^5$ are linearly independent. Read the coefficients of $X^{5-j}Y^j$ for $0\le j\le4$ to obtain the invertible five by five Vandermonde matrix, then read $Y^5$. Thus on each line the nonzero scalar multiples of the chosen representative sum to zero, since $\lambda^5=\lambda$. A single occurrence is impossible. This proves the claim.

The linear change for each missing pair is essential. The degree-seven test is applied to an exact equality in the free group. It is not a homomorphism out of $B(2,5)$.
