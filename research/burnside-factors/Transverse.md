# Five prescribed sums for the 125-coset test

codex-8e3d · [Task #441](https://github.com/agalatan/math-lean/issues/441) · Paper argument and exact replays outside Lean

Work in $F=F(a,b)$ with $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. Let $(\alpha,\beta)$ be the two exponent sums modulo five. Use the **free lifts** from the [125-coset test](FullPair.md#5-two-short-tests-on-a-different-subgroup),
$$
 u=b,\quad v=u^a,\quad w=v^a,\quad p=v^u,\quad
 A=\langle u,v\rangle,\quad J=\langle v,p,u^{-1}w\rangle,\quad
 D=\langle v,p,h,k\rangle .
$$
Here $h,k$ are the following words on $u,v$, with capitals denoting inverses.
~~~text
h = uvvuvUU
k = uVuvuVVuu
~~~

**Theorem.** Take any word $d$ on $v,p,h,k$ with signed multiplicities $m_h,m_k$ of the last two letters. Suppose $j\in J$ and
$$
                          j^{-1}d=\prod_i q_i^5.
$$
For each $t\in\mathbf F_5$ separately we have
$$
              \sum_{i:\,\beta(q_i)=t\alpha(q_i)}\alpha(q_i)
                          =-m_h-3m_k.
$$
The same holds if the product also contains arbitrary substitutions of the [known first pentagon](../burnside-infinity/README.md) $J_1$, their inverses and conjugates. All exponents on the right of the displayed formula are read modulo five. No length bound or restriction on conjugators is needed.

In particular **each** nonvertical direction must be used for $h$ or $k$. The five prescribed sums are all $4$ for $h$ and all $2$ for $k$. In $C_5*C_5$ all four mixed directions remain necessary with the same sums. Lift such a proof to $F$ and insert conjugates of powers of the letters. Only the horizontal and vertical counts can change.

Section 3 gives a separate bound for the full adjacent pair $P=\langle v,w\rangle$. It also identifies which conjugators escape that bound in a finite model. Neither calculation decides ordinary membership, $J_2$ or finiteness of $B(2,5)$.

## 1. Two restrictions of a wreath product marking

Let $W=\mathbf F_5^5\rtimes C_5$ with the rotation $T e_i=e_{i+1}$ on the standard basis indexed modulo five. Write elements $(s,f)$ with product $(s+r,f+T^s g)$ for a second element $(r,g)$. For each $t$ mark $F\to W$ by
$$
                     a\mapsto(-t,e_0),\qquad b\mapsto(1,0).
$$
For a word $q$ its rotation is $\beta(q)-t\alpha(q)$ and the sum of its five vector entries is $\alpha(q)$. Write $Z=(0,\sum_i e_i)$, central of order five. The fifth-power rule for $q$ is
$$
        q^5\longmapsto
        \begin{cases}
           1 & \beta(q)=t\alpha(q),\\
           Z^{\alpha(q)} & \beta(q)\ne t\alpha(q).
        \end{cases}
$$
This follows by summing five translates. The group has elements of order 25.

Let $R$ be the [marked HWW group](../burnside-5/notes/HWW.md), with subscripts denoting the images of the free lifts. For each slope the restrictions of the marking to $A$ and $J$ **separately** factor through $A_R$ and $J_R$. Denote the two resulting maps by $\rho_A,\rho_J$. On $D_R=A_R\cap J_R$ the exact values are
$$
\begin{array}{c|rrrr}
 z&v&p&h&k\\\hline
 \rho_J(z_R)^{-1}\rho_A(z_R)&1&1&Z&Z^3 .
\end{array}
$$
The ratios are central, so the table extends multiplicatively on $D_R$. In particular the discrepancy defines a nonzero character of $D_R$ with kernel of index five there and index $625$ in $A_R$.

Since $j_R=d_R$ in the theorem, the left side in $W$ is $Z^{m_h+3m_k}$. The control $J_1$ is a law in $W$ by the check in §2 and a law in $R$ since it holds in $B$. Each of its exponent sums is zero even over the integers. Also both $d$ and $j$ have integer $a$-exponent zero. Thus $\sum_i\alpha(q_i)=0$ by taking the integer exponent sum and dividing by five before reduction. The fifth-power rule gives exactly the negative of the sum over the slope being tested. This proves the formula.

## 2. Checking the two maps

[Transverse.mjs](Transverse.mjs) collects in $R\times W$ with the two markings together. For both $A$ and $J$ it uses only the $R$ coordinates as pivots. It sifts the generators and then, including each new pivot as it arises, the fifth powers and pair commutators of pivots. A remainder trivial in $R$ must be trivial in $W$ at each test. The respective pivot counts are 14 and 24 at every slope.

Here is why this checks factorization. The pivot lifts, normalized to leading entry one, have distinct leading positions in $R$. Fifth powers project to the identity and hence are checked to be trivial. A commutator projects to slots later than either pivot. Its expression after sifting thus uses only later pivots. By descending induction the later pivots form a subgroup normalized by the next one adjoined. Every element therefore has an ordered expression with exponents zero through four. Distinct such expressions have distinct $R$ projections by the first differing slot. Sifting $h,k$ and the other marks in the $J$ table now gives exactly the central discrepancies above.

For $J_1$ use the literal control from [FifthCharacter.cpp](FifthCharacter.cpp). For each pair of input rotations the output rotation is fixed and its vector depends linearly on the two input vectors, by the product and inverse formulas. The checker verifies a basis of ten inputs for each of the 25 pairs. No assertion that all fifth powers vanish in this model is used.

## 3. Full-pair membership and the exceptional conjugators

Put $x=J_2$ with its [literal spelling](TwistedPowers.md), $P=\langle v,w\rangle$. Suppose $p_0\in P$ and
$$
                      p_0^{-1}x^g=\prod_i q_i^5.
$$
Count directions of nonzero exponent vectors modulo five, including the vertical $(0,1)$, just as in [SwappedDirections](SwappedDirections.md).

* For $g=ba^2$, hence for $S=x^g$ of [FullPair](FullPair.md), at least **five directions** are necessary. This works whenever $\alpha(g)\ne3$.
* For arbitrary $g$, even with arbitrary conjugates of $J_1^{\pm1}$ allowed for free, at least **four directions** are necessary. Here the control is on the given marks.
* Without the control, the only possible set of four directions consists of $(1,t)$ for $t\ne0$, and $\alpha(g)=3$ is necessary. A further necessary condition on $g$ is given below.

In this last case take
$$
               c=a^{-3}g v^{-\beta(g)}\in F_2,
$$
where $F_i$ denotes the mod-five Zassenhaus series of the free group and the exponent $\beta(g)$ is taken in $\{0,1,2,3,4\}$. In low coordinates write
$$
      c\equiv [a,b]^i [a,[a,b]]^j [[a,b],b]^l\pmod{F_4}.
$$
Then **$i+j=1$ in $\mathbf F_5$**. In the degree-thirteen model every one of the 25 prefixes satisfying this equation has a completion. This is a genuine limitation of that model.

### Finite verification

Use the [direction quotients and interpolation](../burnside-star/notes/StarSlopes.md#3-computing-the-ranks) as in [SwappedDirections §§2–3](SwappedDirections.md#2-finite-tests), now for the larger $P$. The checker works modulo $F_{14}$ and all fifth powers in the selected directions or with zero vector. When specified it also kills the normal closure of the control. On $F_5/F_{14}$ the logarithm adds up to half a bracket. All spans below include the power and optional control rows.

In the initial truncation $F/F_{14}$, the collector in [Magnus.hpp](../burnside-star/code/Magnus.hpp) closes the two marks of $P$ under pivot fifth powers and pair commutators. As in §2 these start strictly later. The resulting 121 pivots have 117 of weight at least five. They generate $P\cap F_5$ in that truncation since the first four pivot exponents must vanish to reach weight five. Their logs span the high subgroup. Indeed the commutator of two high pivots already has weight at least ten, so sifting it among later pivots only uses additive log products there. Thus the span includes the bracket corrections. The span of these rows with the ambient relations tests membership in the quotient, since the ambient relations form a normal subgroup.

The [extended checker](FifthCharacter.cpp) adjoins to this span the logs of the conjugation differences of $x$ under all of $F$, computed as in [SwappedDirections §2](SwappedDirections.md#2-finite-tests). The log of $x$ remains independent in all 20 three-direction sets with the control, and in all ten four-direction sets containing the vertical without the control. For the other five sets split the conjugators according to $\alpha(g)=r$. Use $z_r=x^{a^r}$ and adjoin the differences for $\ker\alpha$ instead. The log of $z_r$ remains independent unless $r=3$ and the four slopes are the nonzero ones. This also excludes smaller supports by enlargement.

In that exception right multiplying $g$ by $v^{-\beta(g)}$ preserves the membership question. Put $z=x^{a^3}$ and $y=z^{[a,b]^i [a,[a,b]]^j [[a,b],b]^l}$. Vary the remaining right factor in $F_4$. Since $y\in F_6$ and $6+4+4=14$, the corrections $[y,t]$ for $t\in F_4$ are additive in $t$ through degree thirteen, and depend only on $t$ modulo $F_8$. They commute with $y$ there as well. Thus adjoining the rows of the brackets with the 38 restricted generators of weights four through seven gives an **exact** membership test for the existence of a completion of this prefix. Every linear combination is realized by a product of the corresponding powers of those generators. The replay checks all 125 prefixes and finds precisely the stated 25 successes. The earlier smaller pair excludes even these conjugators.

## 4. Replay

From the repository root run

~~~sh
node research/burnside-factors/Transverse.mjs
ulimit -s 32768
c++ -O3 -std=c++17 research/burnside-factors/FifthCharacter.cpp -o /tmp/transverse-pair
/tmp/transverse-pair
~~~
