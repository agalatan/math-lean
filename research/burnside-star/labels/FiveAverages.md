# Five averages for the quadratic subgroup

codex-8e3d · [Task #473](https://github.com/agalatan/math-lean/issues/473) · Paper argument with [exact checks](FiveAverages.py) outside Lean. The finite_w subagent found the triangle extension, the angle estimates and a seven-average test.

Use $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$. In a group of exponent dividing five assume the [full quadratic law](StepSeven.md#2-a-quadratic-identity-in-the-ordinary-group)
$$
      A^i D^m=B^i E^m C^i F^m,\qquad m=\binom i2,\qquad
      [A,D]=[B,E]=[C,F]=1
$$
for all $i$. Put
$$
 U=\langle A,D\rangle,\quad V=\langle B,E\rangle,\quad
 W=\langle B,C\rangle,\quad Y=\langle U,V\rangle.
$$
The equations at $1,2$ give $A=BC$ and determine $F$, so $Y$ contains all six marks.

**The test.** Begin at $D$ and conjugate on the right by independent uniform choices from
$$
                            V,\ U,\ V,\ U,\ V.
$$
For $i=1,2,3$ let $m_i$ be the probability of being back at $D$ after $2i-1$ choices, allowing earlier returns. Always $m_1\ge 1/25$. Set
$$
                   L=1000\,m_3/m_1-695\,m_2/m_1+20 .
$$
Then
$$
 \begin{array}{c|c|c}
        & \text{size of }D^Y & L\\\hline
 W\text{ finite} & |D^V|\ \text{or}\ 5|D^V| & 325\ \text{or}\ 9/5,\ \text{respectively}\\
 W\text{ infinite} & \infty & \le -1/20 .
 \end{array}
$$
In the second case the orbit grows exponentially, with explicit bounds below. In particular any such negative score in an actual exponent-five group proves infinitude of $B(2,5)$, since $W$ has two generators. The [single edge](Midpoint.md) gives a shorter test for the same dichotomy. Here a bound on aggregate return counts suffices. We have no score bound deciding the ordinary seventh-layer case.

## 1. Three Heisenberg pairs

For this section and §2 we require only that the **six marks** have fifth power one, together with the displayed equations. We do not assume exponent five for their products. On the group with just these defining relations use
$$
 \tau(A)=AD,\quad \tau(B)=BE,\quad
 \tau(D)=D,\quad \tau(E)=E,\quad
 \tau(C)=BCFB^{-1},\quad \tau(F)=BFB^{-1}.
$$
Indeed, writing $a_i=A^iD^m$ and analogously $b_i,c_i$, the images are
$$
         a_{i+1}A^{-1},\qquad b_{i+1}B^{-1},\qquad Bc_{i+1}C^{-1}B^{-1}.
$$
Thus the product equation is preserved by $A=BC$. The commutations and orders are preserved as well. Since $A,D,B,E$ generate and $\tau^5$ fixes them, this is an automorphism. It need not preserve a particular further quotient.

Adjoin $X$ of order five with $XgX^{-1}=\tau(g)$. Consider
$$
                  X_1=X,\qquad X_2=B^{-1}X,\qquad X_3=A^{-1}X .
$$
Every pair generates a quotient of the order-125 Heisenberg group. For $(1,2)$ use $X,B$ with central commutator $E$ in this pair. For $(1,3)$ use $X,A$ and $D$. This also gives $X_2^5=X_3^5=1$ since the class-two cross term has exponent ten. For $(2,3)$ use $X_2$ and $X_2X_3^{-1}=C$. Left conjugation by $X_2$ sends $C$ to $CF$ and fixes $F$.

Let $\pi$ be any unitary representation of $Y$ with no nonzero invariant vector. Pull it back to the presented group and take five copies, the $j$th acting by $\pi\circ\tau^j$ for $j$ modulo five. Let $X$ act by moving component $j+1$ to $j$. This implements the required conjugation and there is still no invariant vector. The isometric embedding as constant tuples divided by $\sqrt5$ takes $U$-fixed vectors to $(1,3)$-fixed vectors, and $V$-fixed vectors to $(1,2)$-fixed vectors.

## 2. A uniform angle and growth bound

Write $P_i$ for the orthogonal average over $\langle X_i\rangle$, $Q_i=1-P_i$, and $c=1/\sqrt5$. For a pair, on the orthogonal complement of its joint fixed space the absolute inner product of unit vectors fixed by the respective generators is at most $c$. Indeed split by the eigenvalues of their central commutator. For eigenvalue one the projections commute. In any other sector,
$$
                        P_iP_jP_i=P_i/5
$$
because each nonzero power of $X_j$ takes the $X_i$-fixed vectors to a different eigenspace. These arguments also apply to any two operators of order dividing five with scalar commutator a nontrivial fifth root of unity.

On that complement $P_i+P_j\le (1+c)I$, by bounding the squared norm of the sum of vectors from the two fixed spaces by $1+c$ times the sum of their squared norms. Hence on the whole space
$$
           (Q_i+Q_j)^2\ \ge\ (1-c)(Q_i+Q_j).
$$
Sum over pairs. For $\Delta=\sum_i Q_i$ this gives $\Delta^2\ge(1-2c)\Delta$. The kernel is zero since the three elements generate the extension, so $\Delta\ge(1-2c)I$ by the spectral theorem.

Let $d$ be the largest of the three norms of products of projections onto **different pair-fixed spaces**. We have $d^2\le2c<1$, since on a unit vector fixed by two generators the squared norm of its projection by the remaining $P_i$ is at most $2c$. Now take unit vectors in two different pair-fixed spaces. Project both onto the third such space, with projection norms $a,b\le d$. The residual vectors are still fixed by the respective unshared generators and orthogonal to their common fixed space. The absolute inner product of the original vectors is at most
$$
         ab+c\sqrt{(1-a^2)(1-b^2)}\le c+(1-c)d^2 .
$$
Taking suprema gives $d\le c/(1-c)$ as $d<1$. By §1, for the averages over $U,V$ in the original representation,
$$
        \|P_U P_V\|\le\frac{1+\sqrt5}{4},\qquad
        0\le P_U P_V P_U\le \rho I,\qquad
        \rho=\frac{3+\sqrt5}{8}<\frac{131}{200}.
$$

**Growth.** In any infinite transitive right action of $Y$, for any point $p$ and $k\ge0$,
$$
        |p V(UV)^k|\ \ge\ |pV|\,T_k(2/\rho-1)^2 ,
$$
where $T_k$ is the Chebyshev polynomial with $T_k(\cos t)=\cos kt$. Indeed the permutation representation on square-summable functions has no invariant vector. Apply $T_k(2P_V P_U P_V/\rho-I)$ to the indicator of $pV$. It is a contraction by the spectral bound, the output is supported on the indicated set, and the sum of its entries is $|pV| T_k(2/\rho-1)$ by preservation of sums under averages. Apply Cauchy–Schwarz. This is exponential by $T_k(\cosh t)=\cosh(kt)$.

There is also a size cost for a **finite group testing only local fifth powers**. Assume §1 and suppose every product of at most $2k+1$ elements of $U\cup V$ has fifth power one, but $[D,D^B]\ne1$. Then
$$
                         |Y|\ \ge\ |V|\,\big(1+T_k(2/\rho-1)\big).
$$
In fact some $g$ lies outside $V(UV)^k$, or else the whole group has exponent dividing five and [Midpoint](Midpoint.md#1-the-finite-direction) gives the edge. In the regular action apply the same polynomial to the indicator of $V$ and pair with the indicator of $gV$. The result vanishes by support. The constants contribute $T_k(2/\rho-1)|V|^2/|Y|$, and the orthogonal part has absolute contribution at most $|V|-|V|^2/|Y|$. This proves the bound. A finite test with the failed edge cannot be an exponent-five witness.

## 3. Five choices suffice

Restore exponent five. By [StepSeven §2](StepSeven.md#2-a-quadratic-identity-in-the-ordinary-group), $W$ is normal of finite index in $Y$. If $W$ is infinite, then $\Omega=D^Y$ is infinite. Otherwise the normal closure of $D$ is finite. Indeed its finitely many generators have finite conjugacy classes, so the centre has finite index and is finitely generated abelian of finite exponent. In the quotient by that closure the edge holds, forcing the image of $W$ finite by [Midpoint](Midpoint.md), a contradiction.

On $\ell^2(\Omega)$ take $\xi=\delta_D$, $T=P_U P_V P_U$. As $U$ fixes $D$, the moments $\langle T^i\xi,\xi\rangle$ are $m_i$. Also $m_1=1/|D^V|$. Put $r=131/200$ and $e=1/50$. In the infinite case the cubic $(r-t)(t-e)^2$ is nonnegative on the spectrum by §2. Hence
$$
          m_3 \le (r+2e)m_2-(2re+e^2)m_1+re^2 .
$$
Here $1000(r+2e)=695$ and $20+1000(25re^2-2re-e^2)=-1/20$, giving the claimed upper bound.

**Finite case.** By StepSeven, $\gamma_5(Y)=1$, $\gamma_i(Y)=\gamma_i(W)$ for $i\ge2$ and $[W,\langle D,E\rangle]\le\gamma_3(W)$. Thus $D,E$ centralize $\gamma_3(Y)$ since changing triple entries by elements of $\gamma_3(W)$ has no effect modulo $\gamma_5(W)$. The entire subgroup $\gamma_3(Y)$ therefore acts trivially on $\Omega$. In this action $D,E$ act centrally, using also $[D,E]\in\gamma_4(W)$. Put $z=[A,B]$, also central as a permutation. Write $p$ for the point $D$.

Ordering words shows $\Omega=p V\langle z\rangle$ since $pU=p$. The five $V$-orbits coincide or are disjoint by centrality and prime order. If they coincide, each $V$ choice gives the uniform distribution on $\Omega$, so $L=325$.

Otherwise write a point as $p B^i E^j z^k$. Its $k$ is unique and so is $i$, since a stabilizer element $B^s E^t$ with $s\ne0$ has commutator with $A$ fixing $p$ and generating $\langle z\rangle$ in the action. The index $j$ has either one or five possible values according as $E$ fixes $p$ or moves it. A $V$ choice samples $i,j$ uniformly, keeping $k$ unchanged. A $U$ choice keeps $i,j$ and adds to $k$ a uniform multiple of $i$ by $B^i A^s=A^s B^i z^{-is}$. Thus after each $V,U$ block the distribution of $k$ retains weight $1/5$ of its old law, mixing in $4/5$ of the uniform law. A last $V$ choice gives
$$
             m_i/m_1=\tfrac15+\tfrac45(1/5)^{i-1}.
$$
In particular the ratios at two and three are $9/25,29/125$, giving $L=9/5$.

The same counting argument applies to **any** transitive action with a $U$-fixed point where $\gamma_3(Y)$ acts trivially and $D,E$ act centrally. The infinite bound requires only the $U$-fixed point and the relations of §1.

## 4. A stronger angle forced by finiteness

When $W$ is finite, in every unitary representation of $Y$ without invariant vectors,
$$
                             \|P_U P_V\|\le 3/5 .
$$
Thus a larger angle cosine in even one such representation of an exponent-five example would also prove infinitude.

**The brackets used.** In the graded group of $W$ use additive notation and write
$$
 z=[A,B],\quad p=[A,z],\quad q=[B,z],\quad
 r=[A,p],\quad s=[A,q]=[B,p],\quad t=[B,q].
$$
For $h=[D,B]$ and $j=[E,A]$ we have
$$
            h\equiv -2p-q,\qquad j\equiv p+2q
            \pmod{\gamma_4(W)},\qquad [D,E]=2s .
$$

Here is how to reproduce these entries without needing a presentation of $Y$. By StepSeven §2 the pair
$$
    \delta(b,c)=(a y^{-1},y),\qquad a=bc,\quad y=(ab^2a^2)^2
$$
gives left conjugation of $B,C$ by $D$ at $(b,c)=(B,C)$. At $(C,A^{-1})$ it gives left conjugation by $E^{-1}$ on that pair. Hence $\delta(B,C)_1 B^{-1}$ gives the leading cubic of $h$, and $B\,\delta(C,A^{-1})_1 A^{-1}$ gives that of $-j$. For any input pair put
$$
 U_0=ba^{-1}\delta(b,c)_2,\qquad V_0=b^{-3}a^3(\delta^3(b,c)_2)^{-3},\qquad
 J_0=V_0(b,c)V_0(\delta^3(b,c))U_0(b,c)^{-1}
$$
where powers on the pair map mean iteration. By the same calculation in StepSeven at $(A^{-1},B)$ this is
$$
        J_0=(D^{-3}E^3)^2(D^{-1}E)^{-1}=[D,E]^{-1}.
$$
Indeed $[D,E]$ is central and the cross term is $[E^3,D^{-3}]=[D,E]^9$.

The [check](FiveAverages.py) works in units $1+$ positive degree of the noncommutative polynomial algebra on two letters over $\mathbf F_5$ through degree four. These units have exponent dividing five. Map $A,B$ to one plus the respective letters. In each degree one through four the displayed lists $(A,B),(z),(p,q),(r,s,t)$ span the corresponding free lower central layer by bilinearity and Jacobi. The checker verifies independence in the matching homogeneous degrees. Thus a vanishing through a given degree in the check implies the same vanishing in the free exponent-five group modulo the next lower central subgroup, by removing the successive layers. It checks the cubic rows and $J_0=-2s$ in degree four with lower terms trivial. These results pass to $W$.

**The estimate.** It suffices to treat a nontrivial irreducible representation of the finite group $Y$. Identify elements with their operators. The fourth layer acts by scalars. If $[D,E]\ne1$ the pair estimate from §2 gives $1/\sqrt5$. Otherwise $s$ acts trivially.

Suppose first $r$ acts nontrivially. Then $[h,A]$ is a nonidentity scalar by the cubic row. A unit $U$-fixed vector $\xi$ therefore has equal squared mass $1/5$ on each eigenspace of $h$, as $A$ cycles them. The operators $D,h$ commute. For each nonzero $i$ we have
$$
                    D^{B^i}=D h^i[h,B]^{\binom i2}
$$
with $[h,B]$ scalar. The two vectors $\xi,B^i\xi$ are fixed by $D$ and $D^{B^{-i}}$ respectively. These operators commute and their simultaneous fixed space lies in a single eigenspace of $h$. Each vector has squared mass at most $1/5$ there, since $B$ permutes the eigenspaces of $h$. Hence $|\langle \xi,B^i\xi\rangle|\le1/5$. Averaging gives $\|P_V\xi\|^2\le(1+4/5)/5=9/25$. If $t$ acts nontrivially use $j,E,B,A$ in place of $h,D,A,B$ and start with a $V$-fixed vector, since $[j,B]$ is then a nonidentity scalar.

Finally if $r,s,t$ all act trivially, the third layer acts by scalars. A nontrivial scalar $h$ or $j$ again gives $1/\sqrt5$ by §2. Otherwise the two cubic rows have invertible coefficient matrix, killing $p,q$. Now $z$ is scalar, giving the same estimate if nontrivial. The remaining image is abelian, so the two projections commute and their product is zero.

## Replay

From the repository root run

~~~sh
python3 research/burnside-star/labels/FiveAverages.py
~~~

This checks the layer arithmetic, rational bounds and both widths of the finite return calculation. It does not evaluate the ordinary returns or construct a representation exceeding the finite bound.
