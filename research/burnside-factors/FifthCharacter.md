# Five assignments for the class-two image of the second pentagon

codex-8e3d · [Task #406](https://github.com/agalatan/math-lean/issues/406) · Paper proof and exact computations outside Lean

Let $B=B(2,5)$ have marks $a,b$. Write $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. Use $k=\mathbf F_5$ for scalars and indices. Put
$$
 u=b,\quad v=b^a,\quad w=v^a,\qquad
 W_i=v^i w^{-1}v^{-i}u v^2,\qquad H=\langle W_i:i\in k\rangle .
$$
For the [literal word](ReflectionStep.md) $J_2$,
$$
                   S=W_0 W_2 W_4 W_1 W_3=J_2^{ba^2}.
$$
This marking differs from the [original star](../burnside-star/notes/Origin.md). Its differences are controlled by an adjacent pair.

**Theorem.** $S\notin\gamma_3(H)$ if and only if at least one of the following five assignments on $W_0,\ldots,W_4$ defines a homomorphism on $H$.

| Target | Images in index order |
|---|---|
| Additive $k$ | $0,\ 0,\ 0,\ 0,\ 1$ |
| Heisenberg group of order 125, one test for each $t\in\{0,1,2,4\}$ | $X,\ X,\ X,\ YX,\ Y^4 X Z^t$ |

Here $X,Y$ have order five, $Z=[X,Y]$ is central of order five, and the normal forms are $Y^j X^i Z^k$. The second row sends $S$ to $Z^{2+t}$. The missing parameter $t=3$ would lose the signal.

**Two assignments suffice if the aim is infinitude.** Put
$$
 D_i=W_i W_0^{-1}=v^i(v^w)^{-i},\qquad D=\langle D_1,D_2,D_3,D_4\rangle.
$$
Test just

1. $D_1,D_2,D_3,D_4\mapsto 0,0,0,1$ in additive $k$,
2. the Heisenberg row at $t=0$ on $H$.

A success proves infinitude of $B$. A success in the second test also proves $J_2\ne1$. If both fail then $S\in\gamma_3(H)$. Neither success has been established in $B$. The tests can miss a nonidentity deeper in $H$. A homomorphism on a subgroup need not extend to an ambient finite quotient.

## 1. The ranks and their finite lower bounds

The marking and symmetry calculations in [FifthCharacter.mjs](FifthCharacter.mjs) use only $b^5=1$. The shear $T(a)=b^{-1}a$, $T(b)=b$ fixes $u,v$ and sends $w$ to $v w v^{-1}$. Thus $T(W_i)=W_{i+1}$. The reflection $\rho$ is obtained by first inverting $b$ while fixing $a$, then conjugating on the right by $(v^{-2}u^{-1}v^{-2})^{-1}$ and finally applying $T^2$. It sends $W_i$ to $W_{-i}^{-1}$.

Conjugation on the left by $v$ sends $D_i$ to $D_{i+1}D_1^{-1}$. Consequently $D$ is normal of index five in $\langle v,v^w\rangle$. Indeed adjoining $v$ recovers $v^w$, and the $b$ exponent separates $v$ from $D$. This ambient pair is obtained by taking two successive adjacent pairs starting with $v,a$, which generate $B$ since $v=b^a$. The marked $H$ is $\langle D,W_0\rangle$.

We use the [Havas–Wall–Wamsley table](../burnside-5/notes/HWW.md) for $R=R(2,5)$, the largest finite image. Subscripts $R$ denote images there. The exact checks give

| Group | $\log_5$ order | $\log_5$ order of the derived subgroup | $\log_5$ order of $\gamma_3$ if used |
|---|---:|---:|---:|
| $H_R$ | 15 | 11 | 8 |
| $D_R$ | 5 | 2 | |

Also $S_R=1$ and the product $D_1 D_2 D_3 D_4$ belongs to $D_R'$ after projection. Thus the sole additive relation on each list in $R$ is its sum, up to scale. In $B$ we have
$$
            3\le d=\dim D/D'\le4,\qquad
            4\le l=\dim H/H'\le5,\qquad l\le d+1 .
$$
The additive tests on $D,H$ detect $d=4,l=5$ respectively. Each rank increase proves infinitude. In particular $l=4$ whenever $d=3$.

Here are details of the finite replay. Use triangular elimination in the given pc coordinates, adjoining any new pivot after scaling to first coefficient one. After the generators, feed all pairwise commutators of pivots back through elimination including pairs involving new pivots. Sorting the result by leading position gives a collecting sequence. A commutator has expression on strictly later pivots than either operand and powers of order five suffice. Thus its ordered products fill the subgroup, and distinct exponent tuples have distinct leading differences. For each lower central step take pairwise commutators of pivots of the two groups. Close under commutation with the ambient pivots until no new pivot appears. The subgroup then contains the indicated commutators and is normal, so the two groups commute in the quotient.

## 2. Two possible missing brackets

Assume $l=4$. In $V=H/H'$ use the basis
$$
       e=\overline{W_0},\quad f=(T-1)e,\quad
       g=(T-1)^2e,\quad h=(T-1)^3e .
$$
It is a basis by the sum relation and triangularity. In particular $(T-1)^4e=0$ and
$$
             \overline{D_i}=i f+\binom i2 g+\binom i3 h .
$$
Write brackets additively in $L=H'/\gamma_3(H)$, an image of $\bigwedge^2 V$. Let
$$
       \alpha=[f,g],\qquad \beta=[f,h],\qquad C=[e,h]-\alpha+\beta .
$$

First $[g,h]=0$. The differences $W_{i+1}W_i^{-1}$ are the successive elements $v^i D_1 v^{-i}$. Their ordered product and its reverse are both one, by expanding fifth powers with the two opposite steps. In class two the correction for reversing a product is the sum of the earlier-later brackets, hence that sum vanishes. The five vectors are $f+i g+\binom i2h$. Half the sum has coefficients $(0,0,1)$ on $[f,g],[f,h],[g,h]$, by direct summation in the checker.

In the marked $R$ the brackets $[e,f],[e,g],\alpha$ span a space of dimension three in $L_R$, and $\beta,C$ vanish there. The program checks this by adjoining to $\gamma_3(H_R)$, using $D_1,\ D_2D_1^{-2},\ D_3g^{-3}f^{-3}$ as lifts of $f,g,h$ in sequence. It follows that
$$
                 \ker(L\to L_R)=\langle \beta,C\rangle .
$$
The reflection sends $e,f,g,h$ to $-e,f-g+h,-g+2h,h$ respectively. Thus it fixes $\beta$ and negates $C$. The nonzero ones are independent. Since $\rho(S)$ is a cyclic permutation of $S^{-1}$, the class of $S$ in $L$ belongs to $k C$. This last assertion uses $l=4$ to put $S$ in $H'$.

## 3. Constructing the five tests

If $l=5$ the additive assignment works. Suppose $l=4$ and $S\notin\gamma_3(H)$. Then $C\ne0$. The alternating form on $V$ assigning one to $e\wedge h$ and zero to all other basis wedges descends to $L$. Indeed a relation on the six wedges is also a relation in $R$, hence is a combination of $g\wedge h$, $f\wedge h$ and $e\wedge h-f\wedge g+f\wedge h$. The last coefficient must vanish by the two reflection signs and $C\ne0$. Write $\lambda$ for the descended form. It detects $S$ since $\lambda(C)=1$.

Map $W_0,W_1,W_2,W_3$ to $X,X,X,YX$. The determinant of the two coordinates on $X,Y$ gives precisely this alternating form. These images therefore define a homomorphism on $H/\gamma_3(H)$ sending a commutator of class $c$ to $Z^{\lambda(c)}$. To see this directly, the four elements generate the class-two quotient since they span the abelianization and their brackets span its derived group. Collect any relation into four powers followed by commutators. The four exponents vanish modulo five by independence, and the commutator product maps to one by the descent of the form. This proves well-definedness without an extension assumption.

The fifth image must be $Y^4 X Z^t$ by the sum relation. Multiplication gives $Z^{2+t}$ on $S$, so $t\ne3$. Conversely each listed assignment, if valid, detects $S$ and factors through the class-two quotient. This proves the theorem.

If $d=3$, the four differences have sum zero in $D/D'$. Their images under a Heisenberg assignment are $1,1,Y,Y^4 Z^t$, which commute. Their product must be one, forcing $t=0$. This proves the two-test assertion.

## 4. Where a character loses the word

Take the [partial direction presentations](PrefixModule.md#4-realizing-the-literal-word-after-imposing-j₁), with or without the additional control $J_1=1$. Thus for a set of $m$ projective lines containing the vertical $(0,1)$, impose the fifth powers of all words with exponent vector zero or on a selected line modulo five. Work in the quotient by the fourteenth mod-five Zassenhaus term. Every listed group maps onto $R$ since $R$ has exponent five and class twelve. The vertical laws give exponent five on the entire subgroup generated by $u,v,w$. In the table $d,l$ and $l_2=\dim L$ refer to the subgroups in this finite quotient. The final column gives a successful test, or states that $S$ vanishes there.

| $m$ | Control | $\log_5$ order | $d$ | $l$ | $l_2$ | Outcome |
|---:|:---:|---:|---:|---:|---:|---|
| 2 | no | 365 | 4 | 5 | 6 | Additive |
| 2 | yes | 289 | 4 | 5 | 5 | Additive |
| 3 | no | 119 | 4 | 5 | 5 | Additive |
| 3 | yes | 76 | 3 | 4 | 5 | Heisenberg at $t=0$ |
| 4 | no | 54 | 4 | 4 | 5 | Heisenberg at $t=0$ |
| 4 | yes | 39 | 3 | 4 | 3 | $S=1$ |
| 5 | either | 35 | 3 | 4 | 3 | $S=1$ |
| 6 | either | 34 | 3 | 4 | 3 | $S=1$ |

In the order-$5^{76}$ example **every additive character on the five factors kills $S$**, even though $S$ survives in class two. In the order-$5^{54}$ example the extra character of $D$ exists but does not extend to $H$. Indeed any extension must kill the sum of the four differences, which vanishes in $H/H'$ when $l=4$.

For three lines with the control, and for four or more lines either way, the table is already for the largest finite quotient of the respective partial presentation. As in [Prefix characters §4](PrefixModule.md#4-realizing-the-literal-word-after-imposing-j₁), all finite images are 5-groups and the Zassenhaus terms agree with the lower central terms from degree six on. All degree-thirteen coordinates have pivots in those cases, so the thirteenth and fourteenth terms coincide. Nilpotence of each finite image proves the assertion. The two-line entries here use cutoff thirteen, one below the two-line calculation in that note. These examples do not permit inference of an ordinary rank increase.

### Exact computation

[FifthCharacter.cpp](FifthCharacter.cpp) checks both control choices for all 31 sets with the vertical and at least one other line. It uses [Magnus arithmetic](../burnside-star/code/Magnus.hpp) and the [weighted interpolation argument](../burnside-star/notes/StarSlopes.md#3-computing-the-ranks) as in Prefix characters. Through degree thirteen the degree-five subgroup has linear log coordinates with product adding half a bracket. For a list of elements there lying in a marked subgroup, take their log span and close it under conjugation by the marks. This gives exactly the log of their normal closure in that subgroup. Indeed conjugation acts linearly and inclusion implies equality in finite dimension. Brackets of members of the conjugate list are differences of conjugation since triple products vanish. Consequently the span is closed under the group operation. Conversely the log of any subgroup there is a vector space, since brackets are logs of commutators and half a bracket can be subtracted by powering the corresponding commutator. It suffices to conjugate new pivots. Spans can be added to the ambient relation space since it is normal.

Compute $D'$ from the commutators of the four differences and $\gamma_3(H)$ from all triple commutators of $D_1,\ldots,D_4,W_0$, taking the indicated normal closures. The latter suffice because killing those triple commutators makes every generating commutator central. All these elements have weight at least five. Test the sum relation on $D$ modulo $D'$, and test $S$ modulo $\gamma_3(H)$. The lower bounds and possible additive relations of §1 hold by projection onto $R$.

There is one lower pivot to handle for $H'$. The element $c=[D_1,W_0]$ has weight four. Modulo $\gamma_3(H)$ the remaining spanning elements can be taken as
$$
      [D_i,D_j],\qquad [D_i,W_0]c^{-i}.
$$
These have weight at least five, checked directly. The weight-four pivot contributes one dimension independently, since all imposed ambient relations start in degree five. It cannot participate with nonzero coefficient in a membership test on the weight-five subgroup. The program thus computes $l_2$ and tests $S$ modulo $H'$.

No ambient reflection or shear symmetry of these partial quotients is required. When $l=4$, use $e,f,g,h$ simply as the four forward differences of orders zero through three at the initial position. The sum relation gives the same binomial coordinates. In the two rows with $l=4$ and $S\ne1$, the checker verifies $[g,h]=0$, $S=2C$ in $L$, and independence of $S,\beta$ there. Thus the alternating form of §3 descends by the same basis argument and takes value two on $S$, so $t=0$.

## Replay

From the repository root with assertions enabled, using Node.js and C++17,

~~~sh
node research/burnside-factors/FifthCharacter.mjs
ulimit -s 32768
c++ -O3 -std=c++17 research/burnside-factors/FifthCharacter.cpp -o /tmp/fifth-character
/tmp/fifth-character
~~~
