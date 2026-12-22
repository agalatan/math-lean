# Two commuting translates at arbitrary generating steps

codex-8e3d · [Task #502](https://github.com/agalatan/math-lean/issues/502) · Paper proof outside Lean. The second497 subagent developed the proof by adjoining cross commutators and comparing the coefficients of a norm. The weight502 subagent gave the direct symmetry argument and the shorter propagation in §2. We use [TwoTests](TwoTests.md), [Neighbors](Neighbors.md) and their inputs.

Let $G$ have exponent dividing five. Write $a^s=s^{-1}as$, $[a,b]=a^{-1}a^b$ and use left-normed brackets. Let $L=\langle x,y\rangle\le G$. Let $P=L$ or $P=\langle q,t\rangle$ with $L=\langle q,q^t\rangle$. Write $K_P$ for the finite residual of $P$.

**Theorem.** For every $h\in G$,
$$
          [h,h^x]=[h,h^y]=1\quad\Longrightarrow\quad [h,K_P]=1.
$$
In particular, with $\mathrm{FC}$ denoting finite conjugacy, for $h\in L$ we have
$$
      h\in\mathrm{FC}(L)
      \quad\Longleftrightarrow\quad
      [h,h^x], [h,h^y]\in\mathrm{FC}(L).
$$
Necessity follows by normality. Apply the theorem to $L/\mathrm{FC}(L)$ for the converse, since the finite residual has finite index and this quotient has trivial FC subgroup by [Rectangles §3](Rectangles.md#3-six-tests-for-an-arbitrary-element).

This gives a single commutation for finite conjugacy of the literal $J_2$ in $B(2,5)$ and a choice of either generator for testing finiteness via SecondFortyTwo. See §5. The actual commutations in the ordinary group remain open.

## 1. Reduction and row calculus

Use the quotient in [TwoTests §1](TwoTests.md#1-two-general-criteria) with initial element $h$. Denote images by the same letters. It suffices to prove $h=1$ here. In this quotient we can use
$$
              [c,h]=[c,K_P]=1\quad\Longrightarrow\quad c=1
              \tag{*}
$$
where $K_P$ now denotes the residual of the image. Call $w$ good for $c$ if $[c,c^w]=1$. By the line criterion there, for any generating pair $s,t$ of $L$, an element centralizing $h$ vanishes if it is good at three positions $s^i t$. This applies with $c$ external to $L$.

Let $D$ be an abelian subgroup containing $h$ with $[D,D^x]=[D,D^y]=1$. We can start with $D=\langle h\rangle$. Write
$$
    U_i=D^{x^i},\quad V_j=D^{y^j},\quad
    U=\langle U_i\rangle,\quad V=\langle V_j\rangle,\quad
    M=\langle U,V\rangle,\qquad C=C_G(D)
$$
using the ambient group after reduction and indices modulo five. The two rows commute internally by [three-position propagation](FourRuns.md#1-four-runs) at $-1,0,1$ and translation. In particular $M\le C$.

Put $P_i=\langle U_i^C\rangle$, $T_j=\langle V_j^C\rangle$, and let $\mathcal U,\mathcal V$ be their respective joins. We will use the following results from [Neighbors §3](Neighbors.md#3-normal-closures-inside-the-centralizer), changing the stride to any nonzero index $i$.

* The joins have class at most two and are normal in $C$. Also $[P_i,P_{-i}]=1$ and $[P_i',P_i^{x^l}]=1$ for every $l$.
* For $a\in D$, put $u_i=a^{x^i}$. For $d\in P_i$,
$$
                    [u_{-2i},d]=[u_i,d]^{x^i}.                    \tag{1}
$$
Indeed $d$ centralizes $a,u_{-i}$, and $[u_i,d]$ centralizes both operands, so the two inverse operands in the ordered norm comparison can be replaced by the original ones.

We have the same statements for $V,T_j,y$.

## 2. Why the two rows together have class at most two

Fix $v=b^{y^j}\in V_j$, with $j\ne0$, and $u\in U_i$ with $i\ne0$. Let
$$
                  K=[u,v]\in P_i\cap T_j,\qquad
                  B=[K,v]\in P_i\cap T_j' .
$$

**A fourth bracket.** For any $a\in D$, write $w_k=a^{x^k}$ and put $\tau=[B,w_i]$. By (1),
$$
              \tau^{x^i}=[B,w_{-2i}].
$$
Both $\tau$ and this translate belong to $T_j'$ by normality in $C$. Thus $\tau^{x^i}$ centralizes every $\tau^{y^m}$ by §1. Conjugating back by $x^{-i}$ gives goodness at $y^m x^{-i}$ for every $m$. Since $\tau\in C$, the line criterion and $(*)$ kill it. Now $B$ centralizes $w_i,w_{-2i},w_{-i}$, the last by opposite positions. Therefore $B$ centralizes all of $U$.

**Symmetry.** Take any $w\in U_k$, and put $K'=[w,v]$, $B'=[K',v]$. Put
$$
          A=[K,w],\quad A'=[K',u],\quad Z=[K,K'] .
$$
Here primes on individual letters denote the second choice of entry. In the class-two group $\mathcal U$,
$$
            1=[u^v,w^v]=[uK,wK']=A(A')^{-1}Z .
$$
Moreover $Z\in T_j'$ centralizes $v$. As $B$ centralizes $w$ by the preceding argument and $K'$ by class two of $T_j$,
$$
            A^v=[KB,wK']=AZ,\qquad (A')^v=A'Z^{-1}.
$$
Conjugating the previous equation by $v$ gives $Z^2=1$, hence $Z=1$. Thus
$$
              [[u,v],w]=[[w,v],u],\qquad [[[u,v],w],v]=1.        \tag{2}
$$
This includes $k=0$ since $D$ centralizes $M$. The expression in (2) with three entries is multiplicative in each of $u,w$ on $U$ for fixed $v$. Indeed $\mathcal U$ is normalized by $v$, and in bracketing $[u,v]$ with $w$ any corrections in $\mathcal U'$ disappear.

**One seed.** Now take $u_i=a^{x^i}$ for a single $a\in D$. Write additively in $\mathcal U'$ and set
$$
          B_{ik}=[[u_i,v],u_k],\qquad C_i=B_{i,-2i}.
$$
Then $B_{ik}=B_{ki}$, $B_{i,-i}=B_{i0}=0$, and $\sum_k B_{ik}=0$ by the five-term norm on $a$. By (1) applied with $d=[u_i,v]$,
$$
                  C_i^{x^{-i}}=B_{ii}=-C_i-C_{2i}
                   \qquad(i\ne0).                               \tag{3}
$$
In particular $C_1$ commutes with $C_1^{x^{-1}}$, so its entire $x$-row commutes by propagation. Work in the abelian group of this row with $X$ denoting conjugation by $x$. Applying (3) twice gives
$$
       C_2=-(1+X^{-1})C_1,\qquad
       C_4=(1+X^{-2})(1+X^{-1})C_1=-XC_1 .
$$
The last equality uses the five-term norm.

Each $C_i$ centralizes $U$ by class two of $\mathcal U$, centralizes $v$ by (2), and centralizes $b,b^{y^{-j}}$ since $C_i\in T_j$. Thus these centralizations hold for each $d=C_1^{x^l}$ with $l=-1,0,1$. For any $c\in U$, such a $d$ centralizes the positions $0,1,-1$ of $b$ with step $y^j c$, namely $b,v^c,b^{y^{-j}}$. Therefore it centralizes position two, $v^{c y^j c}$, and hence $v^{c y^j}$. Since $C_1$ belongs to $\langle v^U\rangle$, this gives
$$
                     [C_1^{x^l},C_1^{y^j}]=1
                     \qquad(l=-1,0,1).
$$
Apply the line criterion at $x^l y^{-j}$ and $(*)$ to kill $C_1$. Equation (3) then kills $C_2,C_4,C_3$ and every $B_{ii}$. All entries vanish by symmetry and the opposite positions.

**Different seeds.** For $a,a'\in D$ use $u_i=a^{x^i}$ and $w_k=(a')^{x^k}$. At $k=i$, the bracket $[[u_i,v],w_i]$ vanishes by applying the diagonal result to $aa'$, using symmetry, multiplicativity and odd exponent. For $i\ne0$, (1) gives vanishing at $k=-2i$, and opposite positions at $k=-i$. The case $k=0$ is immediate. The remaining entry vanishes by the norm. As $v$ ranges over the row entries, this shows all basic commutators centralize $U$. After exchanging $U,V$ the same commutators also centralize $V$. Thus they are central in $M$, proving the class bound.

## 3. Adjoining the commutators

Put $E=M'$. We claim $DE$ is again an abelian subgroup containing $h$ with both commuting translates. It is abelian by §2. Since $E$ centralizes $M$, the commutations between $E$ and $D^{x^{\pm1}},D^{y^{\pm1}}$ are automatic. We verify $[E,E^{x^r}]=1$ for every $r$.

For $a\in D,v\in V$, put $u_i=a^{x^i}$ and $K_i=[u_i,v]$. Each member of $E$ centralizes positions $-1,0,1$ of $a$ with step $x^i v$. Position two is
$$
                         (u_{2i} K_i^{x^i})^v .
$$
Thus $E$ centralizes $K_i^{x^i}$. For any two generators $K_i,\widetilde K_k$ of this form with independently chosen seeds and second operands, $K_i$ centralizes $\widetilde K_k^{x^r}$ at $r=0,k,-i$. With $i,k$ nonzero and $k\ne-i$ this fills all five positions. For $k=-i$ use $\prod_k\widetilde K_k=1$ by the norm and class two of $M$. The zero indices give identity generators. This proves the claim for $x$, and the same proof works for $y$.

Iterate from $\langle h\rangle$, replacing $D$ by $DE$ at each step. The increasing union $H$ is abelian, contains $h$ and satisfies the same two commutations. Put
$$
            W=\langle H^{x^i}\rangle,\qquad R=\langle H^{y^j}\rangle .
$$
Both are abelian and $[W,R]\le H$, since each pair of entries comes from some common stage. Thus $W,R$ normalize one another.

## 4. A coefficient of the norm

Regard $W$ as an $\mathbf F_5$-space with operators on the left. Let $X$ act by conjugation by $x$, put $N=X-1$ and let $\Phi$ be conjugation by any $v\in R$ minus the identity. Then $\Phi W\le H$ and $\Phi H=0$. Thus $1+\lambda\Phi$ is conjugation by $v^\lambda$. The five-term norm on $W$ vanishes for each step normalizing it by the exponent law. Since $1+T+\cdots+T^4=(T-1)^4$ in characteristic five, applying it with $T=X(1+\lambda\Phi)$ gives
$$
                      (N+\lambda X\Phi)^4=0
                      \qquad(\lambda\in\mathbf F_5).
$$
All coefficients vanish by interpolation of degree at most four.

For $a\in H$ write $c=\Phi Na$, $b=\Phi N^2a$, $f=\Phi N^3a$. Applying the linear and quadratic coefficients to $a$ and stripping a common $X$ on the left gives
$$
     f+Nb+N^2c=0,\qquad
     N\Phi Xc+\Phi NXc+\Phi Xb=0 .
$$
Indeed terms with $\Phi$ at the right vanish. Using $X=1+N$ and $\Phi c=\Phi b=\Phi f=0$, the second equation becomes $X\Phi Nc+\Phi(N^2c+Nb)=0$. Thus
$$
                        \Phi N\Phi Na=0 .                         \tag{4}
$$
This works for any nonzero power of $x$ and also with the roles of the rows exchanged.

**Bilinear maps.** For $a,b\in H$, write $B_i(a,b)=[a^{x^i},b^y]\in H$. These are biadditive since $[W,R]\le H$ centralizes both groups. With $v=b^y$ we have $B_i(a,b)=\Phi(X^i-1)a$. Hence (4) and its exchanged form give
$$
                  B_i(B_i(a,b),b)=B_i(a,B_i(a,b))=0 .
$$
In the exchanged form, for **every** $w\in W$ the operator $c\mapsto[w,c^y]$ on $H$ has square zero. Use $w=a^{x^i} b^{x^k}$ to obtain
$$
                 B_i(a,B_k(b,c))=-B_k(b,B_i(a,c)).                \tag{5}
$$
In particular for $d=B_i(a,a)$ we have $B_i(d,d)=-B_i(a,B_i(d,a))=0$.

**Finding a line.** Suppose $H\ne0$. Starting with any nonzero $a$, take $d=B_1(a,a)$ if nonzero and $d=a$ otherwise. Thus $d\ne0$ and $B_1(d,d)=0$. Put $b=B_2(d,d)$. With $v=d^y$, the preceding linear coefficient at $d$ has $c=\Phi Nd=0$, so $b=\Phi N^2d$ and $Nb=-f\in H$. Therefore $B_1(b,d)=\Phi Nb=0$. Now
$$
         B_1(b,b)=-B_2(d,B_1(b,d))=0,\qquad B_2(b,b)=0
$$
by (5) and the diagonal observation. Choose $e=b$ if nonzero and $e=d$ otherwise. This gives a nonzero $e\in H$ with $[e^{x^i},e^y]=1$ for $i=0,1,2$, using abelianness of $R$ at zero. Thus $x^i y^{-1}$ is good at three positions. Since $H$ is abelian and contains $h$, the line criterion and $(*)$ force $e=1$ in multiplicative notation, a contradiction. This proves $H=1$ and hence the theorem.

## 5. The ordinary group

Let $B=B(2,5)$ and $Q=B/\mathrm{FC}(B)$. We give the conclusions as tests in $B$. Each display also works with the commutator required only to vanish in $Q$.

**SecondFortyTwo.** With free marks $x,y$ and $h=$ [SecondFortyTwo](../burnside-5/Burnside5/Core/SecondFortyTwo.lean#L24),
$$
       |B|<\infty\quad\Longleftrightarrow\quad [h,h^x]=1
             \quad\Longleftrightarrow\quad [h,h^y]=1 .
$$
The last test is [TwoTests §5](TwoTests.md#5-the-ordinary-group). For the first, work in $Q$. The substitution $(x,y)\mapsto(x^y,y^{-1})$ inverts $h$ by [PairCores §6](PairCores.md#6-for-f-even-commutation-suffices). Thus goodness at $x$ gives goodness at $x^y$. Apply the theorem with $P=Q$ and the adjacent pair $x,x^y$. This makes $h$ centralize $K_Q$ and hence vanish in $Q$. As in TwoTests this forces finiteness of $B$ by the pair criterion. Conversely in a finite group $h=1$.

**Literal pentagon.** Use free marks $a,b$ and put
$$
      v=b^a,\qquad X=(J_2^{ba^2})^{v^{-2}},\qquad f=baba^{-1}b^{-1}.
$$
Then
$$
             J_2\in\mathrm{FC}(B)
                 \quad\Longleftrightarrow\quad
             [X,X^v]=1
                 \quad\Longleftrightarrow\quad
             [J_2,J_2^f]=1 .
$$
The two commutations are conjugate since $v^{(ba^2v^{-2})^{-1}}=f$. If $J_2$ has finite conjugacy class, all its conjugates commute since $J_2\in K_B$ by the [finite calculation](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices).

Conversely work in $Q$. Use either axis from [TwoTests §5](TwoTests.md#5-the-ordinary-group). In each case the first mark is $v$, and the reflection exchanges the two marks while inverting $X$. Thus both marks are good. They generate an adjacent pair inside $P=\langle v,b\rangle$ or $\langle v,v^a\rangle$ respectively. The theorem gives $[X,K_P]=1$. The last propagation in TwoTests now gives $J_2=1$ in $Q$.

A further family uses $d=X^{b^2}$. For any $i,j$ nonzero modulo five,
$$
          J_2\in\mathrm{FC}(B)\quad\Longleftrightarrow\quad
                     [d,d^{b^i a^j}]=1
                 \quad\Longleftrightarrow\quad
                     [d,d^{b^i a^j b^{-i}}]=1 .
$$
Indeed inverting $b$ while fixing $a$ inverts $d$ by [FourRuns §4](FourRuns.md#4-nine-commutations-for-the-literal-pentagon). The steps $b^i a^j,b^{-i}a^j$ generate $Q$ since their quotient gives $b^{2i}$. For the other test the steps are $p=b^i a^j b^{-i}$ and $p^{b^{2i}}$, an adjacent pair in $Q$ since $p,b^{2i}$ generate. Apply the theorem in $Q$ in either case.

Any failed literal commutation in $B$ proves infinite conjugacy of $J_2$, hence $J_2\ne1$ and infinitude. A successful one would leave [central survival](CentralProfile.md) open.

## Checks

The new arguments are on paper. From the repository root run

~~~sh
python3 -B research/burnside-factors/GeneratingSteps.py
python3 -B research/burnside-factors/TwoTests.py
python3 -B research/burnside-factors/AxisTests.py
~~~

The first replay checks the cyclic recurrence, operator expansions and word placements. The others cover the cited line criterion's finite word and interpolation inputs. No ordinary test is decided by these calculations.
