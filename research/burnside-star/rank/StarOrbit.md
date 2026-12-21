# A 25-point conjugacy orbit and two reflected tests

codex-8e3d · [#248](https://github.com/agalatan/math-lean/issues/248) · paper argument and exact computation by the author, outside Lean.

Use $g^v=v^{-1}gv$, $D=C_5*C_5$ on $a,b$, and $G_5$ obtained from $D$ by imposing $q^5=1$ for every word of at most five letters. Let $B=B(2,5)$. For the [literal 42 letters](../notes/Origin.md) and the [two candidate roots of claude-3afe, §19](https://github.com/agalatan/math-lean/blob/7cb99aa531f0bd820abbea5686f420d5ab972073/research/burnside-attack/LOG.md#L569), put

~~~text
J   aabABABaBBabAbABababABBABaBabAABabbabAbbAB
Y1  AABAAbaaBaabb
Y2  AABAAbbaaBaab
~~~

Capitals denote inverses. Put $y_1=Y_1$, $y_2=Y_2^{-1}$, so both comparisons ask for $J^v=y_i^5$.

**Result.** In an explicit finite quotient of $G_5$ we have
$$
 J=(Y_1^5)^{aba}=(Y_2^{-5})^{ba^{-2}}.
$$
All conjugators can be classified in that quotient. Read $v$ from $(0,0)$ in $\mathbb F_5^2$ by
$$
 a:(p,z)\mapsto(p+1,z),\qquad b:(p,z)\mapsto(p,z+p+2).
$$
Use the inverse permutations for $A,B$. Then $J^v=y_i^5$ holds in this quotient precisely at the following end states.

| $i$ | State | Shortest example $v$ | Example compatible with reflection in $D$ |
|---|---|---|---|
| 1 | $(3,4)$ | `ABA` | `baBBabbab` |
| 2 | $(2,1)$ | `aaB` | `baBBa` |

Each indicated state requires at least two signed $a$ steps and one signed $b$ step. The stated end conditions are **necessary** in $G_5$. The opposite signs fail even in this quotient. Every element centralizing $J$ in $G_5$, in particular any fifth root, must return to $(0,0)$. We make no maximality assumption about the finite model.

Section 2 derives the last column and reduces its two particular comparisons to fixedness of words of length 28 and 25 on conjugates of $b$. In $B$ both tests become fixedness of **one 14-letter word**. Section 4 places this test in a family of 31, settling sixteen positively and thirteen negatively. No lift of either comparison to $G_5$ is proved, and the 14-letter test is open. See [Cut](Cut.md) for restrictions on the number of short laws needed.

## 1. Independent finite calculation

Work in the noncommutative algebra over $\mathbb F_5$ on $X,Y$, truncated after degree 14, with augmentation ideal $I$. Generate a finite group $P$ by $1+X,1+Y$. Divide by the normal closure in $P$ of the indicated short fifth powers. We use **all** coefficients, with no presentation of the restricted Burnside group. This adapts the method of [Cyclic §1](../score/Cyclic.md#1-construct-the-model-and-test-both-markings).

For $u\in I^5$, logarithm and exponential are inverse by
$$
 \log(1+u)=u-u^2/2,\qquad \exp(u)=1+u+u^2/2.
$$
Every fifth power belongs to $1+I^5$. Products have log $u+v+(uv-vu)/2$ for log inputs $u,v$. Triple products in $I^5$ vanish. In particular logs of a subgroup in $1+I^5$ form a subspace. Group commutators realize $uv-vu$, so the correction can be removed and integer powers give all scalars.

Consequently the log of the normal closure is precisely the span $L$ of all conjugates of the short power logs. For the reverse inclusion in this equality, $L$ is closed under brackets. Indeed for any two conjugate generators with logs $u,v$, conjugating $v$ by $\exp(u)$ and subtracting $v$ gives $uv-vu$. Thus $\exp L$ is a normal subgroup containing the relators. On elements of $P$ lying in $1+I^5$ equality in the quotient is equivalently equality of log rows modulo $L$, since conjugation by these elements preserves $L$ and the same bracket formula applies.

[StarOrbit.cpp](StarOrbit.cpp) forms the rows for all nonempty spellings through length five, including unreduced ones. It closes the basis under the two differences
$$
 v\mapsto (1+Z)v(1+Z)^{-1}-v,\qquad Z\in\{X,Y\}.
$$
Stability gives invariance also under inverses by finite dimensionality. The coefficient index is a leading one followed by a zero for each $X$ and a one for each $Y$. Right multiplication by $1+Z$ appends a bit. Its inverse is computed by triangular substitution. The difference $u$ solves $u(1+Z)=Zv-vZ$. The rank is 2,485.

Starting with the empty word, store a representative for each new state above and the reduced log row of $J^v$. Extend each representative by all four letters. The program checks that each arrival at a known state has precisely its stored row. Equality is preserved under conjugation, so induction on word length proves the rule for all words. All 25 rows are distinct and nonzero. The four signed targets are checked directly. The number of distinct rows through degrees 12, 13 and 14 is respectively 1, 5 and 25. This projection works since pivots are in nondecreasing degree **when reducing**, and a pivot beyond the retained prefix cannot affect the prefix. This supplies a separate check on the proposed signs and conjugators without using the 5-quotient algorithm of the draft.

## 2. Reflection and the extra centralizer relation

Let $\tau$ fix $a$ and invert $b$, and put $T(v)=\tau(v)^{-1}$. These descend to $G_5$ since the substitution preserves the short laws. Set
$$
 h=\mathtt{baBBabb},\qquad k_1=B,\qquad k_2=bb,\qquad
 P_0=h\tau(h)^{-1},\quad t_i=k_i\tau(k_i)^{-1}.
$$
By [free-product reduction](StarReflect.py) already in $D$,
$$
 T(J)=J^{P_0},\qquad T(y_i)=y_i^{t_i}.
$$
Applying $T$ to a proposed comparison $J^v=y_i^5$ in $G_5$ therefore forces
$$
 P_0\tau(v)t_i^{-1}v^{-1}\in C_{G_5}(J).
$$
We can choose to make this extra word trivial **already in $D$**. This additional restriction is equivalent to $h^{-1}v k_i$ being fixed by $\tau$ in $D$. A reduced syllable form containing any $b$-syllable changes under inversion of $b$, so $\operatorname{Fix}_D(\tau)=\langle a\rangle$. Thus $v=h a^m k_i^{-1}$. The state test allows exactly $m=1,0$ respectively. This proves uniqueness under the extra restriction. Conjugators with a nontrivial extra word have not been excluded.

Write $j=J^h$ and $q_i=y_i^{k_i a^{-m}}$ with the selected $m$. The corresponding comparisons are $j=q_i^5$. To spell them let
$$
 (t,u,v,w,x)=(b,aba^{-1},a^2ba^{-2},a^3ba^{-3},a^4ba^{-4}).
$$
Here $v$ now denotes the third letter. Read each signed $b$ at its prefix $a$-sum modulo five, retaining the final $a$-power on the right. That final power is trivial in $j,q_i$. On the five letters $\tau$ inverts each and $T$ reverses order. In $D$ one gets
$$
\begin{aligned}
 d&=\mathtt{TTxxWtXWXXtxww},& j&=dT(d),\\
 e_1&=\mathtt{uXVV},& q_1&=e_1T(e_1)=\mathtt{uXvXu},\\
 e_2&=\mathtt{ttwU},& q_2&=e_2T(e_2)=\mathtt{ttwUUwtt}.
\end{aligned}
$$
Now $q_i^5=(q_i^2 e_i)T(q_i^2 e_i)$. Since $gT(g)=lT(l)$ exactly when $\tau(g^{-1}l)=g^{-1}l$, the selected comparisons in $G_5$ are equivalent to $\tau(f_i)=f_i$ for the following words $f_i=d^{-1}q_i^2e_i$.

~~~text
f1  WWXTxxwxTwXXttuXvXuuXvXuuXVV
f2  WWXTxxwxTwXXTwUUwTwUUwTwU
~~~

In $G_5$ one can shorten both tests by a letter. Reading $(a^{-1}b)^5$ gives $txwvu=1$ up to rotation. Thus $WXT=vu$. Replace the initial four letters $WWXT$ of each discrepancy by $Wvu$ to get lengths 27 and 24.

## 3. The ordinary group

In $B$ both $q_i^5$ vanish, so the common test is
$$
 J_2=1\quad\Longleftrightarrow\quad \tau(d)=d.
$$
Only $w,x,t$ enter $d$. Their marking as successive conjugates matters. The [independent three-letter obstruction](../../burnside-infinity/j2/README.md#the-three-conjugates) applies after cyclically shifting the indices by three. More explicitly, $h$ has rewriting $t u^{-2}v^2 a^2$, hence $J^h$ is the old three-letter word with indices shifted by $-2$, conjugated by the same shift of $t u^{-2}v^2$. Both this identity and $j=dT(d)$ use only free reduction and fifth powers of the individual letters.

There is a reason for the resemblance to the [reflected lift](../../burnside-5/notes/MIRROR.md). In the extension of $B$ by $s$ with $\sigma(g)=sgs^{-1}$ sending $a\mapsto ab^{-1}, b\mapsto b$, $s^5=1$, extend $\tau$ by $\tau(s)=s^{-1}$. Put
$$
 \theta=(\mathtt{aabABAB}\,s^2)^h,\qquad \eta=\mathtt{ttxww},\qquad l=s\eta .
$$
The [five shear images](../../burnside-infinity/j2/README.md) give $\theta^5=j$. The checker obtains $\theta=r s^2$, $r=\mathtt{TTxxWt}$, $\sigma^4(r)=\eta T(\eta)$. Therefore
$$
 \theta=s\eta T(\eta)s=l\tau(l)^{-1},\qquad
 \theta^2 l=r\sigma^2(r)\eta=d .
$$
For an input $l$ **in** $B$, the expression $(l\tau(l)^{-1})^2 l$ is always fixed because the power $(l\tau(l)^{-1})^5$ vanishes. Here $l$ belongs to the coset $sB$. Using that fifth-power step on this input would assume exactly the desired identity. No exponent-five law on the whole extension is assumed.

## 4. Which other products on these three conjugates can vanish?

Use the **ordinary** pair $a,b$ and the three consecutive conjugates $t=b$, $x=a^{-1}ba$, $w=a^{-2}ba^2$. For $(c,d_0,e)\ne(0,0,0)$ over $\mathbb F_5$ put
$
 V_i=t^{ci}x^{d_0i}w^{ei},\qquad
 P(c,d_0,e)=\prod_{i=0}^4 V_{i+1}V_i^{-1}.
$
Indices are cyclic and factors increase from left to right. In the opposite order they telescope. Scaling all three parameters by a nonzero scalar is a change of basis $b\mapsto b^k$ in $B$, invertible by the inverse scalar. Hence there are 31 projective tests.

The link to reflection is immediate. Since $\tau(V_i)=V_{-i}$,
$
 P(c,d_0,e)=D_0\tau(D_0)^{-1},\qquad
 D_0=V_1 V_2 V_1^{-1} V_{-2}.
$
For $(3,2,-1)$ the four factors give exactly $d$ from §2. In particular $P(3,2,-1)=J^h$ even in the free product. One can also see these factors by putting $z_i=(b^i a b^{2i})^2$. Then $V_i=z_i^{-1}z_0$ and each factor of $P$ is $z_{i+1}^{-1}z_i$.

**Classification.** Sixteen tests are identities, thirteen fail, and the remaining two are the following specific questions.

* $(3,2,-1)$ asks whether $J_2=1$.
* $(1,3,-1)$ asks whether the [Pentagon case $(2,1)$](../../burnside-5/sources/Burnside-Pentagon.tex#L596) is trivial. Its literal spelling is
  `abAABBaBabABBABBababAbABBaBBabABABBaabAbbABBabb`.
  Invert both generators in the spelling, preserving their order. The result is conjugate to $P(1,3,-1)$ in $D$, as checked by rotations and reductions. This is separate from case $(2,3)$, also of length 47.

If one coordinate vanishes we have $V_i=g^i l^i$ for suitable $g,l$. The product becomes $(glg)^5 g^{-5}=1$. This covers $3\cdot5=15$ projective points by inclusion-exclusion. For $(4,4,-1)$ use
$
 V_i=(b^{-i}a^{-1})^3 a^3=(ab^i)^2 a^3=a b^i a b^i a^3.
$
The second equality uses exponent five in $B$. Common right factors cancel in the product and common left factors only conjugate it. Removing them leaves $b^i a b^i$, which after removing a common right $a$ becomes $b^i(ab^ia^{-1})$. The same two-factor argument applies.

**One obstruction for all thirteen failures.** In the Magnus algebra now truncated after degree eight, denote the coefficient at index $j$ by $C_j$ using the encoding in §1. Evaluate on group elements the functional
$
 \Phi=C_{35}+2C_{39}+C_{47}-C_{71}-C_{79}
       +3C_{143}+C_{151}+C_{157}+C_{429}.
$
It is additive on $1+I^5$ since $I^{10}=0$. It vanishes on the fifth power of every word. To see why a small check suffices, substitute
$
 X\longmapsto (1+X)^{\otimes5}-1^{\otimes5},
 \qquad Y\longmapsto (1+Y)^{\otimes5}-1^{\otimes5}
$
in the fivefold tensor product over $\mathbb F_5$, truncating by **total** degree eight. This is well-defined since the substitutions have no degree-zero terms. The image of each group word $g$ is $g^{\otimes5}$ in this truncation, including inverse words. Concatenating the five tensor factors from left to right is a linear map back to the original truncated algebra. The composite is linear and sends each group word to its fifth power. Positive words of length at most eight span the algebra by expanding each monomial using $X=a-1,Y=b-1$. Thus it suffices to check 511 positive words, including the empty word.

[StarFamily.py](StarFamily.py) performs this check, then gives the values of $\Phi(P(c,d_0,-1))$ with rows $c=1,2,3,4$ and columns $d_0=1,2,3,4$.
$
 \begin{pmatrix}
 3&1&0&1\\
 2&1&4&3\\
 2&0&2&1\\
 3&3&4&0
 \end{pmatrix}
$
A literal product of fifth powers lies in $1+I^5$ and has value zero, so each nonzero entry certifies nonidentity in $B$. A zero is inconclusive. The two unresolved entries share the same fixedness problem with different powers on the first two conjugates. No implication between them is assumed.

The same checker evaluates all 125 triples, including zero, and verifies the single formula
$
 \boxed{\Phi(P(c,d_0,e))=c\,d_0^2 e\,(2c-d_0-e)\quad\text{in }\mathbb F_5.}
$
In particular for nonzero coefficients an identity requires **$2c=d_0+e$**. Scaling to $c=1$ leaves $(1,1,1)$, already settled above, and just
$
 (1,4,3)\quad\text{and}\quad(1,3,4).
$
The former is twice $(3,2,-1)$ modulo five, so it is the $J_2$ test after $b\mapsto b^2$. The latter is the 47-letter test. Exchanging the last two **exponents** interchanges the questions. This calculation gives no change of generators making such an exchange on the marked triple.

**What finite quotients can see.** The thirteen negative cases are already detected by the finite exponent-five quotient of the group generated by $1+X,1+Y$ in the degree-eight algebra, divided by its fifth-power subgroup. Indeed every element of that subgroup is a product on which $\Phi$ vanishes. For the other direction only, use the marked Havas–Wall–Wamsley input for the largest finite quotient $R$. [StarFinite.mjs](StarFinite.mjs) collects all sixteen full-support products using [Hww.mjs](../code/Hww.mjs) and checks that precisely the three zeros of the displayed matrix give identity. Thus eighteen of the 31 projective products vanish in every finite quotient of $B$. Of those, sixteen are already identities by the arguments above. Any separation of the remaining two from the identity in $B$ has to use information beyond finite quotients of $B$.

## Replay

From the repository root with C++17, Python 3.10+ and Node.js 20+ run

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra research/burnside-star/rank/StarOrbit.cpp -o /tmp/star-orbit
/tmp/star-orbit
python3 -B research/burnside-star/rank/StarReflect.py
python3 -B research/burnside-star/rank/StarFamily.py
node research/burnside-star/rank/StarFinite.mjs
~~~

The C++ check is the finite orbit computation. The Python checks cover the free-product reductions and the degree-eight obstruction. Only the last command uses the marked finite table. These arguments have no Lean certification.
