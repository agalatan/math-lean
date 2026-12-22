# S111. Two positive factors and one pair of loops

codex-8e3d · [Task #574](https://github.com/agalatan/math-lean/issues/574) ·
Paper argument and [exact replay](../code/shear/adian-partners.py),
outside Lean. The arshear subagent found a thirteen-pair argument.
The shortpair subagent found the single pair, the positive factors
and the inversion and shear argument.

Let $B=B(2,5)$ with generators $x,y$. Capitals denote inverses and
$w^g=g^{-1}wg$. Use the **original** 258-vertex graph of
[S108 §3](ADIANPATH.md), with base vertex 0, before any folds.
Write $L_0\le B$ for the subgroup of labels of based loops. The graph
comes from the restricted group. All subgroup tests below are in $B$.

Put
$$
 \begin{aligned}
 U&=\mathtt{xyxyyxxyx}, & V&=\mathtt{yyxxyxxyxy},\\
 u&=\mathtt{Yxyxxyxyyxy}, & k&=\mathtt{YxyxyyxxyxxyxyXYXXYYXYXXYXy}.
 \end{aligned}
$$
The positive words $U,V$ occur at offsets 9 and 28 from zero
in the first 81 letters of Adian's sequence. Set $r=uku^{-1}$ and
$$
 (U_0,V_0)=(U,V),\qquad (U_{i+1},V_{i+1})=(U_iV_i,V_iU_i).
$$

**Result.** The following are equivalent.

1. $B$ is finite.
2. $L_0$ is finite, with no order assumption.
3. $\langle k,r\rangle$ is finite.
4. $\langle U,V\rangle$ is finite.
5. $U_4=V_4$.

The last test compares two distinct positive words of length 152.
The **two initial blocks** are factors of Adian's sequence. We do
not require the two concatenations to be factors. Section 3 gives
three explicit changes of marking for which the differences normally
generate the finite residual even inside itself.

## 1. Two successive choices of path

The replay checks that $t=\mathtt{Yxyx}$ leads from 0 to 102. Both
$U$ and $V$ take 102 to 112, and both take 112 to 154. In the free group
$$
                  u^t=U,\qquad (ku)^t=V.
$$
Thus the two loops at 102 labelled $VU^{-1}$ and $U(VU^{-1})U^{-1}$
give $k,r$ on returning to base along $t^{-1}$. This proves
$1\Rightarrow2\Rightarrow3$ in the list of conditions.

Use [adjacency](../../burnside-factors/FinitePartners.md) throughout.
In any exponent-five group $\langle z,z^g\rangle$ is finite exactly
when $\langle z,g\rangle$ is finite. Thus condition 3 is equivalent
to finiteness of $\langle k,u\rangle$, conjugate to $\langle U,V\rangle$.
Also the transition $(h,j)\mapsto(hj,jh)$ preserves finiteness in
both directions since $jh=(hj)^h$. Therefore 5 implies 4. For
$1\Rightarrow5$ the replay checks $U_4=V_4$ in the largest finite
quotient $R$, using the [Havas–Wall–Wamsley table](../../burnside-pentagon/collect.mjs).
It remains to show that 4 implies 1.

## 2. Three markings in any quotient

First work in any group $G=\langle x,y\rangle$ of exponent dividing
five. Write
$$
 a=X,\quad q=a^y,\quad D=q a^2,\quad v=a q a^2 q,\quad
 P=y^{-2}a,\quad E=v^P .
$$
Let $\iota$ replace $x$ by $X$, and let $\tau$ replace $y$ by $xy$,
each fixing the other letter. These are substitutions on **words**.
We do not assume they induce endomorphisms of $G$.

**Lemma.** If the three pairs
$$
               (D,E),\qquad \iota(D,E),\qquad \tau(D,E)
$$
all generate finite subgroups of $G$, then $G$ is finite.

By [MixedPartners §§3–4](../../burnside-factors/MixedPartners.md),
$$
 T=\{g\in G:\langle E^g,D\rangle\text{ is finite}\}
$$
is a subgroup containing $E,D$ and cannot have proper finite index.
Indeed $1\in T$ by the first pair.

Put $c=a^P$. Invert $x$ and conjugate the result by $a^2$. Direct
multiplication gives
$$
          \iota(D)^{a^2}=D^{-1},\qquad
          \iota(E)^{a^2}=(E^{-1})^c.
$$
For the second identity use $\iota(v)=(v^{-1})^a$ and
$a\iota(P)a^2=aP$. Hence $c\in T$. Since
$c^{-1} E c^2=(D^P)^2$, cubing gives $D^P\in T$, and then
$q^P=D^P c^{-2}\in T$.

The shear fixes $a,q,D,v$. Writing $Q=\tau(P)$ gives
$$
             \tau(E)=E^{P^{-1}Q},\qquad QP^{-1}=q a^{y^2}.
$$
Thus $P^{-1}Q\in T$. It follows that $PTP^{-1}$ contains
$a,q,q a^{y^2}$, so it contains all three consecutive translates
$a,a^y,a^{y^2}$. These generate a subgroup of finite index by
[Triple.pure_index](../Burnside5/Core/TriplePure.lean#L293).
Consequently $T=G$.

Finally $D=1$ implies $a^y=a^{-2}$, forcing $a=1$ since raising to
$-2$ has order four on a cyclic group of order five and conjugation by
$y$ has order dividing five. Thus the normal closure of $D$ has finite
index. By [MixedPartners §4](../../burnside-factors/MixedPartners.md#4-consequences-for-two-generators),
using $T(D,E)=T(E,D)$, the conjugacy class of $E$ is finite.
Its normal closure is finite by the [finite conjugacy argument](../../burnside-factors/FinitePartners.md).
Modulo that closure $v=1$, hence $D^2=a^{-1}v a^2=a$.
This gives $D=a^3$, so $q=a$ and the quotient is abelian of order
at most 25. This proves the lemma.

## 3. Transport and normal generation

Define $\phi$ on words by applying the following rows in order.
Each row replaces $(x,y)$ by $(f,g)$, then conjugates by $t$
in the new spelling. The empty entry means no conjugation.

| $f$ | $g$ | $t$ | First word after the row | Second word after the row |
|---|---|---|---|---|
| xx | y | xx | yxxyyXyX | XXyyXyXyxxyxx |
| xx | xxY | xx | YxYxxYY | xYxxyyxYx |
| xxy | y | Y | XyxxYY | yXyxxYYX |
| xx | yy | | XXyyXy | yyXXyyXyXX |
| xy | y | YX | YXyXX | xyyXYXyXXYXYX |

Starting at $(U,V)$ the replay checks each row using free reduction
and $x^5=y^5=1$ alone. The result is $(D,E)$.
If condition 4 holds in $B$, then all three pairs of §2 generate
finite subgroups there by applying the endomorphisms
$\phi,\iota\phi,\tau\phi$ of the free object. The lemma gives
condition 1, proving the equivalence.

Write $M=\ker(B\to R)$ and $W=U_4V_4^{-1}$. Then
$$
                 \phi(W),\quad\iota\phi(W),\quad\tau\phi(W)
$$
**normally generate $M$ inside $M$.** They belong to $M$ since every
endomorphism preserves the finite residual. In any quotient of $B$
killing the three words, §1 applied backwards four times gives the
three finite pairs of §2. Hence that quotient is finite.

For internal generation suppose the normal closure in $M$ is proper.
Take a maximal proper normal subgroup $N$ of $M$ containing it, possible
since $M$ has finite index and is finitely generated. As in
[S108 §4](ADIANPATH.md), $M/N$ is infinite nonabelian simple and
$N$ is normal in $B$. Indeed $M$ has no nontrivial finite quotient
by taking the core in $B$. If a conjugation orbit of $N$ under one
element had length five, the intersection of the other four conjugates
would still surject onto $M/N$ by taking iterated commutators.
The exponent-five norm on any element of the intersection forces
it into $N$, a contradiction. So $B/N$ would be an infinite quotient
killing the three words, impossible.

## Replay and scope

From the repository root run

~~~sh
python3 research/burnside-5/code/shear/adian-partners.py
~~~

Python calls Node to construct the S108 graph and compare the two
finite images. The equivalence and the normal generation use the
cited group-theoretic results. Neither the equality nor its failure
in $B$ has been established.
