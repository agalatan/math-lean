# S146. Covering the inputs and outputs that miss all 290 tests

codex-8e3d · [Task #673](https://github.com/agalatan/math-lean/issues/673) ·
[#48](https://github.com/agalatan/math-lean/issues/48) · Paper argument.
The morecosets subagent proposed recovering both orders of a row
difference and using a finite family of rows with trivial common
partner intersection.

Let $B=B(2,5)$ have marks $x,y$. Two elements are partners if they
generate a finite subgroup. Put $F(v)=\{g:g\text{ partners }v\}$,
a [subgroup](../../burnside-factors/PartnerSubgroup.md).
Use [S145](TWENTYNORMS.md) at a **fixed** $j$ on the subgroup
$C$ of the finite residual fixed by both individual generator inversions.
Call an input exceptional if it has no hit among its 290 comparisons.
Write $Q_j(u)=q_{0,1}=([x,ux^j]s)^5$, with $x^s=xy,y^s=y,s^5=1$.
Measure length by signed word length in $x,y$.

Choose a fixed nonempty finite list $\mathcal V$ of input marks.
Each is obtained as a member of the pair after swaps, inversions and
replacements $(p,q)\mapsto(pq,q)$ starting with $(x,y)$.
We also allow fixed conjugates and nonzero powers modulo five.
For instance one can use $y$ and all $xy^\ell$.

**Test.** For exceptional inputs $u$ of length at most $n$, cover
each input or its output, with any mix of the following labels.

| Object | One label covers |
|---|---|
| Input $u$ | A left or right coset of $F(v)$ with $v\in\mathcal V$ |
| Output $Q_j(u)$ | A left or right coset of $F(xy^\ell)$ with $\ell\bmod5$ |

If the shear moves a maximal proper normal subgroup of the
finite residual, the minimum total number of labels grows faster
than every polynomial in $n$. Thus a polynomial bound through
unbounded radii suffices for shear stability. In particular it
suffices to bound the number of **distinct outputs** at the
exceptional inputs. A norm at any start and either stride $1,-1$
may replace $Q_j(u)$ separately at each input. Indeed $T(v)=svs^{-1}$
shifts the start, and $\tau$ inverting $y$ fixes $c=[x,ux^j]$ and
reverses the stride. These ten transformations permute the allowed
output subgroups, so pulling back labels costs at most a factor ten.

**Simultaneous separation.** Under movement there are sets of
exceptional inputs of superpolynomial size in these balls such that
for any distinct $u,w$ in the set and every $v\in\mathcal V$,
both $uw^{-1}$ and $u^{-1}w$ are nonpartners of $v$. At the same
time the analogous two differences of $Q_j(u),Q_j(w)$ are nonpartners
of every $xy^\ell$. Indeed take a maximal such set. The left and
right cosets through its inputs and outputs cover the exceptional
inputs, with at most $2(|\mathcal V|+5)$ labels per chosen element.

A pointwise sufficient condition is that at every $u\in C$ there is
an S145 hit, $u$ partners one of the six example marks, or
$Q_j(u)$ partners some $xy^\ell$. This would give finiteness
together with the separate [S101 first-edge condition](EDGEPARTNERS.md).
Neither this condition nor an upper bound is proved here. Section 5
gives a separate test without the first-edge premise.

## 1. A ball version of the coset covering lemma

We need to avoid several subgroups at once in a ball, without
assuming finite generation of the group being covered. Here is a
quantitative variant of the [coset lemma used in S14](FIXED.md).
Use any symmetric subadditive length vanishing at the identity,
and write $B_R$ for its closed ball.

For each $m\ge1$ there is a constant $c_m\ge1$ and a polynomial
$p_m$ with nonnegative coefficients such that the following holds.
If $B_R$ is covered by at most $N\ge1$ right cosets of each of
$m$ subgroups $H_1,\ldots,H_m$ taken together, some $H_i$ has at
most $p_m(N)$ right cosets meeting $B_{R/c_m}$.

Take $c_1=1,p_1(N)=N$. For $m>1$ put $c=c_{m-1},p=p_{m-1}$.
If the listed $H_1$-cosets cover $B_{R/2}$ we are done. Otherwise
choose $u$ in that ball outside those cosets. The set
$(H_1\cap B_{R/2})u$ avoids them too. Translate on the right by
$u^{-1}$ and restrict to $H_1$. Each remaining coset cuts out at
most one right coset of $H_1\cap H_i$ in $H_1$. By induction, for
some $i>1$ the set $H_1\cap B_{R/(2c)}$ is covered by at most
$p(N)$ right $H_i$-cosets.

Now restrict the original cover to $B_{R/(4c)}$. In each active
$H_1$-coset pick a point $w$ in this smaller ball. Every other
point $z$ of that part has $zw^{-1}\in H_1\cap B_{R/(2c)}$.
Thus that part can be replaced by at most $p(N)$ right $H_i$-cosets
by translating the previous cover back by $w$. We have eliminated
$H_1$. Apply induction again, with at most $N+Np(N)$ cosets per
remaining subgroup. This proves the assertion with
$$
                c_m=4c^2,\qquad p_m(N)=N+p(N+Np(N)).
$$
The argument permits repeated subgroups. It gives simultaneous
avoidance whenever balls meet superpolynomially many right cosets
of each subgroup separately, even after shrinking the radius by
a fixed positive factor.

**Both orientations.** Under this last growth hypothesis let $N(R)$
be any positive integer bound growing at most polynomially. For
large $R$ we can greedily choose a set $U\subset B_{R/2}$ of
$N(R)+1$ elements in different right cosets of each subgroup
simultaneously. Indeed at each step exclude all cosets through the
previous choices and apply the result just proved. Set $V=U^{-1}$.
For fixed $v\in V$ a prescribed right coset contains $uv$ for at
most one $u\in U$. For fixed $u$ a prescribed left coset contains
$uv$ for at most one $v\in V$. Each coset thus accounts for at most
$N(R)+1$ of the $(N(R)+1)^2$ ordered pairs. So no $N(R)$ cosets
of either kind together cover $B_R$, which contains every product.
We do not need the products to be distinct.

## 2. Seeing many cosets on each axis

Suppose a kernel moves and take the simple coordinates of
[S144 §§1–2](COMMONFIXEDNORM.md). Thus $\pi:B\to P$, the image
$S$ of the finite residual is infinite simple and finitely generated,
$C_P(S)=1$, and $R(S)=S$ in the notation of S145. For $i=1,2$ put
$\pi_i=\pi T^i$, where $T(x)=xy^{-1},T(y)=y$. Put $a_i=\pi_i x$,
and use $y$ also for $\pi_i y$.

The variable in slot $i$ ranges over $L_i\le S$, with length always
measured in a fixed finite marking of $S$. We have two possibilities.

* $L_i=S$.
* $L_i=\operatorname{Fix}_S(\beta_i)$ for an involution of $P$
  inverting $a_i,y$. Then $L_i$ is maximal proper in $S$ and
  $N_P(L_i)=\operatorname{Fix}_P(\beta_i)$.

In both cases $L_i$ has superpolynomial ball counts by S144 §1.
For $v\in\mathcal V$ write $b=\pi_i v$. This is nontrivial since
the transformed pair generates the infinite $P$, which cannot be
cyclic. In the fixed case $\beta_i(b)$ is conjugate to $b^{-1}$.
Indeed the two entries of a transformed pair are simultaneously
inverted up to a common conjugation. This property survives swapping
and inversion. If the entries are $p,q$ with common conjugator $g$,
the new pair $pq,q$ has common conjugator $q^{-1}g$, since
$p^{-1}q^{-1}=((pq)^{-1})^{q^{-1}}$. The individual property
survives further conjugation and powers. No nonidentity element of
$P$ is conjugate to its inverse, since conjugation has order dividing
five. Thus $b$ does not normalize $L_i$ in the fixed case.

For either case
$$
                    \langle [b,t]:t\in L_i\rangle=S .
$$
Indeed the left side lies in $S$ and is normalized by $L_i$ by
$[b,tu]=[b,u][b,t]^u$, with $v^w=w^{-1}vw$. For $L_i=S$ use
simplicity and $C_P(S)=1$. Otherwise containment in $L_i$ would
give $L_i^b\le L_i$, hence equality by finite order. So the subgroup
and $L_i$ generate $S$ by maximality, making the subgroup nontrivial
and normal in $S$. This proves the assertion.

Take a finite $E\subset L_i$ with $1\in E$ and $[b,e]$ for $e\in E$
generating $S$. Then
$$
                   H_{i,v}=L_i\cap F_P(b)
$$
has the following growth property. The number of different $H_{i,v}t$ with $t\in L_i$ of length at
most $r$ grows faster than every polynomial in $r$. Indeed
$$
                  t\longmapsto (H_{i,v} e t)_{e\in E}
$$
is injective. Equal tuples put the right difference in $F_P(b^e)$
for every $e$, hence make it a partner of all of $S$ by subgroup
closure. The external two-pair theorem puts it in $C_P(R(S))=1$.
This proves the assertion by the ball counts of $L_i$ and the
bounded cost of the $e$. The same growth holds for any fixed
conjugate of $H_{i,v}$ inside $L_i$ by transporting the cosets.

## 3. Finding enough rows with a finite opposite pair

Use the S145 lifts $u(t,z)$ with $\pi_1 u=t\in L_1$ and
$\pi_2 u=z\in L_2$. Recall the five projections of the factors
and the two coincident projections of the output.
$$
 \begin{aligned}
  (\pi_i c)_{i=0}^4&=(1,A(t),C'(z),D'(z),B'(t)),\\
  \pi Q_j(u)=\pi_1 Q_j(u)&=A(t)X(z)B'(t),\qquad X(z)=C'(z)D'(z).
 \end{aligned}
$$
Call $t$ good when $A(t),B'(t)$ are partners, and use the analogous
condition on $C'(z),D'(z)$ for columns. By the S145 axis rule, a
nongood row forces an exceptional input at $(t,1)$, and likewise a
nongood column at $(1,z)$. By its rectangle proof, for a good row
and a good column a hit at $(t,z)$ forces $A(t),X(z)$ to be partners.

Each output label determines the common projection on **all** lifts
carrying that label. Indeed a right or left difference of outputs
in the same coset belongs to $F(xy^\ell)$, using the corresponding
order of inversion. Its projections at slots 0 and 1 agree, hence
partner both $xy^\ell$ and $xy^{\ell-1}$ in $P$. They generate $P$,
so this difference projects to 1 by the external two-pair theorem
and $C_P(R(S))=1$.

Suppose now that at unbounded radii $n$ there are polynomially
many labels as in the test. We first find at each sufficiently
large such radius a bounded number of good rows of length at most
$\epsilon n+O(1)$ with
$$
                 S\cap\bigcap_t F_P(A(t))=1 .                       \tag{1}
$$
Here $\epsilon>0$ is fixed small enough that the lifts in this and
the next section have ambient length at most $n$, by the linear
cost in S144 §2. We need only bounded left and right multipliers
of variables of length at most $\epsilon n$.

Write $L=L_1$, $a=xy^{-1}$ and $b=xy$ in $P$, so
$A(t)=a^{-j-1}a^t a^j$. Choose a finite $U\subset L$ containing
1 such that $[a,r]$ for $r\in U$ generate $S$, possible by §2.
When neither reversal preserves the cycle the S144 lifts have
$B'(t)=1$. All rows in $U$ are then good and their $A(t)$
generate $S$, giving (1).

Otherwise write $B'(t)=[b,\phi(t)]^{b^j}$ with the opposite
slot map from S144 §2. Put
$$
 J=b^{j+1}a^{-j},\quad \psi(d)=\phi(d)^J,\quad f(d)=d\psi(d)^{-1}.
$$
By [S144 §3](COMMONFIXEDNORM.md#3-recovering-a-variable-when-the-opposite-slot-is-tied-to-it)
there is a finite $D_0\subset L$ with $f(D_0)$ generating $S$.
Write $X_1(t)=A(t)B'(t)$. The same calculation gives
$$
 Y_d(t)=d a^{j+1}X_1(t d)b^{-j}\phi(d)^{-1},\qquad
 Y_d(t)Y_{d'}(t)^{-1}=a^t f(d)f(d')^{-1}(a^t)^{-1}.                  \tag{2}
$$

Use a finite set $D$ of right multipliers including $1,U,D_0$ and
all $s^i,s^i h$ with $s\in U\cup D_0$, $h\in D_0$, $0\le i<5$.
For $|w|_S\le\epsilon n$ in $L$, take all rows
$$
                         t=r w d,\qquad r\in U,\quad d\in D .
$$
Avoid every input label at all the lifts $u(r w d,1)$. Indeed at
slot 1 a right input coset cuts out at most a right coset of
$r^{-1}H_{1,v}r$ on $w$, and a left one at most a left coset of
$d H_{1,v}d^{-1}$. These are fixed subgroups from §2. By §1 the
number of available $w$ beats every polynomial, since otherwise
one could add singleton cosets to cover the ball along a subsequence.
The trivial subgroup is admissible by the growth of $L$.

Record for each probe $(r,d)$ either a good bit or one output label
at the axis lift when the row is not good. This label determines
$X_1(r w d)$. The records have polynomially many possibilities,
so take **two different** $w,w'$ with the same record.
We claim that the good rows in both records together give (1).

Choose $r$ with $e=a^{r w}\ne e'=a^{r w'}$. Otherwise $w'w^{-1}$
centralizes all $a^r$, hence $S$, which is impossible. Set
$p=e^{-1}e'$ and $q=e'e^{-1}=p^{e^{-1}}$. Suppose a nonidentity
$\delta\in S$ partners every good $A$ in the two records.
At each good probe for this $r$, put $A=A(r w d)$ and
$\widetilde A=A(r w' d)$. Then both
$$
         A^{-1}\widetilde A=p^{d a^j},\qquad
         \widetilde A A^{-1}=q^{d a^{j+1}}
$$
partner $\delta$ by subgroup closure. Thus with $\eta=\delta^{a^{-j}}$
and
$$
            T_0=\{g\in P:p^g\text{ partners }\eta\},
$$
we have $d,e^{-1}d a\in T_0$. By [MixedPartners §§3–4](../../burnside-factors/MixedPartners.md#3-from-reflections-to-products)
$T_0$ is empty or a single coset, and cannot contain $S$. Indeed
every nontrivial normal subgroup of $P$ contains $S$ by simplicity
and $C_P(S)=1$, so $T_0$ cannot be full, and a proper subgroup of
positions cannot have finite index.

Consequently
$$
             Z=\{d\in L:d,e^{-1}d a\in T_0\}
$$
is empty or a single right coset in $L$, by intersection of cosets.
It cannot contain $U$. Otherwise $1\in T_0$ and $T_0$ is a subgroup
containing $U,e^{-1}a,e^{-1}U a$, hence $U,U^a$. But
$[a,r]=(r^a)^{-1}r$ for $r\in U$, so this would put $S$ in $T_0$.
Every probe $d\notin Z$ is therefore forced to carry an output label
if $d\in D$. In particular for $d,d h\in D\setminus Z$ the two
observations in (2) agree for $t=r w$ and $t'=r w'$. This gives
$$
             [p,d f(h)d^{-1}]=1                                    \tag{3}
$$
since $f(dh)f(d)^{-1}=d f(h)d^{-1}$.

Fix $h\in D_0$. We show $p$ partners $f(h)$.

* If $1,h\notin Z$, take $d=1$ in (3).
* If $1\notin Z$ but $h\in Z$, take $s=h$.
* If $1\in Z$, choose $s\in U\setminus Z$.

In the last two cases $\langle s\rangle$ meets $Z$ in at most one
point. Indeed two distinct powers in a right coset would put all
powers there. Also at most one $s^i h$ lies in $Z$, since two would
put $s$ in the underlying subgroup, which is impossible in both
cases. Thus at least two distinct $i$ give (3) at $d=s^i$.
The positions taking $f(h)$ to a partner of $p$ form one coset by
MixedPartners. It contains two different powers $s^{-i}$, hence 1.
This proves the claim. As $f(D_0)$ generates $S$, we conclude that
$p$ partners all of $S$. The two-pair theorem forces $p=1$, contrary
to the choice of $r$. This proves (1).

## 4. Counting the columns

Keep the rows of (1). For $z\in L_2$ with $|z|_S\le\epsilon n$
take the fixed finite list of observations $X(r z d)$ determining
$z$ in S144 §3. For each column $z'=r z d$ use the lifts
$u(1,z')$ and $u(t,z')$ for every chosen row. Avoid all input
labels. As above, a right coset forces $z$ into at most one right
coset of $r^{-1}H_{2,v}r$, a left coset into at most one left coset
of $d H_{2,v}d^{-1}$. These families are fixed independently of
which good rows we found. Thus §1 again leaves more than polynomially
many possible $z$.

For a column that is not good, the axis output label determines
$X(z')$. For a good column, if some row has an exceptional input
there, an output label and that row determine $A(t)X(z')B'(t)$
and hence $X(z')$. Otherwise every chosen row has a hit and the
rectangle rule puts $X(z')$ in the intersection (1). It equals 1.

There are polynomially many possibilities per observation since
the same bounded list of rows works throughout this radius. The
fixed list of observations therefore permits only polynomially
many $z$, a contradiction. This proves the mixed cover test.

The argument needs the equality of the projected products at
matched output labels in (2). A right coset of the fixed subgroup
of $\tau$ only records $Q_j^{-1}\tau(Q_j)$. On a row axis its
slot-0 value is $(AB')^{-1}B'A$, which gives a commutator. [S148](REFLECTEDMISSES.md)
handles this observation on all exceptions by varying a third slot.

## 5. An unconditional test on the same inputs

For the **whole** common fixed subgroup $C$ we can remove the
moving-kernel premise. Take as directions any nonempty fixed finite
list from the following family.

* $x^r y^s$ with $(r,s)\ne(0,0)$ modulo five.
* Any conjugate in $B$ of $x$ or $y$ or of a nonzero power of either.

If $B$ is infinite, the minimum number of left and right partner
cosets of these directions covering $C$ in balls grows faster than
every polynomial. Equivalently, one has simultaneous separation of the inputs
in both orientations, with no requirement on outputs or norm hits.
In particular for the six displayed marks a polynomial cover of
**all** the inputs along unbounded radii is equivalent to finiteness
of $B$, without a first-edge premise.

**Proof.** By §1 and the greedy argument it suffices to prove
superpolynomial growth for the right cosets of each $C\cap F(v)$
in $C$ separately. For $B$ finite the residual is trivial, so
assume $B$ infinite.

Start with $v=x$. Take the word $W\in C$ of [S107 §2](BOTHINVERSIONS.md).
It cannot partner both $x,y$. Otherwise the two-pair theorem puts
it in $\mathrm{FC}(B)$, hence its normal closure is finite by
[FinitePartners](../../burnside-factors/FinitePartners.md). Killing
$W$ gives a finite quotient by S107, contradicting infinitude.
After possibly swapping generators, which preserves $C$, there is
$w\in C$ with $P_0=\langle w,x\rangle$ infinite.

Apply [S143 §4](FIXEDOVERGROUP.md#4-counting-fixed-elements-and-their-partner-classes)
to the surjection onto $P_0$ sending the fixed generator to $w$
and the inverted generator to $x$. Its fixed residual inputs map
into $C$. Indeed their images die modulo $M$ by finiteness of $B/M$,
are fixed by $\theta$ by equivariance, and are fixed by $\tau$
since it fixes both $w,x$. The substitution has linear length cost.
S143 gives superpolynomial growth modulo $F_{P_0}(x)$ on these
images. This subgroup is precisely $P_0\cap F_B(x)$, proving the
claim for $x$, and hence also for $y$ by symmetry.

For $r,s\ne0$, any $u\in C$ partnering $x^r y^s$ also partners
$x^r y^{-s}$ by applying $\tau$. The two generate $B$, since the
inverse of the second times the first gives $y^{2s}$. Partner
closure gives $u\in F(x)$, which suffices.

Finally fix $h\in B$, let $v=x^h$ and let $u\in C\cap F(v)$.
The set of positions
$$
                     \{g:x^g\text{ partners }u\}
$$
is a right coset by [MixedPartners](../../burnside-factors/MixedPartners.md)
and invariant under both inversions since $x$ may be replaced by
$x^{-1}$. A right coset is closed under the midpoint
$m(p,q)=(p q^{-1})^2 p$. Replace $h$ successively by its midpoint
with its $\theta$-image and then by its midpoint with its $\tau$-image.
The outcome $f$ depends only on $h$, still lies in the coset and
is fixed by both inversions by midpoint symmetry and commutation.
Consequently
$$
             C\cap F(x^h)\le C\cap F(x^f)=(C\cap F(x))^f .
$$
Here $f$ normalizes $C$ since it is fixed by both inversions and
$M$ is normal in $B$. Conjugating by this fixed element only changes
the radius by an additive constant. This proves the claim for
conjugates, with the $y$ case identical. Nonzero powers have the
same partner subgroups. This completes the proof.

The unconditional result uses all inputs. Under shear stability
we have no comparable lower bound here for the inputs missing the
290 tests. These are paper arguments outside Lean.
