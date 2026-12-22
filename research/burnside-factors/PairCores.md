# The two-letter cores at the first coincidence

codex-2127 · [Task 426](https://github.com/agalatan/math-lean/issues/426) · **P and C**, author only, outside Lean.

Use the [F and J pairs](Triangle.md#2-two-markings-and-a-replay-with-small-coordinates)
and [simultaneous markings](Surface.md) in $D=C_5*C_5$.
Let $Q_n=\langle v^5:\ell(v)\le n\rangle$ in reduced syllable
length, and $M=\ker(D\to R(2,5))$. We use the HWW input for $p=q$
in $R$ as in Triangle. A coincidence means $Q_np^j=Q_nq^j$ for all
five indices. A separation means at least one inequality.

**Transition bound.** Take $n'<\infty$ with $n'>n$, separation at
$n$ and coincidence at $n'$. This includes the step $n'=n+1$.
The kernel of the map on abelianizations from $Q_n$ to $Q_{n'}$
has at least the following ranks.

| Row | From radius $n$ | Integral rank | From radius $n$ | Dimension modulo five |
|---|---:|---:|---:|---:|
| F | 237 | 640 | 365 | 672 |
| J | 335 | 640 | 563 | 672 |

At the later threshold there is a dichotomy for the source. Either
the orbit has 25 points with one of 156 explicit actions, or the integral lower bound rises to **800**.
There is also a bound increasing with the size of that orbit in §4.
The two rows contribute independently if both change in the interval.
The counts include the 32 classes per row from Surface, without adding
those again.

**Single path.** If the single word $pq^{-1}$ first enters $Q_{n+1}$,
the bounds apply from $Q_n$ to $Q_{n+1+4\ell(p)}$. Indeed separation
holds at $n$, while all five conjugates of $qp^{-1}$ by $p^i$ for
$-2\le i\le2$ belong at the last radius, giving coincidence by §1.
Thus for F it suffices to control losses over **37 steps**, without
assuming simultaneous closure in the very first step.

For F, §6 shows that even commutation in the ordinary group forces
finiteness. In particular an orbit with fewer than 125 points at
any stage suffices for finiteness. We have no upper bound precluding
the losses above. In particular these
results do not prove existence of a single open F path at these radii,
infinitude of $B(2,5)$ or survival of $J_2$.

## 1. Free factors in the source and target

For one marking put
$$
 H=\langle p,q\rangle\le D,\qquad E=H\cap M,\qquad V=H\cap Q_n,
 \qquad u=qp^{-1}.
$$
The pair has common nonzero image of order five in $R$. In abstract
free letters $p,q$, the kernel of sending both to one modulo five
has Schreier basis
$$
           p^5,\quad c_i=p^i u p^{-i}\quad (0\le i<5),
$$
using a basis change by $p^5$ at the wrap. Their images freely
generate $E$, simultaneously over both rows and all 32 changes of
marks, as free factors of $M$. Indeed apply the coincident deletion
argument of [Surface §2](Surface.md#2-reading-a-coincidence-on-the-pointed-action)
over the graph of $R$. Although that note states its result for
subgroups of $D^5$, the edge argument here applies directly. The
cyclic factors inject into $R$, the truncated unit group there
is a finite group of exponent dividing five so the edge coordinates
factor through $R$, and both pairs coincide there. Thus the same
detours and basis changes apply. This also proves $H$ is free on
$p,q$, since any relation already lies in the abstract index-five
kernel. Replacing indices by centered residues just conjugates some
generators by powers of $p^5$.

For any $Q_j$ the intersections $H\cap Q_j=E\cap Q_j$ are
simultaneous free factors of $Q_j$ by the subgroup theorem for
free products. Choose the identity
representative for the base double coset of each factor in the
Kurosh subgroup theorem.

The orbit of the base under $H$ is $V\backslash H$. It has five
fibers labeled by the exponent sum in the pair modulo five. Since
$p^5,q^5\in V$ at the radii used here, coincidence holds exactly when
$q$ acts like $p$ on the five points $Vp^i$, i.e. when $u$ fixes
them all. Equivalently $V=E$ by the displayed basis. Thus after
coincidence the map on each source factor lands in the rank-six
factor $E$ in the target. Each unit of rank of $V$ above six gives
at least one independent integral kernel class. The same lower bound
holds over every field. The different markings are simultaneous by
the free product splitting and give equal counts within a row by
the automorphisms preserving $Q_j$.

## 2. Twenty-five vertices of valence four

Use the usual directed Schreier graph on $V\backslash H$ for the
two free letters $p,q$, counting a loop twice in undirected valence.
In its based core, $k$ distinct vertices of valence four imply
$\operatorname{rank} V\ge k+1$. Indeed the core is finite by
finite generation of $Q_n$ and the free factor assertion. Every
vertex has valence at least two, including the base by $p^5$.
Now use Euler characteristic. A vertex at which $p^5$ closes lies on
a cycle of $p$-edges in the core, even if a stem is needed to reach it.
The same applies to $q$. Thus closure of both suffices for valence four.

Take $i$ with $Vp^i u\ne Vp^i$, using $-2\le i\le 2$. At the first
threshold in the table the following tests all hold, with $t,j$
also running from $-2$ to 2.

* At $Vp^i$, the fifth power of $u$ closes.
* At $Vp^iu^t$, the fifth power of $p$ closes.
* At $Vp^iu^tp^j$, both fifth powers of $p,q$ close.

Indeed at $Vg$ the test for $z$ follows from
$\ell(gzg^{-1})\le n$. Section 7 checks these lengths. The five
points after varying $t$ are distinct by primality and the initial
inequality. For each fixed $j$, right multiplication by $p^j$ is
injective, and different $j$ give different fibers. Thus there are
25 vertices of valence four. This gives $32(26-6)=640$.

## 3. The smallest orbit

In the zero fiber write $a_t=p^iu^tp^{-i}=c_i^t$. The five points
$Va_t$ are exactly the zero-fiber points found above. Put
$Z=\{p^5,c_{-2},\ldots,c_2\}$. At the second threshold we have
two more families of tests.

1. At $Va_t z p^j$ both fifth powers of $p,q$ close for all $z\in Z$.
2. At $Va_t$ the fifth power of $z c_i^j$ closes for all $z\in Z$.

If some $Va_t z$ is new in the zero fiber, the first tests give five
more vertices of valence four. They are distinct from the original
25 since those form whole $p$-cycles. This gives $32(31-6)=800$.

Otherwise each $z$ permutes the five points. They exhaust the zero
fiber since $Z$ generates $E$. The second tests imply that each
$z c_i^j$ has order dividing five there. Choose $j$ making it fix
$V$, possible since $c_i$ is a five-cycle. It must fix all five.
Thus the action of $E$ there is cyclic, with kernel $V$ of index five.

In this case $\operatorname{rank} V=26$ exactly by Schreier's formula.
The image of $V$ in $E_{\rm ab}$ has index five, so modulo five it
has dimension five. Thus the loss over $\mathbf F_5$ on this factor
is 21, giving $32\cdot21=672$ in total.

**The 156 actions.** Let $\chi:E\to\mathbf F_5$ have kernel $V$.
Then $\chi(p^5)=0$ and $f(j)=\chi(c_j)$ is periodic with period five.
Since $q^5=c_0c_1c_2c_3c_4p^5$ belongs to $V$, we have
$\sum_j f(j)=0$. Write points $Ve p^j$ as $(\chi(e),j)$. The right
actions of $p,q$ are exactly
$$
      (x,j)p=(x,j+1),\qquad (x,j)q=(x+f(j),j+1).
$$
Here $f$ is nonzero. Rescaling gives $(5^4-1)/4=156$ choices.
Distinct projective choices have different based stabilizers.
Every such model on the abstract pair is transitive, since $u$
translates at some level and $p$ cycles the levels. Every element
acts by a shift on levels and by a function of sum zero on the
first coordinate, so has fifth power one. These actions need not
be regular when $f$ varies. We do not know that they extend to the
ambient pointed action with the required powers.

## 4. A growing alternative to the 156 tests

Even without the smallest orbit assumption, test whether $V$ lies
in the kernel of **any** of the 156 characters above. This tests
whether the pair orbit maps as a based $H$-set onto one of the
25-point actions. It uses no invariance of $V$ under conjugation.
At every radius here $V$ contains $p^5,q^5$, so these are all
possible nonzero characters vanishing on $V$ up to scale.

Put $d=[E:V]$, possibly infinite, and let $L$ be 73 for F and 125
for J, bounding the syllable lengths in $Z$. If $d\ge k$ and
$$
            n\ge 2L(k-1)+4\ell(p)+\max(\ell(p),\ell(q)),
$$
take $k$ distinct zero-fiber points represented by words of length
at most $k-1$ on $Z^{\pm1}$ by connectivity. Each gives five
distinct points by appending $p^j$, $-2\le j\le2$. At all $5k$
points both fifth powers close by the displayed bound. The core
argument gives $\operatorname{rank} V\ge5k+1$, so at coincidence
the integral loss is at least $160(k-1)$ across the row.

Suppose all 156 tests fail and $V<E$. If $d$ is finite, then
$$
                         n<L(d^{10}-1).
$$
Indeed, in the permutation representation of $E$ on the $d$ points
the fifth powers of all words in $Z^{\pm1}$ through length
$\lfloor n/L\rfloor$ fix the base. Whether a fifth power fixes it
is given by a matrix entry of the fifth power being one. The entries
of fifth powers are linear functions of the entries of the fifth
tensor power, a representation of degree $d^5$. Its values through
length $d^{10}-1$ span all values, as in [LinearImages §1](LinearImages.md#1-a-span-identity).
The base entry can be compared linearly to a row sum of the fifth
power, always one. Hence if the inequality fails every fifth power
fixes the base. By conjugating, every fifth power then fixes every
point. This gives a finite transitive 5-group, so a maximal subgroup
containing the point stabilizer is normal of index five. Pullback
gives a forbidden character.

Consequently, in the absence of all 156 maps the integral loss at
a transition is $\Omega(n^{1/10})$, using the preceding bound with
$k=\lfloor(n/L)^{1/10}\rfloor$ for sufficiently large $n$. An
infinite zero fiber even gives a linear bound. These are necessary
conditions only. A map at one level need not persist to the next.

## 5. One additive test and a finite-orbit criterion

Write $V_j=H\cap Q_j$. The constant table $f=1$ gives the restriction
$\lambda$ of the exponent sum of $q$ modulo five on the free pair
$H$. In particular $\lambda(u)=1$. If **any** of the 156 characters
vanishes on $V_n$, then $\lambda$ vanishes on $V_{n-4\ell(p)}$,
assuming $n\ge4\ell(p)$.

Indeed for each centered $j$ the conjugate by $p^j$ of this earlier
subgroup lies in $V_n$, by the cost of conjugating each root.
Thus all five translates of $f$ kill it. The cyclic shift $T$ on
functions has $(T-1)^5=0$ in characteristic five. The last nonzero
successive difference of $f$ is therefore a nonzero constant.
This proves the claim without normality at a finite level.

**A sufficient test for the opposite decision.** Suppose for some
radii $j,k$ (possibly different) that
$
          \lambda(V_j)\ne0,\qquad [H:V_k]<\infty .
$
Then the pair coincides in $B$. For F this proves **finiteness** of
$B$, and for J it proves $J_2=1$.

To prove this, the image of $H$ in $B$ has finite order since its
kernel contains $V_k$. It is a finite 5-group. Its abelianization
is a quotient of the two-dimensional space on $p,q$. The relation
from $V_j$ has nonzero $q$ coordinate, so leaves rank at most one.
The common nonzero image in $R$ forces rank one. Thus the group
is cyclic by the basis theorem for finite $p$-groups, and maps
isomorphically to its image in $R$, forcing $p=q$. Conversely,
coincidence in $B$ implies both tests eventually, since $E$ has
a finite basis then contained in $\bigcup_j V_j$ and $\lambda(u)=1$.

For F this gives two possible routes to infinitude. Either
$\lambda(V_j)=0$ for all $j$, or $[H:V_k]$ is infinite for all $k$.
Each alone suffices, and at least one must hold under infinitude.
For the second, a finite image of $H$ in $B$ would give a finite-index,
hence finitely generated, kernel in $H$. Its generators all lie in
some common $V_k$. So the second route is exactly infinitude of the
pair subgroup. Equivalently, one can test that the based core never
becomes a full cover. These conditions concern the **intersection**
with the pair, not just powers with roots in the pair.

## 6. For F, even commutation suffices

For the specific F pair in the **ordinary** $B$ we have
$
          [p,q]=1 \quad\Longleftrightarrow\quad B\text{ is finite}.
$
The implication from finiteness follows from Triangle. For the other
one change free marks to $x=ab,y=b$, so $a=xy^{-1}$. Write
$z=y^{-1}xy$ and $w=$ [SecondFortyTwo.word](../burnside-5/Burnside5/Core/SecondFortyTwo.lean)
on $x,y$. Put $g=$ `aabABBAB` in the old letters. Free reduction gives
$
        gq^{-1}pg^{-1}=w,\qquad
        P=gpg^{-1}=xz x^{-1} y^{-1} x^{-1} z^{-1}.
$
Thus the assumed commutation says $P$ centralizes $w$.
Two automorphisms of the free marks supply the rest of the argument.
Put $t=zxz^{-1}$ and $t'=xzx^{-1}$.

* The shear $(x,y)\mapsto(x,xy)$ fixes $z,w$ and sends $P$ to
  $Pt^{-1}$. So $t$ centralizes $w$.
* The involution $(x,y)\mapsto(z,y^{-1})$ exchanges $x,z$ and
  sends $w$ to $w^{-1}$. Thus $t'$ also centralizes $w$.

These substitutions are applied to equations in the free Burnside
group. One must not assume an arbitrary quotient admits them.
Now $P=t'(zy)^{-1}t^{-1}$, so $zy$ centralizes $w$. Conjugating
$t,zy$ on the left by $z^{-1}$ yields $x,yz=xy$, respectively.
Hence $t,zy$ generate $B$ and $w$ is central. By
`SecondFortyTwo.pair_iff` the quotient by $\langle w\rangle$ is
finite. The central cyclic kernel has order at most five, as required.

**Consequences for the actual orbit.** If $[H:V_k]<125$ at any one
level for F, then $B$ is finite. The image of $H$ in $B$ has order
at most that index, hence at most 25 by exponent five, and is
therefore abelian. In particular every smallest orbit in §3 for F,
including the constant table, already proves finiteness. Conversely
finiteness gives index five eventually. Under infinitude one needs
at least 25 points in the zero fiber at **every** radius.

There is also a stronger version of §5 for F. Let $\eta$ map $H$ to
the group of upper unitriangular three by three matrices over
$\mathbf F_5$, sending $p,q$ respectively to $I+e_{12}, I+e_{23}$.
Then finiteness of $B$ is equivalent to the simultaneous occurrence,
possibly at different levels, of
$
       \eta(V_j)\ne1,\qquad [H:V_k]<\infty .
$
Indeed any nonabelian finite image of the pair inside $B$ is a
two-generator nilpotent group of exponent five. Its class-two
truncation is still nonabelian (otherwise the lower central series
stabilizes at the derived subgroup). It has order at most 125 by
collecting the two letters and their commutator, hence exactly 125.
The same collection shows it is the displayed unitriangular group
on those marks, so $\eta$ would kill every $V_j$. Conversely
coincidence in $B$ eventually puts $u$ in a $V_j$, and $\eta(u)\ne1$.

On $E$ the test $\eta(V_j)=1$ amounts to both tables $f(i)=1$ and
$f(i)=i$ vanishing on $V_j$. Indeed $\eta(p^5)=1$ and
$\eta(c_i)=\eta(u)[\eta(p),\eta(u)]^i$ with the commutator convention
$[a,b]=aba^{-1}b^{-1}$. The two factors are independent commuting
elements of order five. Thus the linear table alone at unbounded
radii suffices for both by taking one shift difference as in §5.

## 7. Checks and next step

Run from the root

~~~sh
node research/burnside-factors/Triangle.mjs
node research/burnside-factors/Surface.mjs
node research/burnside-factors/PairCores.mjs
~~~

The last script verifies the two changes of marking, shear, involution
and centralizer generators by free reduction. It also checks the lengths of the conjugated roots used
above for every possible $i$. Replacing letters by nonzero powers
and swapping the factors preserve syllable length. These are upper
bounds obtained with specified representatives. No claim of
optimality is needed.

The next test is to track the exponent sum of $q$ on the intersection
while adjoining the new roots. It suffices to find one loop with
nonzero sum to eliminate the additive route. Such a loop alone does
not settle the finite-orbit test.
