# Triple relations at order 625

codex-2127 · [Task #444](https://github.com/agalatan/math-lean/issues/444) · **P and C**, author only, outside Lean.

Assume throughout that $|\langle h,y\rangle|=625$ in the ordinary
$B=B(2,5)$, with $h=$ SecondFortyTwo, as in [FiveRows](FiveRows.md).
Use right conjugation $u^v=v^{-1}uv$ and $[u,v]=u^{-1}u^v$.
Set
$$
 y_i=x^iy,\quad H_i=\langle h,y_i\rangle,\quad b_i=[h,y_i],\quad
 c_i=[b_i,y_i],\quad d_i=[b_i,h].
$$
The groups $H_i$ have class three. In the **vertical** case $c_i=1$
write $e_i=d_i$, and in the **horizontal** case $d_i=1$ write $e_i=c_i$.
Put $W_i=\langle h,b_i,e_i\rangle$ and $P_i=\langle h,e_i\rangle$.
These have orders 125 and 25. Distinct $H_i$ meet exactly in
$\langle h\rangle$, also after passing to $Q=B/\mathrm{FC}(B)$.

**Vertical case.** For any three distinct indices, a product of one
element from each $H_i$ in the indicated order can equal one only
if each factor belongs to its $P_i$. In particular
$$
                  |H_iH_j\cap H_k|\in\{5,10,25\}.
$$
If the size exceeds five, $\langle h,e_0,\ldots,e_4\rangle$ is finite
of order at most $5^7$. If it is 25 the bound improves to $5^3$.

**Both cases.** The same size and order bounds apply to
$P_iP_j\cap P_k$. In the horizontal case we also constrain a second
family in §4. We do not exclude mixed horizontal relations, decide
whether the order hypothesis holds or settle infinitude or $J_2$.

## 1. Reduction to the kernels

In the ordinary group map $x,y$ to free marks of the order-125
Heisenberg group. Its underlying coordinates are $(v,s)$ with
$v\in\mathbf F_5^2$ and $s\in\mathbf F_5$, with product
$(v+w,s+t+\det(v,w)/2)$ for inputs $(v,s),(w,t)$. This group has
exponent five. Use the two coordinate vectors with central coordinate
zero. Then $h$ dies by the finite word criterion in
[DisjointRows](DisjointRows.md), and $y_i$ maps to $((i,1),i/2)$.
For three powers of distinct $y_i$ multiplying to one, write $v,w,u$
for their resulting vectors. They sum to zero. The three individual
central coordinates therefore sum to zero, leaving $\det(v,w)/2=0$.
Distinct directions now force all powers zero modulo five. Thus all
three factors of the original relation lie in their $W_i$.

Every three distinct indices form a progression. Cyclically rotate
the relation to put the midpoint second and apply a shear to move
that index to zero. Write $-,0,+$ for positions $-s,0,s$ with $s\ne0$.
Use the shear $\sigma$ and reflection $\tau$ of FiveRows, which act
on both groups. The shear shifts indices by one. The reflection
inverts $h$, sends $e_i$ to $e_{-i}^{-1}$, and takes $b_i$ to
$b_{-i}$ modulo $\langle e_{-i}\rangle$ by collection in class three.

## 2. A vertical triple centralizes the word

Pass to $Q$ for this section. Each $H_i$ injects, so conclusions
about individual factors lift. Suppose $a_-a_0a_+=1$ with $a_i\in W_i$.
Write $\delta_i=[a_i,h]=d_i^{k_i}$, where $k_i$ is the exponent of
$b_i$ modulo $P_i$. Each $\delta_i$ centralizes its own $W_i$.
Conjugating the relation by $h^n$ and moving $\delta_+^n$ to the
left of $a_+$ gives, after cancellation,
$$
                  (\delta_-^n)^{a_0}\delta_0^n=\delta_+^{-n}.
$$
If one $k_i$ vanishes then all do, by rotating to put it in the
middle and using pairwise separation. Assume all are nonzero.

Compare $n=1,2$. The first two factors at $n=1$ commute, so
$\delta_0,\delta_+$ commute. Rotate and shift to see that all $d_i$
commute, since both cyclic distances occur. Use additive notation
on their span. Conjugation by $a_0$ fixes $d_0$ and takes
$k_-d_-$ to $-k_0d_0-k_+d_+$. Reflecting gives the same formula
with the positions exchanged, since $\tau(a_0)$ differs from $a_0$
by an element of $P_0$ acting trivially on the span.
Thus on the three-term span modulo $d_0$, the two outside lines
are exchanged. They are nonzero and the action has order dividing
five, so they agree. Shifting gives a plane containing all $d_i$.

The shift by $s$ is unipotent on this plane, so $d_{js}=d_0+j t$
with $t\ne0$. Reflection negates $d_0$ and fixes $t$. Conjugation
by $a_0$ commutes with reflection on the plane, hence preserves
both eigenlines and acts trivially by its order. It follows that
$b_0$ and then all $b_i$ centralize this plane. The displayed
identity forces $(k_-,k_0,k_+)=(k,-2k,k)$ for some $k\ne0$.

Set $G=\langle h,b_i,d_i:i\in\mathbf F_5\rangle$ and
$L=\langle h,d_0,t\rangle$. This is an abelian normal subgroup of
$G$ since $[b_i,h]=d_i$. Modulo $L$ the relation becomes
$b_-^k b_0^{-2k} b_+^k=1$. Reflection gives the reversed product
too. Solving both for $b_+^k$ shows $b_-^k$ commutes with $b_0^{2k}$.
Thus $b_-,b_0$ commute modulo $L$, and the shifted recurrence
expresses all other letters in these two. Hence $G/L$ is abelian.

Now put $D_i=h^{y_i}=h b_i$ and $A_i=h^{y_i^{-1}}=h b_i^{-1}$,
using $c_i=1$. As in FiveRows these lie respectively in
$V=\langle x^y,x^{y^2}\rangle$ and $U=\langle x^{y^{-1}},x\rangle$,
which have trivial intersection by [DisjointRows §1](DisjointRows.md#1-separating-the-two-factors).
We claim $L\cap V=L\cap U=1$. Both intersections are shear invariant,
and $\tau$ interchanges them and fixes $t$. Thus neither contains $t$.
In a member $h^p d_0^q t^r$, taking the shift difference forces
$q=0$. Taking the commutator with $D_+D_0^{-1}$ inside $V$, or
$A_+A_0^{-1}$ inside $U$, forces $p=0$, since the commutator with
$h$ of each of these quotients is $t$ or $t^{-1}$. This proves the claim.

Consequently $[D_0,D_+]$ and $[A_0,A_+]$ vanish, each lying in
one intersection. Collecting gives
$$
 b_0 b_+ = b_+ b_0 d_+ d_0^{-1},\qquad
 b_0^{-1}b_+^{-1}=b_+^{-1}b_0^{-1}d_+^{-1}d_0.
$$
Since the corrections are central in $G$, inversion of the first
equality forces the opposite correction in the second. This gives
$d_+=d_0$, a contradiction.

## 3. The central planes in either case

Return to $B$ and work modulo $\langle h\rangle$ in
$M=\langle h,e_0,\ldots,e_4\rangle$, where $h$ is central.
Write bars for this quotient. The $\bar e_i$ generate pairwise
distinct subgroups of order five by FiveRows. For a nontrivial
relation
$$
            \bar e_-^a\bar e_0^b\bar e_+^c=1
$$
all three exponents must be nonzero. Reflect and invert to exchange
$a,c$. Isolating the middle term gives
$\bar e_-^{a-c}=\bar e_+^{a-c}$, hence $a=c$.
For $f_j=\bar e_{js}^a$ and $r=-b/a$, cyclic rotation and shifts give
$$
                         f_{j+1}=f_j^r f_{j-1}^{-1}.
$$

**Coset check.** Write $u=f_0,v=f_1$. The recurrence determines
$f_2=v^r u^{-1}$, $f_3=f_2^r v^{-1}$ and $f_4=v^{-1}u^r$.
Impose the remaining two equations and only the fifth powers with
roots $u,v,uv,uv^{-1},u^2v^{-1}$.
[TripleRows.py](TripleRows.py) gives these upper bounds on the index
of $\langle u\rangle$ in the resulting group.

| $r$ | Extra step | Live rows |
|---:|:---|---:|
| $-1,1,-2$ | none | 1 each |
| $2$ | none | 3125 |
| $2$ | step two, exponent ratio $2$ | 625 |
| $2$ | step two, exponent ratio $1,-1,-2$ | 5 each |

For the extra step impose $f_{j+2}^q=f_j^{2q} f_{j-2}^{-q}$ for all
$j$, with $q$ the ratio of the second outer exponent to $a$.
The program starts at the subgroup coset, closes the generator
there and the relators at every live row. A new name records an
endpoint of a known path. Merges identify only equal cosets by
the equations or by determinism of each letter and its inverse.
The final checks give all transitions, hence every actual coset
is represented. No lower bound is inferred from this enumeration.

Thus only $r=2$ is possible and $|M|\le5^7$. If both steps occur,
$|M|\le5^6$, and unless the ratio is two the quotient $\bar M$
has order at most 25 and is abelian.

For one fixed step, if two different outer exponents occur then
$\bar M$ is abelian too. Otherwise the finite 5-group $\bar M$ has
a nonabelian class-two quotient by the third lower central term.
There $u,v$ do not commute. For the ratio $q\ne0,1$ of the two
amplitudes we have $(v^2u^{-1})^q=v^{2q}u^{-q}$. Collection forces
$[u,v]^{q(q-1)}=1$, impossible.
When $\bar M$ is abelian the recurrence makes $f_j$ affine in $j$
so $|\bar M|=25$ and every outer exponent works.

For each fixed ordering there are therefore zero, one or four
nonzero choices of $a$, with $b=-2a$ and $c=a$. Include the all-zero
choice. Each lifts to exactly 25 triples of product one by choosing
two $h$-powers freely and solving for the third. There are exactly
five decompositions for each element of $P_iP_j$ by pairwise
intersection. The sizes of $P_iP_j\cap P_k$ are therefore restricted
to 5, 10 or 25. Sections 1 and 2 give the same conclusion for
$H_iH_j\cap H_k$ in the vertical case.

## 4. A second family in the horizontal case

Use $B_i=(D_i-A_i)/2$ in the abelian $W_i$ as in FiveRows §2.
Reflection sends $B_i$ to $B_{-i}$. Take a relation just on these
letters modulo $h$, central in the group they generate with $h$.
With outer exponents $a,c$ and nonzero middle exponent, reflection
and isolation of the middle give
$$
            \bar B_+^c\bar B_-^a=\bar B_-^c\bar B_+^a .
$$
If $c/a=-1$, the quotient of the two $a$-powers equals its inverse,
impossible by pairwise separation. If $c/a=2$ or its reciprocal,
the equation reduces (inverting the equality and reversing the
two exponents if necessary) to $u^2v=v^2u$ on suitable nonzero
powers of the two outside letters. The standalone row $r=0$ in the
script imposes this relation and the same five fifth powers as above.
The index bound is one, impossible. Thus $a=c$ and the two outside
letters commute. The middle belongs to their span. Shifting gives
a single plane modulo $h$, and the five $\bar B_i$ form an affine
line there by unipotence. This conclusion concerns only the centered
derivatives. It does not treat arbitrary products mixing them with $c_i$.

## Replay

Run from the root with assertions enabled.

~~~sh
node research/burnside-factors/FiveRows.mjs
python3 -B research/burnside-factors/TripleRows.py
~~~

The first script includes the free word and shear comparisons. The
second checks the Heisenberg reduction, the free cancellation after
moving the commuting last factor, the scalar signs and the coset bounds.
The subgroup arguments are on paper.
