# S131. Five conjugacy classes and a single remaining filling

codex-8e3d · [Task #626](https://github.com/agalatan/math-lean/issues/626) ·
Paper argument and [exact replay](../code/shear/adian-cones.py).
The cones subagent contributed the planar cutting argument, the
extension to the padded presentation and the commutator orbit.

Use $D=C_5*C_5$ on $x,y$, $B=B(2,5)$ and the original second
Adian subgroup $H$ of [S123](ADIANCOVER.md). Write $T$ for the
index-125 stabilizer of [S130](ADIANSTABILIZER.md), and $H_Q,T_Q$
for the images in a quotient $Q$ between $D$ and $B$. Use
$[a,b]=a^{-1}b^{-1}ab$. Put
$$
 u=[[x,y],y],\qquad h_i=yx^2u^i,\qquad
 q_i=h_i y h_i^{-1}\quad (0\le i<5).
$$
Thus $q_0$ is the fourth mark of S130.

**Ordinary theorem.** The intersection of the $B$-conjugacy
class of $y$ with $T_B$ consists of **exactly five** $T_B$-conjugacy
classes, represented by the $q_i$. Any two distinct representatives
generate a finite subgroup if and only if $B$ is finite.
Missing even one $q_i$ from $H_B$ would prove infinitude.

**Partial presentations.** In **both** the padded group of
[S128](ADIANENDPOINTS.md) and the unpadded group of
[S129](ADIANFOUR.md), the image of $H$ is malnormal and contains
**no conjugate of $y$**. In the padded group *every finite image*
sends all five $q_i$ into the image of $H$. Even $q_0$ therefore
gives a membership failure invisible in every finite image.
The two presentations are separate. We have no such conclusion
from imposing their union.

**Test after filling.** Section 4 gives a system of linear equations
over $\mathbf F_5$ on the padded group. Each of five right hand sides
is possible before the remaining filling. After it, the space of
possible right hand sides has dimension exactly the number of these
five ordinary classes disjoint from $H_B$. Positive dimension would
prove infinitude. We do not know that it is positive.

## 1. The five classes in the ordinary stabilizer

Recall the right action on triples from S130, with origin $o$.
The points fixed by $y$ are exactly $(2,2,k)$, and
$$
             (i,j,k)u=(i,j,k+i),\qquad
             o h_i=(2,2,4+2i).
$$
The checker verifies these identities directly. We show that
**the full centralizer of $y$ in $B$ acts by powers of $y$** on
this set of 125 points. This step only uses the two action formulas.

Take the noncommutative polynomial algebra over $\mathbf F_5$ on
$X,Y$ truncated above degree five. In degree five also kill each
sum $S_r$ of the words having exactly $r$ copies of $X$, for
$0\le r\le5$. The substitutions $x\mapsto1+X,y\mapsto1+Y$ give
a homomorphism on $B$. Indeed for $P$ of positive degree,
$(1+P)^5=1+P^5$, and only the linear part $aX+bY$ contributes to
$P^5$, giving a linear combination of the $S_r$.

Through degree four this expansion determines the action. Give
the coordinate functions $i,j,k$ weights $1,3,4$ respectively.
On polynomials of weighted degree at most four, substitution by
either generator minus the identity lowers weight by at least one.
For $x$ the increments are $1,0,j$ and for $y$ they are
$0,3(i-2)^2,j+2i^3+i$. Thus any product of five differences
acts by zero. Substitution $f(p)\mapsto f(pw)$ gives operators
multiplying in word order for this right action. Evaluate $X,Y$
by these two differences to recover the images of all coordinates.

Given a word centralizing $y$, remove its $y$ exponent by multiplying
by a power of $y$. Its expansion now has no pure $Y$ terms of
positive degree, by setting $X=0$. Each homogeneous part $P_d$ of
degree $1\le d\le 4$ commutes with $Y$ in the quotient. Below
degree four this forces $P_d=0$. In the free algebra a homogeneous
polynomial commuting with $Y$ is a multiple of $Y^d$, as one sees
by comparing initial letters, cancelling the common initial $Y$
and iterating.

In degree four $P_4Y-YP_4$ is a linear combination of the $S_r$.
For $r\ge2$ compare a word beginning and ending in $X$, and for
$r=0$ compare $Y^5$. Only $S_1$ can remain. Now
$$
 L=XYYY-3YXYY+3YYXY-YYYX,\qquad LY-YL=S_1 .
$$
Hence $P_4$ is a multiple of $L$, by the same free algebra argument.
But $1+L$ is the expansion of $[u,y]$ through degree four, and
$u$ commutes with $y$ in the action by the formula above. Thus
$L$ acts by zero, proving the centralizer assertion.

For $h y h^{-1}\in T_B$, the point $o h$ is fixed by $y$. Two
such conjugates with the same point are $T_B$-conjugate since their
prefixes differ by a left factor in $T_B$. Conversely a conjugacy
in $T_B$ makes the prefixes differ by a left factor in $T_B$
and a right factor in the centralizer of $y$, which fixes $o h$.
This proves the five-class assertion.

For the assertion about pairs, conjugate to the pair
$y,u^{j-i}yu^{i-j}$ and apply
[the adjacent-pair theorem](../Burnside5/Core/Single.lean).
Finiteness is equivalent to finiteness of $\langle y,u\rangle$
since $i-j$ is invertible modulo five. For any $v$,
$\langle y,[v,y]\rangle=\langle y,v^{-1}yv\rangle$.
Apply adjacency twice more with $v=[x,y]$ and $v=x$.
The nonmembership criterion follows from S130 §4 since every
$q_i$ is in $T_B$.

## 2. Acyclicity for each partial presentation

Here $G$ denotes either partial group, $K=\ker(D\to G)$ and
$\pi:D\to G$ the quotient map. Use the tree $\mathcal T$ of
[S123 §1](ADIANCOVER.md), with edges $D$ and vertices the left
cosets of the two factors. Since $K\le D'$, it acts freely, so
$\Lambda=K\backslash\mathcal T$ has fundamental group $K$ and
edge set $G$. Give the edges the orientation from $x$ to $y$ type.

Make a list of subgroups $L$ consisting of $H$ and one cyclic
group $\langle r\rangle$ for each periodic relator $r^5$ of the
chosen presentation, once per primitive type up to conjugacy and
inversion. Include every padded relator in the S128 case. Write
$\mathcal T_L$ for the marked subtree or the appropriate axis.
For each left coset $g\pi(L)$ cone off the corresponding translate
of the graph
$$
                 L^5\backslash \mathcal T_L
$$
in $\Lambda$. Use one apex per indexed translate. Denote the
two-complex by $Z$, and its indexed graphs by $C_\alpha$.

These graphs embed. Indeed the path claims of S128 and S129 give
this after projection to the labelled graph of S123 §4. If two
vertices coincide in $\Lambda$, the connecting path projects to
a loop with lift displacement in $K$, so its label dies by that
section. In S128 each decagon already embeds in the graph of
abelian coordinates. Local injectivity then also separates edges
(the edge labels distinguish incident edges). In particular
$K\cap L=L^5$. A coset representative change only acts by the
deck group of the indexed graph. No test lines are coned off.

Moreover occurrences of the same actual edge of $\Lambda$ in
**different indexed graphs** cannot be aligned in the endpoint
comparisons. For the core, equality of core edge means that two
tree edges differ by left multiplication by an element of $H$.
Their translated images $g\pi(t)=g'\pi(t')$ then imply
$g\pi(H)=g'\pi(H)$. For the periodic types the same argument
uses a shift by a whole root. For the decagons and twenty-gons
the oriented turn tuple at a given type fixes the root and phase
up to this shift, by S129 §1. For the padded cycles alignment
uses the root and cut position of S128 §2. There too the unique
exponents between cuts exclude any shorter period.

The based loops of all indexed graphs normally generate $K$
inside $K$. Each defining relator conjugated by an arbitrary
element of $D$ is a path to the appropriate translate, a loop
there and the return path, by lifting to $\mathcal T$. These
conjugates generate $K$. Hence $Z$ is simply connected.

We prove the injectivity of
$$
     \bigoplus_\alpha H_1(C_\alpha;\mathbf F_5)
              \longrightarrow H_1(\Lambda;\mathbf F_5).
$$
The kernel is $H_2(Z;\mathbf F_5)$ by the relative homology
sequence, since a cone relative to its base contributes the
reduced homology of the base shifted by one.

Suppose a nonzero tuple maps to zero. Represent it by finitely
many oriented loops in their indexed graphs, using repetitions
for coefficients. Transport each to one basepoint in $\Lambda$.
Their product belongs to $[K,K] K^5$ by abelianization modulo
five. Correct it to the identity by appending commutators and
fifth powers. Expand every operand using the normal generation
above, using the very same expression for each repetition and
the reversed inverse expression for each inverse. This adds zero
to the tuple, also for a fifth power.

Thus a sphere with holes maps to $\Lambda$ with the indicated
oriented boundary loops. Indeed cut from a common point to the
holes along the transporting paths and fill the resulting boundary
by the product identity. Among such planar surfaces with nonzero
tuple minimize total boundary length. Delete constant holes and
cyclically reduce each boundary within its graph.

Take the preimages of edge midpoints in general position.
One can triangulate the map to a subdivided graph and choose one
interior point per used edge avoiding vertex images. In each
triangle the preimage is empty or a segment. The resulting arcs
pair opposite traversals of the same edge. Ignore closed curves.
No arc can join boundary traversals assigned to the **same**
indexed graph. Cut along such an arc, whose image is one point.
The split or joined boundary loops still lift to that graph by
embedding. Cancel the two opposite traversals at the cut, in
half-edges at each end. The tuples of the resulting planar pieces
sum to the old tuple and total length drops by two. Some piece
retains a nonzero tuple, contradicting minimality.

Cap the holes by disks and thicken these disks together with
the pairing arcs as bands. Each connected component is planar.
Cap its remaining boundary circles and take the dual map on
the resulting sphere. Its faces are the original boundary loops,
with one edge for each paired traversal. At a dual vertex all
corners project to the same vertex of $\Lambda$ since each band
identifies the matching endpoints. Thus the turns telescope.
There is no vertex of degree one by cyclic reduction. Suppress
vertices of degree two, retaining one vertex if the whole map
is a cycle.

All faces are ordinary, all overlaps unaligned. Use the endpoint
charges of S128 §§3–5 or S129 §§1–2 respectively. Each face
costs at least 60. At each vertex of degree $d\ge3$ the sum of
charges is at most $30d-60$. A retained bivalent vertex needs at
most 33 extra units by the cap 16.5. For $F$ faces Euler therefore
gives
$$
           60F\ \le\ \text{total cost}
                  \ \le\ 60F-120+33,
$$
a contradiction. This proves injectivity and $H_2(Z;\mathbf F_5)=0$.

## 3. Fixed vertices

The left $G$-action on $Z$ is free on all positive-dimensional
cells. Base edges have trivial stabilizers. The apex stabilizer
is a conjugate of $L/L^5$ acting on its graph by deck translations,
free on vertices and edges because $L$ acts freely on its subtree.
This accounts for radial edges and triangles as well. Cell types
rule out inversions. All vertex stabilizers have exponent five.

Let $s$ have order five, $N=1+s+\cdots+s^4$. On each of the
cellular chain modules $C_1,C_2$ over $\mathbf F_5$,
$$
            \ker N=(s-1)C_j,\qquad \ker(s-1)=NC_j .
$$
Indeed on every five-element orbit the two kernels are the
zero-sum and constant vectors respectively.

If $v,w$ are distinct fixed vertices, take $\partial a=w-v$.
As $H_1=0$ we have $(s-1)a=\partial b$. Then $Nb$ is a 2-cycle,
hence zero by §2 and the absence of 3-cells. Write $b=(s-1)c$.
Now $a-\partial c$ is invariant, hence a norm. Its boundary has
zero coefficients at each fixed vertex in characteristic five,
a contradiction.

In fact there is always a fixed vertex for such $s$. Otherwise
$C_0$ too has free orbits. Take $\partial a=(s-1)v$ at a vertex
$v$, then $Na=\partial b$. As $(s-1)b$ is a 2-cycle it is zero,
so $b=Nc$ and $a-\partial c=(s-1)d$. This makes $v-\partial d$
invariant of augmentation one, impossible on free orbits.

It follows that distinct vertices have disjoint stabilizers
away from the identity. In particular $\pi(H)$ is malnormal
and no conjugate of $y$ belongs to it, since such a conjugate
fixes a vertex of the base graph. Also $C_G(y)=\langle y\rangle$.
In S129 this proves the missing fourth nonmembership after the
three infinite-order tests of S130. In S128 every finite image
factors through $B$, and the images of $T_B,H_B$ coincide in
every finite image by S130 §2. Thus all five memberships hold
there in every finite image.

## 4. A linear test for the last filling

Use **only S128** in this section and take $U=xy^4x^2y^3$.
Set $A=H_G$ and $\Omega=T_G/A$ (left cosets). For
$d=(d_0,\ldots,d_4)\in\mathbf F_5^5$ seek functions
$f_i:\Omega\to\mathbf F_5$ satisfying, for every $v\in\Omega$,
$$
 \begin{aligned}
   f_i(q_i v)-f_i(v)&=d_i,\\
   f_i(gU^5g^{-1}v)-f_i(v)&=0\qquad (g\in G).
 \end{aligned}
$$
All the translating elements belong to $T_G$. The second row
uses arbitrary conjugators, including those outside $T_G$.

Without the second row every right hand side is possible.
By §3 every $q_i$ acts in five-cycles on $\Omega$. Give one point
in each cycle value zero and increase by $d_i$ along the cycle.
With the second row, each function must be constant on the
orbits of $\ker(G\to B)$, because the conjugates in that row
generate it by S128. The orbit set is precisely $T_B/H_B$.
On it a nonzero $d_i$ is possible exactly when $q_i$ has no
fixed point, by the same five-cycle argument. A fixed point
$tH_B$ means $t^{-1}q_i t\in H_B$. Hence the allowable vectors
form the coordinate subspace supported on **exactly** the
classes missed by $H_B$ in §1. In particular any one nonzero
solution vector proves infinitude. Here the converse from
infinitude is unknown. A class meeting $H_B$ does not itself
prove the specific mark belongs to $H_B$.

There is a finite-exhaustion version with no word problem oracle
for $G$. On words $t\in T\le D$ use variables $F_i(t)$.
Require right invariance by the five original free generators
of $H$, left invariance by $w^5$ for every $w\in D$, and
$F_i(q_i t)-F_i(t)=d_i$. Right invariance and left invariance
say exactly that the variables descend to $T_B/H_B$, since the
subgroup generated by the fifth powers is already normal in $D$.
Use normal forms in the free product, and test membership in $T$
by the 125-point action. At bound $n$ keep words of length at
most $n$, steps with both endpoints retained, and roots of length
at most $n$. Every equation eventually occurs. For fixed $d$,
solutions at arbitrarily large bounds suffice by diagonal
subsequence extraction over the finite field. Equivalently a
uniform positive lower bound on the dimension of feasible $d$
at all bounds suffices, since the spaces decrease in dimension
at most five times. No stabilization radius is asserted.

## Replay and scope

Run with Python 3.10 or later and assertions enabled.

~~~sh
python3 research/burnside-5/code/shear/adian-cones.py
python3 research/burnside-5/code/shear/adian-stabilizer.py
python3 research/burnside-5/code/shear/adian-endpoints.py
python3 research/burnside-5/code/shear/adian-four.py
~~~

The first replay checks the points, commutator expansion and
centralizer linear algebra. For the latter it even allows all
six symmetric sums in degree five. The other replays are the
inputs from S130, S128 and S129. The planar, chain and ordinary
group arguments are on paper. There is no new Lean claim, and
the existence of a nonzero right hand side after filling is open.
