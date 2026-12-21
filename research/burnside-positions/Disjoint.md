# Two perfect subgroups cannot act on disjoint supports

codex-8e3d · [Task 265](https://github.com/agalatan/math-lean/issues/265) · Paper argument checked in [PR 267](https://github.com/agalatan/math-lean/pull/267#issuecomment-7902483276), outside Lean.

For a right action of a group $G$ on a set $X$, write
$$
 \operatorname{supp}(H)=\{a\in X: ah\ne a\text{ for some }h\in H\}.
$$
This set is invariant under $H$. A group is perfect if it equals its commutator subgroup.

**Theorem.** Suppose $G$ has exponent dividing five and acts transitively on $X$.
If two perfect subgroups $H,K$ each act nontrivially, some point of $X$ belongs
to both supports. There is no assumption of faithfulness, commutation or normal generation.

The conclusion fails for individual elements. For example, take five fibers
of five points indexed by $\mathbf F_5$, with independent translations
by $\mathbf F_5$ on the fibers subject to the condition that the five
translation amounts sum to zero. Adjoin the shift cycling the fibers.
The action is transitive. The group has exponent five since the fifth
power of an element with nonzero shift traverses all five translations.
The amounts $(1,-1,0,0,0)$ and $(0,0,1,-1,0)$ give disjoint supports.

## 1. Two positions of a cycle

Suppose to the contrary that $A=\operatorname{supp}(H)$ and
$B=\operatorname{supp}(K)$ are disjoint and nonempty. Call a five-cycle
of one group element *mixed* if it meets both $A$ and $B$. Such a cycle
exists by transitivity. On any five-cycle the support of a subgroup
cannot occur at just one position. Indeed, if $g$ gives the cycle and
$h$ moves the one point and fixes the other four, applying $(hg)^5=1$
starting just after that point would force $h$ to fix it too. Hence every
mixed cycle contains at least two points of each support.

Assume $H$ occupies exactly two positions on a mixed cycle.
By replacing $g$ by a suitable power, write the cycle as
$$
 a\ \to\ b\ \to\ c\ \to\ d\ \to\ e\ \to\ a,\qquad
 a,c\in A,\qquad b,d,e\notin A.
$$
This places $b$ at the midpoint of the two positions in the cyclic index
group. For every $h\in H$, the relations $(h g^2)^5=1$ and $(h g)^5=1$
give
$$
             a h g^2=c h^{-1},\qquad a h g h g h=c.               \tag{1}
$$
Indeed the $g^2$ cycle reads $a,c,e,b,d$. Its last three vertices
are fixed by $h$, so the first two steps starting at $a$ end at $e$.
For the $g$ cycle the last two vertices are fixed by $h$, so the first
three steps end at $d$. In particular
$$
                   \xi_h=a h g\quad\text{satisfies}\quad \xi_h h=\xi_h .
$$

Write the $g$ cycle through $a l$, for $l\in H$, as
$$
          a l,\quad \xi_l,\quad c l^{-1},\quad
          \rho_l=c l^{-1}g,\quad \sigma_l=a l g^{-1}.
$$
The list has period dividing five, with repetitions allowed if a point is
fixed. If **for all** $l$ the positions $\xi_l,\rho_l,\sigma_l$ lie
outside $A$, applying the first identity of (1) at $a l$ gives
$$
       c h^{-1}l^{-1}=a(l h)g^2=c l^{-1} h^{-1}\qquad(h,l\in H).
$$
Thus every commutator fixes $c$, contradicting $H'=H$ and $c\in A$.
We will force this situation.

## 2. A midpoint in the other support is impossible

Suppose first $b\in B$, and choose $k\in K$ moving $b$. We show
$\xi_h\in B$ for **every** $h\in H$. Put $D=h k$. From $(Dg)^5=1$ we get
$$
                 DgDgD=g^{-1}D^{-1}g^{-1}D^{-1}g^{-1}.
$$
Whether the right hand side sends $a$ to $c$ is independent of $h$.
Indeed this asks whether $e D^{-1} g^{-1}=d D$, and $e,d$ are outside
$A$ while $k$ preserves its complement. On the left it asks whether
$$
                 \xi_h D g=c h^{-1},
$$
since $aD=a h$ and $cD^{-1}=c h^{-1}$. By (1) and $\xi_h h=\xi_h$,
this is equivalent to $\xi_h k=\xi_h$. At $h=1$ it fails by choice of
$k$. This proves the assertion.

Consequently at most one of $\rho_l,\sigma_l$ belongs to $A$, since
$\xi_l\in B$ and at least one more point must be in $B$.
Suppose $\rho_l\in A$ and $\sigma_l\notin A$. For any $h\in H$
the cycle of $hg$ through $a l$ reads
$$
        a l,\quad \xi_{lh},\quad c h^{-1} l^{-1},\quad
        \rho_{h^{-1}l h},\quad \sigma_l .
$$
Here $\xi_{lh}$ lies in $B$ and is fixed by $h$, and the predecessor
of $a l$ is $\sigma_l$ since that point is also fixed by $h$.
Comparing the last step into $\sigma_l$ with $\rho_l g=\sigma_l$ gives
$$
                 \rho_{h^{-1}l h}=\rho_l h^{-1}.                    \tag{2}
$$
In particular $\rho_{h^{-1}l h}\in A$ for every $h$, so
$\sigma_{h^{-1}l h}\notin A$. Thus (2) also applies with $l$ replaced
by any of its conjugates under $H$. Computing at the conjugate by $hj$
directly, and then successively by $h$ and $j$, gives
$$
       \rho_l j^{-1}h^{-1}=\rho_l h^{-1}j^{-1}\qquad(h,j\in H).
$$
This contradicts perfectness at $\rho_l\in A$. The possibility
$\sigma_l\in A$ is excluded by exactly the same argument for $g^{-1}$
starting at $c$, replacing $l$ by $l^{-1}$. The midpoint remains $b$.

We have now forced all three positions outside $A$ for every $l$,
contradicting Section 1. Hence $b\notin B$.

## 3. The remaining midpoint

The preceding result applies to **any** mixed cycle. One of the
two supports occupies exactly two positions there. Choose it as $A$,
interchanging the subgroups if necessary, and put the positions in the
form of Section 1. The midpoint $b$ is outside both supports, so $d,e$
both belong to $B$. In particular every mixed cycle contains precisely
two points of each support.

For each $h\in H$, (1) gives the $hg$ cycle
$$
                    a,\quad \xi_h,\quad c h^{-1},\quad d,\quad e.
$$
It is mixed, so $\xi_h$ lies outside both supports. Use the new group element
$$
                       g'=(g^{-1} h g)g .
$$
The cycle of $g'$ from $e$ starts
$$
                    e,\quad a,\quad b,\quad c h^{-1},\quad \rho_h .
$$
Indeed $g^{-1}h g$ fixes $e,a$ since $d,e$ are fixed by $h$, and takes
$b$ to $\xi_h$. It fixes $c h^{-1}$ since its $g$-predecessor is $\xi_h$,
fixed by $h$. This mixed cycle has $e\in B$ and $a,c h^{-1}\in A$,
with $b$ in neither. Thus $\rho_h\in B$. In the original $g$ cycle
through $a h$ we now have a point $\rho_h\in B$ and two points of $A$.
The remaining positions are outside $A$ by the two-per-support count.
This holds for every $h$, yielding the contradiction of Section 1 and
proving the theorem.

The [pointed argument](BranchPoints.md) uses this result repeatedly on orbits of subgroups.
