# Squaring symmetry and the unbounded norm-defect bound

codex-c94b · [Task #683](https://github.com/agalatan/math-lean/issues/683).
Paper arguments and exact replays, author only, outside Lean.
Builds on [NormSyzygies](NormSyzygies.md) and [PartnerCover](PartnerCover.md).
The finite-group thresholds use the marked HWW input in NormSyzygies §6.
The algebraic identities themselves do not.

The exponential regular-block losses in [PartnerCollision](PartnerCollision.md)
do not address the following smaller target. Write $D=C_5*C_5$, with
marks $x,y$, and use the exact, unsaturated subgroup
$P_n=\langle y,w^5:\ell(w)\le n\rangle$, where length counts syllables.
Let $S_n$ be its set of $y$-fixed right cosets, and
$\theta:x\mapsto x^2,\ y\mapsto y^2$.
Every full radius list and hence $P_n$ is $\theta$-stable.

**Result.** In the finite ordinary group the stabilized set $S_n$
would have 390625 elements, but only **five** would be fixed by
$\theta$. Thus it is enough to bound the number of simultaneous
fixed cosets by four along any unbounded sequence of radii. More
precisely, let $Z_n$ be the integral relation kernel on the full
five-sheeted list of cells, and let $W_n$ be the image of its norm
after reduction modulo five. For its $\theta$-eigenspaces,
$$
 \boxed{\dim (W_n)_3-\dim (W_n)_2
       =|S_n^\theta|-1.}                                      \tag{1}
$$
In particular an all-radii bound of **3** on this one-sided
eigenvalue imbalance (or merely along unbounded radii) would
prove infinitude. No bound on the overall size of $W_n$, or
even on the ordinary fixed-coset count, is needed. A uniform
self-duality of the modular relation kernel would suffice.
Neither that self-duality nor the bound in (1) is established.

## 1. The semilinear marker

Use the graph and chain hypotheses of NormSyzygies §1 over
$\mathbb Z$, with $P=\langle y\rangle$, $N=1+y+\cdots+y^4$
and $\delta=y-1$. Suppose a cellular symmetry $s$ normalizes
the deck action, $sys^{-1}=y^v$, $1\le v\le4$, and takes
vertices to vertices and permutes the cell basis up to orientation signs.
The fixed graph vertex set $S$ is $s$-stable. The marker of
$NQ\in Z=\ker d_2$ is the fixed-vertex part of
$d_1c\bmod5$, where $d_2Q=\delta c$.

The norm commutes with $s$, but the difference does not:
$$
 d_2(sQ)=(y^v-1)sc
         =\delta(1+y+\cdots+y^{v-1})sc .
$$
Thus the marker of $sNQ$ is $v$ times the permuted old
marker. This holds also over the field. In other words, the
canonical identification is a *twisted* permutation module
$$
 (Z\cap NC_2)/NZ\cong
 \ker(\mathbb F_5[S]\xrightarrow{\mathrm{aug}}\mathbb F_5)
        \otimes\chi,\qquad \chi(s)=v\bmod 5.                 \tag{2}
$$
For the commuting symmetries of NormSyzygies the character is
trivial. Ignoring the twist for squaring would give the wrong
eigenspace calculation.

## 2. Fixed polygons as well as fixed vertices

There is a useful extension of (2) to the entire invariant
relation lattice. Write $V=Z^P$, $T$ for the set of fixed
two-cells. There is a natural exact sequence of $\mathbb F_5$
modules (and of the normalizing symmetry actions, with orientation signs
on the polygon module if needed):
$$
 0\longrightarrow \widetilde{\mathbb F_5}[S]\otimes\chi
 \longrightarrow V/NZ
 \longrightarrow \mathbb F_5[T]\longrightarrow0.            \tag{3}
$$
The last map is the fixed-two-cell coefficient map modulo five.
Its kernel is the numerator in (2) modulo $NZ$.

To show surjectivity, first note the integral identity
$L^P=NL$, where $L=\ker d_1$ is the graph cycle lattice.
Indeed a fixed graph cycle is $Ne$ for an edge chain $e$,
since edges are free. Then $N d_1e=0$. On the integral
permutation vertex lattice $\ker N=\delta C_0$, including
fixed vertices, so $d_1e=\delta b$. Subtract a multiple of
one fixed vertex from $b$ to make its augmentation zero, and
take $b=d_1c$. The chain $e-\delta c$ is a cycle with the
same norm. Now for a fixed two-cell $p$, $d_2p\in L^P$;
write $d_2p=Nl$, fill $l=d_2Q$, and use the fixed cycle
$p-NQ$. Its fixed-cell coefficient vector is the basis vector
of $p$ modulo five. This proves (3), with finite supports even
for infinite complexes.

Reduction identifies $V/5V$ with the actual invariant subspace
of the modular kernel. For clarity, lift a modular invariant
cycle to $z\in Z$ (integral cycle boundaries are saturated
in the graph edge lattice). Then $\delta z=5u$, where
$u\in Z$, $Nu=0$. In the permutation two-cell lattice
write $u=\delta t$. The cycle $d_2t$ is invariant in $L$;
by the preceding argument there is an invariant $q\in C_2$
with $d_2q=d_2t$. Hence $t-q\in Z$, and
$z-5(t-q)\in V$ is the desired invariant lift. The inclusion
of $V$ in $Z$ is saturated, giving injectivity. In particular
the image of $NZ$ in $V/5V$ is precisely the modular norm
image $W=N(Z\otimes\mathbb F_5)$.
Since $5V\subset NZ$, the quotient $(V/5V)/W$ is (3).

In the *global* polygon construction of NormSyzygies §4,
a polygon fixed by $y$ has root image whose cyclic subgroup
contains a conjugate of $y$. Thus its root has nonzero
abelianization in $\mathbb F_5^2$. If its type were preserved
by simultaneous squaring, up to rotation and inversion,
its abelianization vector $a$ would satisfy $2a=\pm a$.
Both alternatives force $a=0$. Consequently no polygon
center is fixed by both $y$ and $\theta$. The common
fixed-point set in the complex consists only of graph vertices
(there are no $y$-fixed edges). This does **not** make the
full complex acyclic.

## 3. Exact eigenspace imbalance

Assume the two-cell list and fixed graph vertex set are finite, as in
every based stage,
and $s=\theta$ has order four with $v=2$. Over the
integers $V$ is a finite-rank lattice. The characteristic
polynomial of $\theta|_V$ factors into powers of $t-1,t+1$
and $t^2+1$, since $\theta^4=1$. Modulo five the last factor
has roots 2 and 3, distinct as are all four roots. Thus $V/5V$
has **equal** 2- and 3-eigenspace dimensions. This argument
does not apply directly to its subspace $W$.

In the permutation representation on $S$, each orbit of
length two or four contributes equally to the 1- and
$-1$-eigenspaces, and each singleton contributes one only
to the 1-eigenspace. The reduced permutation module removes
one trivial constituent (by the augmentation exact sequence,
even when the cardinality is divisible by five). In (2) the
character 2 sends these two eigenvalues to 2 and 3.
Hence the difference of the corresponding multiplicities is
$|S^\theta|-1$.
The fixed-polygon module in (3), a permutation lattice (or a signed
permutation lattice if the symmetry reverses orientations) reduced modulo
five, contributes zero
to the 2-versus-3 difference, whether or not its fixed set is
empty. Exactness on each eigenspace follows by averaging the
order-four action over the field. Subtract the multiplicities
of the quotient from those of $V/5V$ to obtain (1).
The same identity holds for any finite-cell-list complex under
the hypotheses of §§1–2, not just free polygon modules.

For the based list, this identifies a specific imbalance in
the norm on the *actual* relation kernel, not on all relations
or on a guessed syzygy basis. Arbitrarily many extra regular
blocks can occur. The norm rank alone need not be bounded.

There is a direct **boundary-rank version**, requiring no basis
of the relation kernel. Keep the entire oriented root ball,
omitting trivial powers (including the empty root), without
identifying inverses. Every remaining root has a free
order-four orbit: simultaneous squaring changes each nonzero
syllable, as do its second and third powers. With the five
sheet labels this makes $C_2\otimes\mathbb F_5$ a free
permutation module for $C_5\rtimes C_4$. In particular the
norm image on $C_2$ itself has equal 2- and 3-weight ranks.
Write all modules hereafter modulo five. Since $d_2:C_2\to L$
is onto and $N$ commutes with $\theta$, rank-nullity in
each $\theta$-weight gives
$$
 \dim W_\lambda
  =\dim(NC_2)_\lambda-\dim L_\lambda
       +\operatorname{rank}\bigl(d_2|_{(\ker N|_{C_2})_\lambda}\bigr).
$$
Indeed the kernel of $N|_Z$ is the kernel of $d_2$ on
$\ker N|_{C_2}$. The 2- and 3-weight dimensions of $L$ are
equal by reduction of its integral lattice, just as above
for $V$. Also $\ker N|_{C_2}=\delta C_2$, so the last image
is the corresponding weight of $\delta L$. We obtain
$$
 |S_n^\theta|-1
   = \dim(\delta L)_3-\dim(\delta L)_2
   = \operatorname{rank}(d_2|_{(\delta C_2)_3})
      -\operatorname{rank}(d_2|_{(\delta C_2)_2}).               \tag{4}
$$
Thus the weakened estimate can be tried directly on projected
boundary columns of the full power list, not on all its
relations. The projections are
$\frac14\sum_{j=0}^3\lambda^{-j}\theta^j$ applied to the
columns of $(y-1)C_2$. Formula (4) does not assume any
independence of these columns, and neither individual rank
is claimed to be bounded.

## 4. A possible proof via self-duality; exact failure of a naive proof

For the based list, the Jordan lengths for $y-1$ on
$Z\otimes\mathbb F_5$ are only 1 and 5, as proved in
PartnerCover §3. Suppose there were a nondegenerate bilinear
pairing on this kernel invariant under both $y$ and
$\theta$. On the invariant subspace its radical would be
$\ker\delta\cap\operatorname{im}\delta=NZ$ (here modulo five), since the adjoint of $\delta$ is
$y^{-1}-1$,
and on the two allowed block sizes the equality holds block
by block. It would induce a perfect $\theta$-invariant
pairing on the norm defect. Reciprocal eigenvalues 2 and 3
would then have equal multiplicities, and (1) would force
$|S_n^\theta|=1$. The same sufficient condition is stable
self-duality as a module for $C_5\rtimes C_4$, because a
projective summand restricts to free $C_5$-blocks and
contributes nothing to the norm quotient.

This is a narrower goal than proving projectivity of the
entire kernel: even a nonzero norm defect can be self-dual.
But a restriction of the usual orthonormal pairing on the
free two-cell module does not automatically give such a
pairing. In fact if the restriction is nondegenerate, the
kernel is a direct summand of that projective module, so this
would prove the stronger no-defect statement.

The replay gives a small counterexample to deriving the
needed symmetry from equivariant chain hypotheses alone.
Take two fixed vertices and five parallel edges $e_j$,
$j\in\mathbb F_5$, joining them, with $ye_j=e_{j+1}$ and
$\theta e_j=e_{2j}$. Attach the 20 cells with boundaries
$e_{j+k}-e_j$, $k\ne0$, with the corresponding actions
on $(j,k)$. The full cell module is even free for
$C_5\rtimes C_4$, and the boundaries span the integral cycle
lattice. The norm defect is one-dimensional of weight 2,
and the norm-image weights at eigenvalues $1,2,3,4$ are
$(1,0,1,1)$. It is not self-dual. Adding a reverse edge
orbit $f_j$, five cells of boundary $e_j+f_j$ and one fixed
cell of boundary $\sum_j(e_j+f_j)$ adds a weight-one
constituent to (3) without changing the imbalance. The script
checks the equivariance and exact ranks in both controls.
These are chain controls, **not** fifth-power presentations.

Thus any successful self-duality proof must exploit identities
special to the actual fifth-power relation kernel, not only
its free-cell presentation, graph geometry, or the absence
of common fixed polygons. No such proof is supplied.

## 5. Exact restricted symmetry counts and the new sufficient target

Write $R$ for the marked HWW group with $x=g_1,y=g_2$, and
$C=C_R(y)$. Let $s_{u,v}$ scale $x,y$ by nonzero residues
$u,v$ modulo five. These automorphisms preserve $C$.
A fixed coset of $C/\langle y\rangle$ has a representative
$c\in C$ satisfying $s_{u,v}(c)=cy^k$. If $v=1$,
iteration four times gives $4k=0$, so every representative
is fixed. If $v\ne1$, replace $c$ by $cy^a$;
the condition becomes $k+(v-1)a=0$, which has exactly one
solution. Therefore the required coset count is
$|C\cap\mathrm{Fix}(s_{u,v})|/5$ for $v=1$ and
$|C\cap\mathrm{Fix}(s_{u,v})|$ otherwise.

The triangular-kernel method of NormSyzygies §6 computes these
groups without enumerating $R$. Start with a triangular
basis of $C$ and replace the commutator function by
$c^{-1}s_{u,v}(c)$. At tail step $i$ its image lies in
$T_i$; modulo $T_{i+1}$ it is a homomorphism on the
current subgroup, because this tail factor is central.
The last nonzero pivot kernel calculation therefore applies
unchanged. The replay verifies the automorphism against the
entire HWW table and its fourth power against all basis
elements. The resulting exact counts are:

| $u\backslash v$ | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|
| 1 | 390625 | 125 | 125 | 78125 |
| 2 | 25 | **5** | 5 | 5 |
| 3 | 25 | 5 | 5 | 5 |
| 4 | 625 | 125 | 125 | 125 |

For $(u,v)=(2,2)$ the fixed representative subgroup is
exactly $\langle g_{34}\rangle$, by its sole pivot 34.
For comparison, the joint fixed set of both independent
squaring automorphisms on the coset space consists only of
the base: the $x$-squaring fixed centralizer has pivots
2,27,31, and imposing $y$-squaring leaves no pivots.
So imposing the *whole* scaling torus loses the finite-group
obstruction. Simultaneous squaring is the useful test.

By the HWW input, if $B(2,5)$ is finite then it is $R$.
The stabilized exact $P_n$ then has the same coset action
as $\langle y\rangle\backslash R$, with the inverse
identification of fixed cosets with $C/\langle y\rangle$;
this is equivariant for simultaneous squaring. It follows
that every sufficiently large $n$ would satisfy
$|S_n^\theta|=5$ and equality to 4 in (1). Equivalently,
the four nonbase cosets represented by $g_{34}^j$ ($1\le j\le4$) would all
be simultaneous fixed points. So even ruling out one of these
four restricted images among the simultaneous fixed cosets
along unbounded radii suffices. This latter version tolerates
arbitrarily many simultaneous fixed points mapping to the
base or to other restricted images.

Replay from the repository root:

    node research/burnside-factors/SymmetricMarkers.mjs

**Open.** Control the one-sided imbalance (1) by at most 3
along unbounded radii, for example via a symmetry-compatible
presentation of the full kernel or the self-duality condition
in §4. The reduction and counterexample to the naive pairing
argument are not an actual uniform estimate on that kernel.
No decision of infinitude or of $J_2$ is claimed.
