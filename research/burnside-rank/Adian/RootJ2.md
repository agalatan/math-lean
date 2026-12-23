# One central element for J₂

Apply [the cone argument](Tagged.md) to the new presentation Q. In particular use the power-cover cone for
H, one cone for J₁ itself (trivial apex stabilizer), and one fifth-power
cone for J=J₂ with apex group ⟨J⟩ of order five, disjoint in the indexed
list from all other short, catalogue and padded types. Use the actual
primitive cyclic spellings. If J has been rewritten, the rewriting
must preserve its conjugacy class using only untagged laws. No separate
J₁⁵ cone is used. The padding prescriptions enumerate every word, with
fixed spelling per family at all late stages.

Write D=C₅*C₅, N=ker(D→Q), B=B(2,5), U=ker(D→B), K=U/N, k=F₅.
The projection to B uses the known ordinary identity J₁=1.

## Construction and perfectness

The simply connected S131 cone complex X is acyclic over k; its
base graph Λ has fundamental group N. The relative homology sequence
identifies N_ab⊗k with the direct sum of H₁ of the indexed graphs by
inclusion. Therefore the D-invariant tag λ:N→k giving +1 on every
positive translated J⁵ and zero on every other summand is well-defined
and onto. Changing the representative of a J apex rotates its cycle
by a whole root, preserving orientation. The same proof works over ℤ:
a nonzero integral cellular two-cycle divided by the common maximal
5-power would give a nonzero mod-five one, since there are no 3-cells.

Form Q̃=D/ker λ, with central kernel ⟨z⟩ of order five over Q, where
z is the image of J⁵. Set K̃=ker(Q̃→B). Thus K̃/⟨z⟩=K.

For each of the 68 padding periods r and every m≥1 the normal closure
of r^(5m) in Q̃ equals K̃. The untagged padded laws still hold literally,
so a sufficiently late stage gives every ordinary fifth power after
this filling. Conversely r^(5m) dies in B. This gives no finite images
of K̃ except the trivial one: every conjugate of r^(5m) is an mth power
inside K̃, so use the order of the finite image for m.

For perfectness fix a spelling w=a₁⋯a_s, prefix p_j=a₁⋯a_j, and one
padding family r. In Q̃ take

    b_ij = w^i p_j r⁵ p_j⁻¹ w^(−i)    (0≤i<5, 1≤j≤s).

The padded relation gives w⁵=(∏_i ∏_j b_ij^(n_j/5))⁻¹ with every
exponent divisible by m at a suitable stage, for each m. Thus in
the abelianization of the fixed finitely generated subgroup ⟨b_ij⟩
the image of w⁵ belongs to every multiple subgroup and vanishes.
All such fifth powers generate K̃ because they generate U in D.
Hence K̃, and also K, are perfect even when B is infinite. In
particular the issue is whether z is a *single* fifth power in K̃.

## Exact test and root classification

The following are equivalent.

* J=1 in ordinary B.
* z has a fifth root in K̃.
* K̃ contains an element of order 25.

Indeed the image of J itself provides the first implication. A root
has order 25. An order-25 element in Q would preserve the unique
vertex fixed by its fifth, impossible because all vertex stabilizers
have exponent five. Hence an element of order 25 in K̃ has nonidentity
fifth in ⟨z⟩; raising it to a power invertible modulo five gives a
root of z.

For any root project to Q. Its image has order five, so fixes a unique
vertex by S131. All base factors split in Q̃ because x⁵=y⁵=1 already
in D. The H apex splits because every H⁵ relation has tag zero.
Every other untagged cyclic apex splits for the same reason, including
padded roots mapping to one in B. There are no test-line apices. The
only possible fixed vertex is a J apex. Thus the root is conjugate in
Q̃ to J^i z^a, where taking the fifth forces i=1 mod 5. Conversely
every conjugate of J z^a is a root. Such a conjugate lies in K̃ exactly
when J=1 in B.

The five Q̃-conjugacy classes of roots are distinct: a conjugator
between J z^a and J z^b projects to a centralizer of J, which fixes
its unique apex and lies in ⟨J⟩. The preimage of this cyclic group is
⟨J⟩ of order 25 in Q̃. Thus a=b and the root centralizer is exactly
this order-25 group. When J dies in B each of these five classes
splits into |B| classes under K̃-conjugacy, by the cosets of K̃ since
the centralizer is then contained in K̃.

## A single cup square

Let c∈H²(K;k) be the class of K̃→K, identifying z with 1. This class
is nonzero since a splitting would give a nonzero character of the
perfect group K̃. The dichotomy is

    J≠1 in B  ⇔  c²=0,
    J=1 in B  ⇔  c^n≠0 for every n≥1.

In fact H^j(K;k) restricts isomorphically to the product over vertex
orbits of H^j(K_v;k) for j≥3. In the exact augmented cellular complex
of X, C₂ and C₁ are free k[K]-modules by the free action on positive
cells. Hence ker(C₀→k) has projective dimension ≤1. The Ext sequence
gives the claimed isomorphism by decomposing C₀ into vertex permutation
modules and using induction-restriction adjunction.

If J survives, its cyclic stabilizers meet K trivially and c restricts
to zero at every other vertex by the splittings above. Thus c kills
every positive-degree class by cup product. If J dies, restriction to
a J apex gives the nonsplit C₂₅→C₅. Its degree-two class acts by the
two-step periodic shift on the cohomology of C₅, so all powers survive.

More precisely, if J dies, multiplication by c on H^j(K;k), j≥3,
is the projection to the J apex factors followed by periodicity and
inclusion. Its image is the full product k^B, one coordinate per K-orbit
of J apices. This remains true for j=2: choose arbitrary tags on these
orbits and zero elsewhere. They are K-invariant on N_ab⊗k and define
classes of H²(K;k) by pushing out the extension U→K. On each C₅
stabilizer the restriction is exactly the chosen multiple of the
periodicity class. No finite-dimensional assumption is needed.

This does not decide the square. In particular c is nonzero in both
cases, and testing for a root in all of Q̃ would always succeed.
