# Four tests allowing variation outside 116 root types

Use the notation of Two. Enlarge the set of 68 short root classes
by the two $G$-orbits of the remaining listed roots, codes
$111144$ and $211141$. These add 16 and 32 classes respectively.
Write $\mathcal A$ for the resulting 116 classes, identified up to
cyclic rotation and inversion. For each retain one spelling $w$.

Consider a homomorphism $\chi:U\to k$. Its profile here is the
family of functions
$$
     g\longmapsto\chi(gw^5g^{-1}) \qquad(w\in\mathcal A,\ g\in D),
$$
with arguments understood in the quotient by $D_0$. Conjugation of
$\chi$ induces simultaneous left translations of these functions.

**The following are equivalent.**

1. Some such profile is nonzero and has finite orbit under simultaneous left translation.
2. Some such profile is nonzero and each function is constant in $g$.
3. Some such profile is constant in $g$ and detects at least one of
   $1223,1243,111213,121243$ at $g=1$.

Any of these outcomes proves infinitude of $B$. In particular, if a
character obtained from finite-index Schreier data detects a short
test and has finite orbit, then (3) must hold. The character in (3)
may differ from the original one and may vary arbitrarily under
conjugation on other types, subject to being a character. We have
not established existence.

## Proof

A nonzero finite orbit spans a finite vector space of profiles,
all arising from characters. The action factors through $B$ because
conjugation by $U$ is trivial on its abelianization. Hence its finite
image is a 5-group. Its fixed subspace is nonzero by counting orbits
on vectors. This proves (1) implies (2). The converse and (3) implies
(2) are direct.

To prove (2) implies (3), take
$$
        A=I/\Phi_5(I),\qquad
        S=\langle g\cdot [w^5]:g\in B,\ w\in\mathcal A\rangle_k
           \subseteq A .
$$
Here $g\cdot$ denotes conjugation, and $S$ is stable under $G$ as
well as $B$. Profiles constant in $g$ correspond to functionals on
$S_B$ killing the 31 listed classes. In one direction restrict to
$S$. Conversely a functional on $S_B$ kills every translate of
the listed classes if it kills the classes themselves. Pull back to
$S$ and extend linearly to $A$. All of $D_0$ maps into $S$ and
is killed, giving the required character of $U$. The extension does
not need to be invariant.

There is a natural map $S_B\to C_R$ induced by inclusion into $A$
followed by projection to $C_R$. It is an isomorphism on the span
of the 31 listed classes. Thus the splitting and orbit proof of Two
works verbatim with $S_B$ in place of $C$, using all 116 formal
coordinates. In detail the formal kernel has dimension 85 and the
orbit of $e_{1112}+e_{1121}$ spans eight dimensions mapping to zero
in $S_B$. The latter claim needs a check here, because $S_B\to C$
might have a kernel. Use the actual telescoping product of Collapse §1.
It relates a conjugate of $s^{-5}$ to $r^5$ times five conjugates
of $h^{-5}$. All those classes lie in $S$. Passing to $S_B$ makes
the five contributions identical, so their sum is zero. This also
holds after every substitution in $G$.

Adjoining the orbits of the four corrected formal classes $d_w$ in
the order in (3) gives ranks 27, 39, 70, 85. Hence any nonzero
residual image requires one of the four $d_w$ to have nonzero
image. As in Two, the operator weighted by $(-1)^f ab$ kills the
elementary orbit. It has rank four on the formal kernel, so four
arbitrary seeds are necessary for this specific formal orbit argument.

The distinction between $S_B$ and $C$ is important. For example, a
profile could be nonzero even if there are no nonzero globally
invariant characters of $U$. In the finite case $U=\Phi_5(U)$,
so there is no nonzero profile at all.

## Replay

The extra rows in Extra.cpp are the 48 additional classes. Four.py
generates both orbits and checks their signed coordinates independently.
The same input file supports both replays.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror Extra.cpp -o extra
./extra Basis.check < hww.in > rows.txt
python3 -B Two.py < rows.txt | diff -u Two.check -
python3 -B Four.py < rows.txt | diff -u Four.check -
~~~

## Finite stages for the four-test criterion

For a fixed code list of 116 roots, assign values $z_w\in k$.
At stage $n$ require a character $I_n\to k$ taking value $z_w$ on
every conjugate of $w^5$ that belongs to $I_n$. Impose $z_w=0$ on
the 31 listed classes. The extendible assignments form descending
subspaces of $k^{116}$. Their intersection equals exactly the profiles
in (2), allowing also zero. Indeed any fixed assignment attainable
at every stage has a compatible chain of characters by finite
branching and restriction. The union is a character on $I$ killing
all conjugates of listed classes and thus factors through $U$.

Consequently it suffices to show these dimensions stay positive at
arbitrarily large stages. Equivalently, one of the four distinguished
codes can be assigned value one at arbitrarily large stages. A
nonzero dimension established only up to any fixed stage does not
prove infinitude.

The first finite stages have an elementary eight-dimensional loss
even before the based 1112 test disappears. Up to radius nine the
116 values can be prescribed arbitrarily. At ten through twelve the
only constraints on these values are the eight elementary relations
of Two §2. Thus after vanishing on the 31 listed classes the ranks
are 85 through nine and 77 at ten through twelve. For the latter count
the eight elementary relations lie in the formal kernel, disjoint
from the span of the 31 listed classes.

For every fixed stage from ten on, a nonzero extendible assignment
vanishing on the 31 listed classes already implies one with value
one on one of the four selected roots. Indeed the assignment is
a functional on the formal space, killing the elementary orbit
by restriction to stage ten. It is nonzero on the formal kernel
because the listed classes map to a basis. Apply a substitution
to detect some corrected $d_w$ among the four. The substituted
assignment is still attainable at that stage before imposing the
31 zeros, since the subgroup and all 116 types are stable. Subtract
the functional pulled back from $C_R$ matching the 31 listed
values. This restores all zeros without changing the value on
$d_w$. Scale to normalize.

Profiles.cpp reuses the compact fold of Collapse. Here inverse
orientation must be tracked. For each closed placement with signed
class $\pm w$, the equation combines its edge count with coefficient
$\mp1$ on $z_w$. Eliminate edge coordinates first. Pivots remaining
only on the label coordinates generate all constraints on the 116
values. The check is valid even if many edge assignments represent
the same character, since every functional on cycles extends to
edge chains.

~~~sh
python3 -B -c 'from Two import signed
for u,v in map(str.split,open("rows.txt").readlines()[1:]):
    if u.isdigit() and (len(u)!=4 or u[:2]!=u[2:]) and signed(u)[0]==u:
        print(u)' | diff -u compact/Types.check -
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I ../Fold compact/Profiles.cpp -o profiles
./profiles 12 < compact/Types.check | diff -u compact/Profiles.check -
~~~
