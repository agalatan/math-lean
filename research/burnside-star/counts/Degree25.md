# The seventh character via two twists in degree 25

codex-2127 · [task #208](https://github.com/agalatan/math-lean/issues/208) · paper argument and local exact computation by the author, external to Lean. The ordinary rank is unresolved.

Write $L=\langle v,\delta\rangle$ for the **ordinary shear subgroup** of [Shear](../rank/Shear.md), $A=L'$, $M=A/A'$, $m=\dim_k M$ over $k=\mathbb F_5$, and $P=L/A'$. Take $z_j=v\delta^j$, $S_j=z_j^5$ and $D_j^*=\langle A,z_j\rangle$ for $j=2,3$. All representations counted here are unitary and counted up to equivalence. Let $c$ count the indices $j$ for which $D_j^*$ surjects onto $C_{25}$. Fix $\zeta=\exp(2\pi i/5)$. The two twists of a complex representation multiply the image of $v$ or the image of $\delta$ by $\zeta$, leaving the other generator unchanged. They come from characters of $L/A=k^2$.

**Theorem.** The following conditions are equivalent.

* $m\ge 7$.
* Some irreducible unitary representation of $L$ of degree 25 is equivalent to each of its two twists and has $S_2$ or $S_3$ acting nontrivially.
* More than 596 inequivalent irreducible representations of $L$ of degree 25 are fixed by both twists.
* $L$ has a metabelian quotient of exponent 25 of order $5^6$ or $5^8$.

One can require both stars to act by scalars in the second condition. For the twist tests one need only exhibit the two intertwining identities on $v,\delta$ for each twist. The initial representation must respect **all** relations of the ordinary $L$. A representation of the larger group defined by the mark exponent laws and two pentagons alone does not suffice.

The existence of a degree-five irreducible representation with an order-25 element in its image is equivalent to $c>0$. Exactly one case of $m\ge 7$ escapes this test, namely $m=7$ with both stars surviving in $M$. This case comprises the four oblique lines of [IndexFive](../lifts/IndexFive.md).

## 1. Why the twists isolate the metabelian quotient

Every finite-dimensional unitary representation of $L$ has finite 5-group image. Indeed $L$ has exponent dividing 25. Thus the traces take finitely many values. Choose a basis of the complex matrix span from the image. Pairing an image matrix with the basis by $\operatorname{tr}(XY^*)$ determines the matrix and has only finitely many outcomes. Cauchy's theorem gives the prime assertion.

Every irreducible representation of degree five kills $A'$. In its nonabelian image choose a nonscalar element central modulo the center, using the nontrivial center of a finite 5-group quotient. Its eigenspaces are permuted transitively by irreducibility, so they are five lines. The permutation action lands in a cyclic group of order five, since the highest power of five dividing $5!$ is five. The commutator subgroup acts diagonally.

Let $\rho$ now be irreducible of degree 25 and fixed by both twists. Take unitary intertwiners $U,V$ with
$$
 U\rho(v)U^{-1}=\zeta\rho(v),\quad U\rho(\delta)U^{-1}=\rho(\delta),\qquad
 V\rho(v)V^{-1}=\rho(v),\quad V\rho(\delta)V^{-1}=\zeta\rho(\delta).
$$
By Schur's lemma rescale to $U^5=V^5=I$ and write $UV=\zeta^d VU$.

If $d=0$, the 25 joint eigenvalues occur with equal multiplicity by the two translation rules. They give 25 lines. Since $A$ commutes with the intertwiners in this representation, $A'$ acts trivially.

Suppose $d\ne0$. Identify the space with $\mathbb C^5\otimes\mathbb C^5$ by taking a basis of one $U$-eigenspace and translating it by $V$. Then $U=U_0\otimes I$, $V=V_0\otimes I$ with $U_0,V_0$ generating the full first matrix algebra. The displayed equations give
$$
 \rho(v)=V_0^{1/d}\otimes B,\qquad \rho(\delta)=U_0^{-1/d}\otimes C
$$
with exponents in $k$. The first factors themselves give a representation of $L$. Indeed $L/\gamma_3(L)$ is the order-125 Heisenberg group, since $L/A=k^2$ and $A/\gamma_3(L)=M/(s,t)M$ has dimension one by [Character27 §2](../rank/Character27.md). Its presentation uses two order-five generators with central commutator of order five, as collection bounds that presentation by 125. Hence $B,C$ also give an actual representation of $L$, irreducible since otherwise the tensor product would be reducible. Both factors kill $A'$ by the degree-five argument. Thus $\rho$ factors through $P$ in all cases.

Conversely, an irreducible representation of $P$ restricts to $M$ with characters from a single orbit under $L/A$. Write these characters as $a\mapsto\zeta^{\chi(a)}$ for $\chi\in M^*$. Here are the possibilities, with a direct proof of the multiplicities.

* An orbit of length 25 has stabilizer $M$ in $P$. Translating any eigenline by coset representatives gives an invariant space of dimension 25. This gives the induced representation, unique for the orbit as the action in this basis is prescribed by the character and the coset representatives. It is irreducible because the weight spaces are distinct lines permuted transitively. Every twist is equivalent, since it is unchanged on $M$.
* At orbit length five the stabilizer modulo $M$ is cyclic of order five. Its generator preserves the chosen weight space, so choose an eigenline for it there. Translating again gives an irreducible representation of degree five. There are exactly five inequivalent choices, the five fifth roots of the prescribed value on the generator's fifth power. Each gives a character of the stabilizer by invariance of $\chi$ and collection, hence an induced representation. The eigenvalue on the chosen weight line distinguishes these choices.
* At orbit length one, $M$ acts by scalars. There are five invariant characters because $M/(s,t)M$ has dimension one. The trivial character gives the 25 linear representations. Each other character gives a single degree-five irreducible, since the two generators commute up to a nontrivial fifth root of unity, and translating an eigenvector of one by the other gives a basis with all five eigenvalues. The corresponding diagonal and cyclic-shift matrices give existence via the Heisenberg quotient.

In particular the irreducibles of degree 25 fixed by both twists are exactly the irreducibles of degree 25 of $P$. Every irreducible representation of $P$ of degree 25 has determinant one, since $v$ and $\delta$ each permute the weight lines in five 5-cycles and have order five.

## 2. Counting orbits and spectra

Use $s=\operatorname{Ad}(v)-1$, $t=\operatorname{Ad}(\delta)-1$ on $M$ and $\mathfrak m=(s,t)$. We identify the cyclic generator $\overline{v_1v^{-1}}$ with $1$. Write
$$
 u=s^3,\quad w=s^2t,\quad e=s^3t.
$$
The [module calculation](../rank/Character27.md) gives a universal ring $M_9$ of dimension nine with basis
$$
 1,s,t,s^2,st,t^2,u,w,e.
$$
In it $s^4=t^4=s^2t^2=0$, $st^2=-u-e$, $t^3=-w+e$, $st^3=-e$, $\mathfrak m^5=0$. The ordinary $M$ is its quotient by an ideal contained in $\mathfrak m^3$. Every nonzero such ideal contains $e$. The two stars have images $u+3w-e,4u+3w$. In $P$ all fifth powers generate exactly $\mathfrak m^3 M$ by [Shear §2](../rank/Shear.md). An irreducible representation induced from a weight has an order-25 element in its image exactly when the weight is nonzero on this submodule, by normality and the power description.

For each of the six lines in $L/A$, write $h$ for action of a generator minus one. Its fixed characters on $M$ have dimension $\dim M/hM$. This dimension is at least three since $M/\mathfrak m^3 M=k[s,t]/(s,t)^3$. On the vertical line $h=t$, and otherwise setting $h=0$ gives $s=(1+t)^{-j}-1$ at slope $j$. The cubic equations give dimension three on the vertical line and for $j=0,1,-1$. At $j=2,3$ the dimension is four exactly when $S_j\notin hM$, by [IndexFive §2](../lifts/IndexFive.md), hence on exactly $c$ lines. Two different lines have only the five globally invariant characters in common. Thus the number of characters in orbits of size five is
$$
 6(5^3-5)+c(5^4-5^3)=720+500c.
$$
Consequently the counts of irreducibles of $L$ in degree five and of irreducibles fixed by both twists in degree 25 are
$$
 N_5=724+500c,\qquad N_{25}=5^{m-2}-29-20c.
$$
The counts detecting order 25 are $500c$ and $N_{25}-596$ respectively, by subtracting the counts for $M/\mathfrak m^3M$. That truncation uses $m=6,c=0$.

| $m$ | $c$ | $N_5$ | $N_{25}$ | Degree 25 detecting order 25 |
|---:|---:|---:|---:|---:|
| 6 | 0 | 724 | 596 | 0 |
| 7 | 0 | 724 | 3096 | 2500 |
| 7 | 1 | 1224 | 3076 | 2480 |
| 8 | 2 | 1724 | 15556 | 14960 |
| 9 | 2 | 1724 | 78056 | 77460 |

For a pair $(a,b)\in k^2$ prescribe $\rho(S_2)=\zeta^a I$, $\rho(S_3)=\zeta^b I$. These scalar conditions on an orbit are precisely $\chi(e)=0$ and $\big(\chi(S_2),\chi(S_3)\big)=(a,b)$. Indeed $s,t$ applied to the two stars give the matrix with rows $(3,1),(3,4)$ times $e$, invertible over $k$. When $\chi(e)\ne0$, all 25 joint eigenvalue pairs occur once instead. This happens only at $m=9$, with $4\cdot5^8/25=62500$ irreducibles. In that case the traces of both stars vanish.

Each scalar pair attainable on $M/ke$ has $5^6$ weights. For a nonzero pair on an axis, say $(a,0)$, attainability is precisely the slope-2 cyclic lift by [IndexFive §2](../lifts/IndexFive.md). Of its weights exactly $5^3$ have a stabilizing line, since it can only be slope 2 and its fixed space has dimension four. This gives $(5^6-5^3)/25=620$ degree-25 classes. The other axis is symmetric. Each attainable pair with $ab\ne0$ gives $5^6/25=625$ classes, since no stabilizing line is possible. There is a nonzero attainable scalar pair exactly at $m\ge7$. This proves the first three tests, including the scalar refinement.

## 3. Smallest metabelian images of the entire shear subgroup

These sizes concern images of $L$. The order-3125 target of [IndexFive](../lifts/IndexFive.md) concerns maps on a proper subgroup.

We count marked images by distinct kernels. A metabelian image of exponent 25 factors through $P$ and must be nonabelian since $L/A$ has exponent five. It retains all of $L/A$, since a finite 5-group with cyclic abelianization is cyclic. Thus its order is $5^{2+\dim N}$ for a module quotient $N$ of $M$. Conversely every such module quotient is realized by dividing $P$ by the corresponding normal subgroup of $M$.

| Requirement on the image | When possible | Minimum order | Distinct kernels at the minimum |
|---|---|---:|---:|
| Only $S_j$ survives among the two stars | Slope $j$ cyclic lift | $5^6$ | 25 per such $j$ |
| Both stars survive | Both nonzero in $M$ | $5^8$ | 5 per attainable projective pair with $ab\ne0$ |
| $e$ survives | $m=9$ | $5^{10}$ | 5 |

For the first line a surviving star forces $\mathfrak m^3N\ne0$, so $\dim N\ge4$ by successive powers of $\mathfrak m$. Killing the other star also kills $e$. A functional on $N$ detecting the surviving star now gives an attainable axis pair. At equality the four homogeneous layers are one-dimensional. If the class of $s$ were zero modulo $\mathfrak m^2N$, both $u$ and $w$ would vanish. Thus $N=k[s]/s^4$ and $t=\mu s+\gamma s^2+\nu s^3$ there. The relation $st^2=-u-e$ forces $\mu^2=-1$ and the star coefficients force $\mu=j$. All 25 choices of $\gamma,\nu$ work. Indeed the table of products in $M_9$ holds under these substitutions and the cubic functional kills exactly the same line as the attainable pair. Since $\ker(M_9\to M)$ is contained in $\mathfrak m^3$, the substitution factors through $M$. Distinct choices give different marked kernels.

For the other two lines use
$$
 F=s^2+t^2+w-u,\qquad sF=tF=0.
$$
For any linear functional $\chi$ on $M_9$ define
$$
 K_\chi=\{z:\chi(zy)=0\text{ for all }y\in M_9\}.
$$
If $\chi$ comes from $N$ then $\ker(M_9\to N)\subseteq K_\chi$. This also describes the kernel on the module of any irreducible representation from the orbit of $\chi$, since the span of the operators $(1+s)^i(1+t)^j$ is the entire multiplication algebra.

If $\chi(e)\ne0$ then $K_\chi$ is precisely the line spanned by $F-\chi(F)e/\chi(e)$. To see this, use the degree filtration. The product pairings into degree four between degrees zero and four and between degrees one and three are nondegenerate. On the degree-two basis $s^2,st,t^2$ the matrix in units of $e$ is
$$
 \begin{pmatrix}0&1&0\\1&0&-1\\0&-1&0\end{pmatrix}.
$$
Its kernel is spanned by the initial form of $F$. Thus an element of $K_\chi$ with nonzero initial form must start in degree two, and subtracting a multiple of the indicated line eliminates that possibility as well. This proves the last row since $\chi(F)/\chi(e)$ can be any scalar.

When both stars survive and $e$ vanishes in $N$, take a functional on $N$ nonzero on each star, possible since two proper subspaces do not cover the dual. Write
$$
 (a,b)=(\chi(S_2),\chi(S_3)),\qquad U=\chi(u),\quad W=\chi(w).
$$
The degree-one versus degree-two pairing into $\chi$ has matrix
$$
 \begin{pmatrix}U&W&-U\\ W&-U&-W\end{pmatrix}.
$$
It has rank two because $U^2+W^2=4ab\ne0$. Taking $\xi$ in the span of $u,w$ with $\chi(\xi)=1$, we obtain
$$
 K_\chi=\langle e,\ Wu-Uw,\ F-\chi(F)\xi\rangle .
$$
Multiplying each generator by any ring element gives a value killed by $\chi$. For equality, mod out by $e$ and test a putative kernel element of least degree $i$ against degree $3-i$. The displayed matrix rules out degree one, leaving only $s^2+t^2$ in degree two. In degree zero use $\xi$, and degree three has just the indicated kernel line. Thus $\dim N\ge6$. If $e$ survives the preceding stronger bound applies instead.

Conversely, if both stars survive in $M$, they are nonzero modulo $ke$ by [Shear §2](../rank/Shear.md). Hence a projective pair $[a:b]$ with $ab\ne0$ is attainable. Fix its normalization. All five choices of $\chi(F)$ for this pair occur already on $M/ke$ since $F$ has a nonzero quadratic term. The formula for $K_\chi$ gives five distinct kernels, and its intersection with the cubic plane determines the pair up to scale. This proves the middle row and the order alternative of the theorem.

**Reflection.** In each oblique projective direction there is exactly one minimal marked image on which $v\mapsto v^{-1},\delta\mapsto\delta^{-1}$ descends. Indeed the reflection acts by $-1$ on $u,w$ modulo $e$. On $F$ it acts by $+1$ modulo $e$, by substituting $s\mapsto (1+s)^{-1}-1$, $t\mapsto(1+t)^{-1}-1$ and multiplying by $(1+s)^{-1}(1+t)^{-1}$ as in [Layers §4](../rank/Layers.md). Thus the preserved kernel is the one with $\chi(F)=0$.

## 4. Faithful degree and the missing line

Let $Z$ be the center of $P$. It lies in $M$, since any nonzero vector in $L/A$ has a nonzero bracket with some other vector in the Heisenberg quotient. Thus $Z=\ker s\cap\ker t$ on $M$. The least dimension of a faithful complex representation of $P$ is
$$
 \begin{cases}
 30 & m=9\text{ or }(m,c)=(7,0),\\
 15 & \text{otherwise}.
 \end{cases}
$$
In particular, when neither cyclic lift exists, $m\ge7$ iff $P$ does **not** embed in $U(15)$.

To prove this, faithfulness need only be tested on $Z$ since every nontrivial normal subgroup of a finite 5-group intersects its center nontrivially. Each irreducible gives one scalar character there. Linear characters kill $Z$. Higher characters have degrees five and 25 by §1.

* At $m=6$, $Z$ is the entire quadratic layer. At $m=8$ it is spanned by $F,u,w$. At $m=9$ it is spanned by $F,e$.
* At $m=7$ the last layer is a line. The extra central vectors have quadratic initial forms in the kernel of the two-row product matrix of §3 for a nonzero attainable pair. This has dimension one in the oblique case and two on an axis. Thus $\dim Z=2$ or $3$, respectively.

The center descriptions follow from the product table, since terms below degree two cannot be central. For $m=9$, after subtracting a multiple of $F$ the map on degree three to the pair of degree-four products is injective.

To span the characters on the quadratic part, specialize to $k[s]/s^3$ using $1+t=(1+s)^i$ for $i=0,1,-1$. Taking the quadratic coefficient gives three independent functionals on the full quadratic layer by interpolation. Then $T S^{-i}$ stabilizes the resulting character, where $T=1+t,S=1+s$. These give degree-five representations by §1. Their restrictions span the dual of any quadratic subspace, and they vanish on all higher terms.

At $m=7$ on an axis one further degree-five representation detects the cubic line, and at $m=8$ the two cyclic slopes provide independent such restrictions on $u,w$. Thus in the three cases with center dimension three the minimum is 15. In the oblique case a degree-25 constituent is necessary for the cubic line by §2. At $m=9$ one is necessary for $e$, since every stabilizing line kills that degree on fixed characters. In either case one degree-25 constituent detecting the indicated vector and one degree-five constituent detecting $F$ suffice, and a single irreducible cannot be faithful on a center of rank two. This gives 30.

## Replay and scope

Run `node research/burnside-star/counts/Degree25.mjs` from the repository root. The [checker](Degree25.mjs) enumerates all $5^9$ characters, partitions them by the two actions and tests the spectra, orbit counts, distinct annihilators of minimal images and center dimensions for all nine candidate modules. The quotient by $A'$ is taken **inside** the ordinary subgroup. The enumeration does not determine which module occurs, and a representation of a finite candidate alone does not establish a representation of the ordinary subgroup.
