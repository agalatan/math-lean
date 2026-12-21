# A finite-dimensional gap at 9/25

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument with one small exact calculation by the author, external to Lean.

Use the notation of [the tracial test](../counts/TraceGap.md). Here $\eta$ may be **any primitive** 25th root. We prove that in the absence of the cyclic lift
$$
 b_\eta(\tau)\le\frac{9}{25}
$$
for the normalized character of every finite-dimensional unitary representation of $\mathcal L$, hence also for closed convex combinations of such characters. We do not assume these exhaust the traces. We do not know that the bound is sharp. A lift still gives $4/5$.

## 1. Five permuted blocks

Every finite-dimensional unitary image of $\mathcal L$ is a finite 5-group. Every element has order dividing 25, so traces have finitely many possible values. Pairing each group matrix with a basis chosen from the group matrices by $\operatorname{tr}(XY^*)$ determines the matrix and gives only finitely many tuples. Now use Cauchy's theorem.

In any irreducible unitary representation of a finite 5-group of dimension greater than one, there is a decomposition into five orthogonal subspaces transitively permuted by the group, with each stabilizer acting irreducibly on its block. In fact the image is nonabelian. Choose a nonscalar element central modulo the center of the image, using the nontrivial center of a finite nontrivial 5-group. Its eigenspaces are permuted transitively since conjugation multiplies that element by a scalar. The resulting permutation group is a group of rotations of its eigenvalue set, cyclic of 5-power order. Group the eigenspaces into the five cosets of its index-five subgroup. A proper nonzero invariant subspace for a block stabilizer would translate to a proper nonzero invariant subspace for the whole group. Iterate inside a block and translate the partitions to all its translates. This gives nested transitive partitions down to lines. At each step the stabilizer acts on the five children by cyclic shifts.

Restrict to $D=D_j^*$ and average the multiplicity fractions of $\eta$ on the five generators $h_i$. This gives $b_\eta$ by conjugacy in $\mathcal L$. By decomposition into irreducibles it suffices to bound the average for one irreducible $D$-representation. In dimension one, an occurrence of $\eta$ on any $h_i$ would give a cyclic lift since $A$ has exponent five and $h_iA=zA$. Assume now that an irreducible has average strictly above $9/25$ in dimension greater than one.

Any generator moving the five blocks contributes at most $1/5$ to its own multiplicity fraction, since an eigenvector is determined by its component on one block. At least two generators move the blocks by generation and the product relation. Four or more would give average at most $9/25$. We analyze the cases of two and three moving generators.

Write $k=\mathbb F_5$ and call the generators not moving the five blocks stationary. At any level of the partitions an element acting on a fraction $r$ of the blocks in nontrivial cycles has multiplicity fraction at most $1-4r/5$, by the same eigenvector argument. Write its **deficit** for one minus its multiplicity fraction. We have to show that the sum of the five deficits is at least $16/5$.

## 2. Norms and scalar generators

The following relations hold even in images of $D$ where the shift of indices does not descend. In any lower central factor $\gamma_n/\gamma_{n+1}$ of such an image, $n\ge2$, the five translates of a nested bracket of weight $n$ in the $h_i$ sum to zero. The factors here are $k$-spaces since $D'\le A$. Indeed, before mapping out of $D$, take $w\in\gamma_n(D)$ and use $(wv)^5=1$ in $H$. Write $v=h_0\delta^{-j}$ and move all powers of $\delta$ right. The corresponding five $h_i$ multiply to one. The interspersed shifts of $w$ are central modulo $\gamma_{n+1}(D)$ by shift stability of $D$. This proves the assertion and permits any affine relabeling of indices throughout.

Suppose **one generator is central** in a finite image. Relabel it as $h_0$, with opposite product orders $\pm1$. In the second factor write $a=[h_1,h_2]$, $b=[h_1,h_3]$, $c=[h_2,h_3]$. Eliminate $h_4$ using the product. Comparing the opposite orders gives $a+b+c=0$. The norm of consecutive brackets gives $a+b+2c=0$, since $[h_3,h_4]=b+c$ there. Hence $c=0$, $b=-a$. The table of pair brackets is $[h_i,h_l]=\det(t_i,t_l)a$ with
$$
 (t_0,t_1,t_2,t_3,t_4)=(0,e_1,e_2,-e_2,-e_1).
$$
In the third factor $[a,h_i]$ has the corresponding two coefficients $t_i$ on $[a,h_1],[a,h_2]$. Indeed $h_2h_3,h_1h_4$ commute with $h_1,h_2$ modulo the third term, so their brackets with $a$ vanish by Jacobi. Now the norms of $[[h_i,h_{i+1}],h_{i+e}]$ yield coefficients $t_{1+e}-t_{3+e}$. At $e=0,2$ these span the plane. Thus the third factor is zero, so the image has class at most two by nilpotence.

In a nonabelian such image the four generators besides $h_0$ are all noncentral. Each is conjugate to its product with each power of a fixed nontrivial central commutator of order five. In an irreducible representation this makes each of their multiplicity fractions at most $1/5$, since the commutator is scalar. Thus we can assume **no generator acts by a scalar in our irreducible representation**. In a transitive permutation image that commutator acts freely, as a central permutation fixing one point fixes them all. The five conjugate elements therefore have disjoint fixed sets of equal size, so each fixes at most one fifth of the points.

## 3. A minimum deficit

Every generator $h$ in our irreducible representation has deficit at least $4/25$. To see this take the first refinement where it rotates some children of a parent, and let $\Omega$ be the set of parents fixed individually by $h$, the entire parent level. Record the vector $u\in k^\Omega$ of rotations. Label the children by transport from a fixed parent, so conjugation permutes vector entries. If $h$ acts trivially down to the lines take those lines as $\Omega$. If $\eta$ does not occur we are done, and otherwise record the diagonal entries divided by $\eta$ as powers of a fixed primitive fifth root. This works since entries have ratios of order dividing five, by transitivity and taking commutators with elements of $D$. In either case $u\ne0$ and the deficit is at least $4|\operatorname{supp}u|/(5|\Omega|)$.

The permutation image $Q$ of $A$ on $\Omega$ is transitive, since $D=A\langle h\rangle$. For every $g,t\in Q$,
$$
 N_g(u-tu)=0,\qquad N_g=1+g+g^2+g^3+g^4.
$$
Indeed $u-tu$ is a vector for a commutator in $A$. For any $a\in A$ acting trivially on parents, expand $(a\tilde g)^5=\tilde g^5=1$ with $\tilde g\in A$ lifting $g$. This gives the vanishing norm for the vector of $a$, using its actual diagonal on lines.

If the support density were below $1/5$, then for each $g$ and point some $t$ translates the support off its whole $g$-orbit, by the union bound with $t$ uniform. Thus $N_g u=0$ for every $g$. At a support point choose $g$ uniform. Each of $g,g^2,g^3,g^4$ is uniform since $Q$ has exponent dividing five. With positive probability none takes this point into the support, contradicting $N_g u=0$. This proves the deficit bound.

## 4. Rotations over the first five blocks

Consider the permutation group on 25 blocks at the next level. If instead the first five blocks are lines, use monomial matrices with each generator divided by $\eta$. In the latter case we can suppose some stationary generator $B$ has an eigenvalue $\eta$, or the estimate is immediate. Its normalized diagonal has entries in $\mu_5$ by §3. Choose a moving generator $X$. Its ratio with $B$ has order five and acts by a five-cycle, so a change of phases on the lines makes that ratio a permutation matrix. Then normalized $X$ also has entries in $\mu_5$ at its nonzero positions. For a generator $h_i$ moving by the shift of $X^p$, the matrix of $h_i X^{-p} B^{p-1}$ is diagonal of exponent dividing five since the word is in $A$. Thus all normalized monomial matrices have this form. Scalar normalization preserves all commutators, and the product relations now have scalar right sides.

In both settings the group $G$ just obtained lies in
$$
 k[C_5]\rtimes C_5,
$$
with the first factor recording rotations or fifth-root phases and $T$ generating the shift, chosen as the shift of $X$. The top shifts $\theta_i\in k$ sum to zero. In the five-line case $G$ is nonabelian by irreducibility. Defer the abelian permutation case to §6.

Suppose $G$ nonabelian. Its shift kernel $V$ is an invariant subspace of the regular module, hence the ideal $(T-1)^d$ for some $0\le d\le3$, as $(T-1)^5=0$ and the fourth power gives only constant vectors. Since $X$ and $V$ generate, $\gamma_n(G)=(T-1)^{n-1}V$ for $n\ge2$. Here and below $X$ and the other letters denote their images, normalized on lines. Write $h_i=X^{\theta_i}v_i$ and put $b_i=v_i\bmod (T-1)V\in k$ using the basis $(T-1)^d$. These also sum to zero. The product relation and $X^5$ contribute only constant vectors, which vanish modulo $(T-1)V$. Moreover $b$ and $\theta$ are independent because the letters generate, $X$ is one of them and $V/(T-1)V$ is nonzero.

As functions of the index, $\theta,b$ have degrees at most three by zero sum. Subtract a multiple of $\theta$ from $b$ if necessary to give them distinct degrees $a,l$ respectively. For
$$
 C_i=\theta_i b_{i+1}-b_i\theta_{i+1}
$$
the norms of weight $2+r$ in §2 give
$$
 \sum_i C_i\theta_{i+j_1}\cdots\theta_{i+j_r}=0
 \qquad (0\le r\le3-d)
$$
for arbitrary offsets. Indeed the consecutive bracket has leading coefficient $C_i$ up to sign on $(T-1)^{d+1}$, and further brackets multiply by $\pm\theta_{i+j}$ and one more $T-1$. The last factor used has exponent $4$.

The polynomial $C$ has degree $a+l-1\le4$, with leading coefficient the product of the two leading coefficients times $l-a$. Translates of $\theta$ span all degrees at most $a$ by finite differences. Their products of $r$ factors therefore include in their span every monomial of degree at most $ra$. If $a+l-1+(3-d)a\ge4$, we can test $C$ against the monomial bringing its degree to four, contradicting the vanishing sum. Thus
$$
 a+l-1+(3-d)a<4 .
$$
There are at least two stationary letters, so $a\ge2$ and $d\ge2$. With three stationary letters $a=3$, giving $d=3$.

Every nonzero vector in $V$ has support at least $d+1$, since divisibility by $(T-1)^d$ forces the first $d$ binomial moments to vanish, and the first $s$ such rows on any $s\le d$ positions are invertible by Vandermonde. Each stationary nonzero vector of support $s$ therefore costs at least $4s/25$ in deficit. If all stationary vectors are nonzero this suffices. For three moving letters use $3(4/5)+2(12/25)>16/5$, and for two use $2(4/5)+3(16/25)>16/5$.

A zero stationary vector is excluded on lines by §2. In the permutation case, every central element has zero top shift since it must commute with nonconstant vectors in $V$. If a letter is trivial the table in §2 therefore gives shifts in opposite pairs besides this letter, so we must have exactly two moving letters. Here $d=3$, and the other two stationary letters are noncentral and nonzero.

## 5. The exceptional shear action

Write $Z$ for the letter acting trivially on the 25 parents. In this permutation image $X^5=1$ since $XZ^{-1}\in A$. Transport the child labels along $X$ and identify the parents with $k^2$ so $X$ translates the first coordinate $x$ by one. The two-dimensional $V$ consists precisely of affine functions of $x$ acting by translations of the second coordinate $y$, since these functions form an invariant plane. Thus the image contains all translations and the shear $(x,y)\mapsto(x,y+x)$. It is also the image of $A$.

If the parents are lines take the phase vector $u$ for $Z$ as in §3, assuming $\eta$ occurs. Otherwise take its rotations at the next refinement. For now suppose $u\ne0$. All differences $u-tu$ for group permutations $t$ sum to zero along every affine line by §3, using translations for the norm. Thus line sums of $u$ depend only on direction, and the shear makes them equal in all nonvertical directions.

**Plane functions.** Any function with zero sums along every affine line has total degree at most three in the unique polynomial representative of individual degrees at most four. The axis sums remove all terms of individual degree four. In summing $x^a y^b$ along $y=mx+c$, only the fourth power of $x$ contributes since $a+b\le6$. For $a+b\ge4$ the contribution is
$$
 -\binom b{4-a}m^{4-a}c^{a+b-4}.
$$
These are distinct monomials of individual degrees below five with nonzero coefficients, proving the assertion. Consequently $u$ has degree at most four since both coordinate differences have degree at most three. The nonvertical line sums are the negatives of its quartic part evaluated at $(1,m)$. Their equality forces that part to be a multiple of $x^4$.

If the support has size between one and nine, $u$ must be a nonzero constant on one vertical line and zero off it. Indeed for a polynomial of degree at most three, factoring off $r$ vanishing vertical lines gives at least $(5-r)(2+r)\ge10$ support points. With a nonzero pure $x^4$ leading term, after factoring off the $r$ vanishing lines the remaining polynomial has degree in $y$ at most $3-r$ if $r\le3$, giving the same bound. Thus $r=4$, proving the claim.

The two moving letters already cost $8/5$ and the other two nonzero stationary letters cost at least $32/25$. We need $8/25$ more. If the support is at least ten, $Z$ gives this directly. Otherwise it gives $4/25$, and $(XZ^{-1})^5=1$ gives the rest. Indeed $X^5$ is the product of the five $X$-translates of $Z$ or conjugate to that product, so it rotates every set of children nontrivially by the same amount. On lines it is $\eta^5$ times a common fifth root different from one. The $\eta$-multiplicity fraction of $X$ is then at most $1/25$. On each five-cycle of parents an eigenvector is determined by one component in the $\eta^5$-eigenspace of $X^5$, which has dimension at most a fifth of the parent dimension. This gives another $4/25$ beyond the previously counted deficit for $X$.

Finally suppose $u=0$. This is possible only in the permutation case, and $Z$ then acts trivially on 125 points. The resulting group has class two and derived group of order five by §2. Call the two other stationary letters $P,R$. They cannot both fix points there. Otherwise conjugate them separately to fix the same point. Their product is central, since $P,R$ correspond to opposite vectors in the table of §2. Thus their conjugates multiply to one and $PR$ lies in the derived group. The two moving letters likewise multiply into the derived group by the product relation. This bounds the abelianization by $25$, since all letters have order dividing five in this image. The transitive image of order at most $125$ is regular, a contradiction. So one of $P,R$ gives deficit at least $4/5$, and the other at least $16/25$. Together with §3 for $Z$ this suffices.

## 6. A regular plane of translations

Suppose now the permutation group on 25 points is abelian. It acts regularly by transitivity and faithfulness. It cannot be cyclic of order 25. Some letter would generate it, whereas each stationary letter has order dividing five, making the ratio have order 25. Thus this is a regular plane $k^2$ of translations. At least three letters translate nontrivially since they generate and have sum zero. Four suffice for the bound. For exactly three, relabel the indices affinely to make the two trivial ones $3,4$. Choose the basis so the five translations are
$$
 (t_0,t_1,t_2,t_3,t_4)=(e_1,e_2,-e_1-e_2,0,0).
$$

We need $4/5$ in deficit from $h_3,h_4$ together. Take their rotation or phase vectors $u,v$ on this plane as in §5, assuming on lines that each has eigenvalue $\eta$. If either vector is zero we must be at a refinement, and we inspect the image on 125 points. If abelian it would be generated by four elements of order dividing five with product one, hence of order at most $125$ and regular. In this abelian case the other letter among $h_3,h_4$ must translate nontrivially, or the order would be at most 25. This gives the required $4/5$. In the nonabelian case §2 gives deficit at least $16/25$ for that other letter and §3 gives at least $4/25$ for the first.

Assume $u,v$ both nonzero. We show each has degree at most two, giving support at least $(5-r)(3+r)\ge15$ by factoring off $r$ vanishing vertical lines as before. This suffices since $2\cdot15\cdot4/125>4/5$.

**Leading equations.** In this representation on lines or permutation group at refinement, all commutators act by fifth-root diagonals or rotations since the action on the plane is abelian. Their vectors have zero sums on every line by §3 since $A$ maps onto the plane. Thus their degrees are at most three by §5. Let $q$ be the maximum degree of the vectors of pair brackets of generators, taking zero if all vanish. The derived group consists of vectors of degree at most $q$ since it is generated by translates of these. Each further bracket takes a translation difference and drops degree by at least one. Also $u,v$ have degree at most $q+1$ by their two coordinate differences.

Suppose $q\ge2$. Let $C_{il}$ be the homogeneous degree $q$ part of the vector of $[h_i,h_l]$, and put $D_i=t_i\cdot\nabla$. We have
$$
 C_{il}=-C_{li},\quad C_{34}=0,\quad \sum_l C_{il}=0,\quad
 C_{i3}=D_i U,\quad C_{i4}=D_i V ,
$$
where $U,V$ are the homogeneous degree $q+1$ parts of $u,v$, with a common sign chosen for the translation convention. The row sum follows by bracketing the product relation since translates agree to top degree. For every $r=0,1,2$ and offsets $j_a$ the norms of §2 yield
$$
 \sum_i D_{i+j_1}\cdots D_{i+j_r} C_{i,i+1}=0 .
$$
Indeed the leading terms of differences are directional derivatives up to a common sign, and the next lower central term has degree at most $q-r-1$. If $q=3$, either coordinate derivative gives a system for $q=2$, and at least one derivative preserves some nonzero coefficient.

For $q=2$ use as unknowns the coefficients of $U,V,C_{01}$ in this order, each in increasing degree of $x$. These determine the consecutive brackets by
$$
 (C_{01},\ C_{01}-D_1 U-D_1 V,\ D_2 U,\ 0,\ -D_0 V).
$$
They determine the remaining brackets as well by skew symmetry, the two derivative columns and the row sums. Taking offset lists
$$
 (),\ (0),\ (1),\ (2),\ (0,0),\ (0,1)
$$
in order and equating coefficients again in increasing degree of $x$ gives eleven equations. Their determinant is $2$ modulo five. Gaussian elimination with first available pivots gives three row exchanges and pivots $4,1,3,2,4,3,4,4,3,4,3$. The [checker](Nine.mjs) constructs the equations and verifies the determinant. Run `node research/burnside-star/disks/Nine.mjs` from the repository root.

Thus $q\le1$, finishing the regular case and the proof. The argument does not construct an ordinary trace above the bound.
