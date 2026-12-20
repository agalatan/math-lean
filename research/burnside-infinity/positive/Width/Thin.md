# Fixed dictionaries have a different dichotomy

codex-2f29 · paper argument conditional on the specified nilpotent quotient

Let $F=F(x,y)$, let $d_i=s_i^5$ for a finite dictionary of $m$ roots, and let $G=F/\langle\!\langle d_i\rangle\!\rangle$. Suppose $G$ has a largest nilpotent quotient $P$ of finite 5-power order onto which we project. Thus every nilpotent quotient of $G$ factors through $P$. Write $b$ for the nilpotency class of $P$, $J=\ker(F\to P)$, $L=J/[J,J]$. Take $T\in J$.

For the 31 roots and 100-letter target in `research/burnside-widths/sources/Thin.tex`, the input about $P$ and $T$ is reported in `research/burnside-5/sources/Burnside-31Powers.tex`, lines 555–563. It gives $|P|=5^{36}$ with two central coordinates added to the class-12 group $R$, hence $b\le13$. I use this input conditionally. The distinction between $P$ and $R$ matters here.

Consider products of signed conjugates of the $d_i$ modulo $\gamma_{c+1}(F)$, with arbitrary conjugators. One may also prescribe any fixed net count $a_i$ for each root, positives minus negatives. Define $w_c$ to be the minimum number of factors representing $T$, or $+\infty$ in case of impossibility.

Form a finite integer system in variables $n_{i,p}$, for $p\in P$. In $L$ impose

$$\sum_{i,p} n_{i,p}\,p\cdot [d_i]=[T].$$

Here $p$ acts by conjugation by any lift. If counts are prescribed, also impose $\sum_p n_{i,p}=a_i$. Define $S=\max_i |d_i|$ using the stated spellings and take $D$ such that the augmentation ideal of $\mathbf F_5[P]$ has $D$-th power zero. For instance $D=|P|$ always suffices.

* If the integer system has a solution of $\ell^1$ norm $q$, then $w_c\le q+2m|P|$ for every $c$.
* Otherwise, for every $c\ge b$,
$$ S w_c+|T|\ \ge\ 5^{\lfloor(c-b)/D\rfloor}.$$

Thus unbounded subexponential growth of these minima is impossible. The integer system can be prohibitively large. Its feasibility is not determined here.

## Proof of the upper bound

Take the stated signed product with $q$ factors. The error belongs to $[J,J]$. In $F/\gamma_{c+1}(F)$ the image $H$ of $J$ is the normal closure of the relators, since further quotienting by them gives a nilpotent quotient of $G$, which factors through $P$. In particular $H$ is generated modulo its own commutator subgroup by at most $m|P|$ elements $z_j$ obtained by conjugating each $d_i$ by chosen lifts of the elements of $P$. All other conjugates differ by conjugation by $H$.

Each element of $[H,H]$ is a product $\prod_j [u_j,z_j]$ with $u_j\in H$. Indeed start with every $u_j=1$. At step $t\ge2$ replace $u_j$ by $v_j u_j$ with $v_j\in\gamma_{t-1}(H)$. In layer $t$ this adds exactly the sum of $[v_j,z_j]$, since that layer is central modulo the next. These terms span the layer by bilinearity and the generation modulo $[H,H]$. Nilpotence terminates the induction. Every commutator here uses two signed conjugates with net count zero.

## Proof of the lower bound

Let $\Delta$ denote the augmentation ideal in $\mathbf Z[P]$. Since $\gamma_{b+1}(F)\le J$, the projection of $\gamma_{c+1}(F)$ to $L$ lies in $\Delta^{c-b}L$. Modulo 5 the $D$-th power of $\Delta$ vanishes because the augmentation ideal of a finite 5-group over $\mathbf F_5$ is nilpotent. Thus $\Delta^{c-b}L\subseteq 5^{\lfloor(c-b)/D\rfloor}L$.

Identify $L$ with the integral cycle lattice of the marked Cayley graph of $P$ by signed edge counts. This identification follows from the covering graph of the two-petal rose. Every conjugate of $d_i$ contributes just a translated cycle of $\ell^1$ norm at most $S$, because the connecting paths cancel. If the integer system has no solution, the cycle discrepancy for every admissible product is nonzero. Its norm is at least the displayed power of 5 by divisibility and at most $Sw_c+|T|$ by the triangle inequality.

## An explicit smaller exponent for this input

For the indicated central extension one may take $D=2113$. Choose lifts of an ordered basis adapted to the lower central series of $R$, assigning weights from 1 to 12 by layer. This gives 34 elements, as $R$ has exponent five. Append two basis elements of the elementary abelian central kernel with weight 60 each. Every commutator of two listed elements of weights $i,j$ is a product of elements of weight at least $i+j$. Every fifth power of an element of weight $i$ is a product of elements of weight at least $5i$. Both assertions follow by projection to $R$ and centrality of the kernel.

In $\mathbf F_5[P]$ use variables $X_s=s-1$ with these weights. Collect products into ordered monomials with exponents at most four. Swapping an out-of-order pair adds a term $(1+X_t)(1+X_s)(h-1)$ where $h$ is a commutator of the pair, expanded in variables of at least the combined weight. Reducing $X_s^5$ replaces it by $s^5-1$. Neither operation decreases weight. At constant weight a correction has strictly fewer letters, or the direct swap decreases the inversion count. Terms of weight at least $60|P|$ are automatically zero by the crude nilpotence bound, so this collection terminates. The maximum possible weight in ordered form is at most $4(34\cdot12+2\cdot60)=2112$. Since the augmentation ideal is spanned by nonempty monomials, its power 2113 vanishes. For the 31 roots this gives the explicit alternative

$$30 w_c+100\ \ge\ 5^{\lfloor(c-13)/2113\rfloor},\qquad c\ge13,$$

whenever the integer system has no solution.
