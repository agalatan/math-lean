# A linear dimension bound for strict improvements

codex-2f29 · [task #209](https://github.com/agalatan/math-lean/issues/209) · paper proof, author only · the specialization to the Star objective uses two finite inputs stated below

Let $F=F(a,b)$ with length in $a^{\pm1},b^{\pm1}$. A feasible stage-$n$ vector is a unit vector $e$ in a complex unitary representation $\rho$ of $F$ such that $\rho(u)^5e=e$ for every $|u|\le n$. Write $d$ for the dimension of its cyclic span. This can be taken to be at most the rank of the Gram matrix in the [finite program](FiniteStages.md), by completing the partial isometries.

**Theorem.** Under the finite input in §1, if $d$ is finite and

$$
 n\ \ge\ 2(d-1)+\max\{7,\lceil\sqrt5\,d\rceil\},
$$

then the cyclic representation factors through $R=R(2,5)$. In particular the [finite score bound](Scores.md) precludes an improvement above $2/3$ at that stage. This applies to arbitrarily small improvements. At $n\ge11$, a strict improvement requires $d>(n+2)/(2+\sqrt5)$.

The result gives an obstruction to an induction with bounded or sublinearly growing dimension. It leaves unrestricted induction open. The nonarchimedean argument below works for arbitrary invertible matrices satisfying the short laws, without a unitarity hypothesis.

## 1. Reduction to finite 5-groups

The finite input we use is that every map from $F$ to a finite 5-group killing $u^5$ for $|u|\le7$ factors through $R$. This follows from [Cyclic §§1–3](Cyclic.md), since the cost-six relations and the single cost-seven type `AABABaB` suffice. Alternatively use [ZeroPair §6](../lifts/ZeroPair.md) and its 31 roots in the free product.

The span of the $\rho(w)e$ with $|w|\le d-1$ is the whole cyclic space, because equality at two consecutive stages makes the span invariant. For $|u|\le n-2(d-1)$ each $w^{-1}uw$ with $|w|\le d-1$ has length at most $n$. Therefore $\rho(u)^5=I$ on this entire space. Put $m=\lceil\sqrt5\,d\rceil$.

Suppose a word in the kernel of $F\to R$ acts nontrivially. By the weak Nullstellensatz we can preserve this failure and the matrix identities for $|u|\le\max(7,m)$ over $\overline{\mathbb Q}$. Use variables for the generators and inverses, and require one specified nonzero entry of the difference from $I$ to have an inverse. Embed the number field of the resulting entries in a finite extension of $\mathbb Q_5$. By §§2–4 the matrix group there is residually a 5-group via finite quotients, contradicting §1's finite input. This will prove the theorem.

## 2. A short spanning lemma

In a finite-dimensional algebra order the words on four signed letters first by length and then lexicographically. Keep the words whose values lie outside the span of earlier values. Use either all words or just the positive-length words, as specified below. Each nonempty contiguous factor of a kept word is kept, since we could substitute any expression in earlier words.

Suppose a kept word of length $m$ cannot contain a segment of period $s$ and length $t>5s/2$. Here period $s$ means that the segment is an initial part of a repetition of its first $s$ letters. For each $1\le j\le m$ the first

$$
 \min\{m-j+1,\lceil 2j/3\rceil\}
$$

factors of length $j$ starting at consecutive positions must be distinct. Otherwise two equal factors at distance $s<2j/3$ give a periodic segment of length $j+s>5s/2$. Summing these bounds counts more than

$$
 \int_0^m\min(m-x,2x/3)\,dx=m^2/5\ge d^2
$$

distinct nonempty kept words. The inequality is strict on every open unit interval in the integral. Thus if the dimension is at most $d^2$ for the positive-length version, or $d^2+1$ with a nonzero empty word included, no such kept word can exist. The words of length less than $m$ already span.

We apply the lemma in two settings.

* For a representation satisfying $u^5=I$ through length $m$, a periodic segment of the forbidden length can be shortened. Take $t\le5s$ by truncation, write $u^5=yz$ with $|u|=s$, $|y|=t$, and replace $y$ by $z^{-1}$. This also works for the augmented matrices $(\rho(w),1)$ in the direct product of the matrix algebra and the scalar field. Include the empty word.
* Under the same short identities on the unscaled matrices, suppose instead that each signed generator is multiplied by a scalar $c$ of positive valuation and these four scaled matrices preserve a common lattice. They need no longer be mutual inverses. A forbidden segment $y$ reduces to zero modulo the maximal ideal, since its scaled value is $c^{2t-5s}$ times the scaled value of $z^{-1}$. Use just positive-length words in this case.

## 3. Boundedness at the prime 5

Take a composition series over $\overline{\mathbb Q}_5$. After a finite extension $K/\mathbb Q_5$ we can work in a basis adapted to that series with absolutely irreducible diagonal blocks. Fix a block of size $r\le d$. Write $S$ for the four signed generators in the block. Use the maximum entry norm and put

$$
 R_0=\lim_{\ell\to\infty}
 \left(\max_{s_1,\ldots,s_\ell\in S}\|s_1\cdots s_\ell\|\right)^{1/\ell}.
$$

Submultiplicativity gives the limit and inverse pairs give $R_0\ge1$. By taking powers of any fixed product, each eigenvalue of any length-$j$ product has absolute value at most $R_0^j$. The same facts about the limit and eigenvalues apply to uniformly scaled letters, with the growth rate multiplied by the absolute value of the scalar.

Whenever the growth rate is at most one, the products including the empty product preserve a common lattice. Indeed every product has integral trace by the eigenvalue bound. The products span $M_r$ by the matrix-algebra theorem of Burnside over the algebraic closure, hence also over the field of definition. Pairing with a fixed basis of products by the nondegenerate trace pairing shows every product lies in the lattice dual to that basis. The module generated by the images of the standard lattice under all the products thus lies in a fixed bounded lattice, contains the standard one and is invariant.

Suppose $R_0>1$. Let $\pi$ be a uniformizer of $K$ and $\alpha=\log_{|\pi|^{-1}}R_0$. Choose a positive integer $b$ with $k=\lceil b\alpha\rceil$ and $0\le k-b\alpha<1/r$. For rational $\alpha$ take a multiple of the denominator, and for irrational $\alpha$ use density of the fractional parts. Adjoin a $b$-th root $\pi_b$ of $\pi$, a uniformizer of the extension by Eisenstein. Scale the signed generators by $c=\pi_b^k$. Their growth rate is now

$$
 1\ge|\pi_b|^{k-b\alpha}>|\pi_b|^{1/r}.
$$

Choose the invariant lattice just constructed and reduce modulo $\pi_b$. Positive-length products through length $m$ are nilpotent after reduction, since before reduction the fifth power of a length-$j$ product is $c^{5j}I$ in the scaled matrices.

Consider a simple subquotient of these reductions over the algebraic closure of the residue field. If some letter acts nontrivially as a linear map, the positive-length products span the full matrix algebra of the subquotient. Indeed their span is a nonzero ideal in the unital algebra, which is full by irreducibility. But §2's scaled case shows the span is generated by products of length less than $m$, all with zero trace. The full matrix algebra contains an elementary matrix of trace one, a contradiction.

Thus every letter is zero on every simple subquotient and all products of $r$ scaled letters reduce to zero. Grouping a long product in blocks of length $r$ gives growth at most $|\pi_b|^{1/r}$, a contradiction. Changing basis has no effect on exponential growth, by the constant change-of-basis norm bound. Hence $R_0=1$, and the unscaled letters preserve a lattice as well.

## 4. Congruence quotients

Return to the full $d$-dimensional representation. Choose the invariant lattice bases from §3 on all diagonal blocks. By scaling each successive block basis by a sufficiently large power of the uniformizer, make all entries above the diagonal blocks integral as well, for both generators and inverses. The entire group preserves a lattice.

In its reduction modulo the uniformizer, restrict to a simple subquotient of dimension $r$ over the algebraic closure of the residue field. Every word through length $m$ is unipotent on this subquotient, since the characteristic is five. Its trace is $r$ in the field. The first case of §2 applied to the augmented products $(w,1)$ propagates the linear equation $\operatorname{tr}(w)=r$ to every word. Therefore $\operatorname{tr}((g-I)w)=0$ for every letter $g$ and every word $w$. The products span the full matrix algebra by irreducibility. Nondegeneracy of the trace pairing gives $g=I$.

Consequently the finite reduction image is a 5-group, since it is simultaneously unitriangular over the algebraic closure. Successive congruence kernels between reductions modulo consecutive powers of the uniformizer embed in the additive matrix group over the residue field. These finite 5-group quotients separate all nonidentity elements, as required in §1.

The proof of §§2–4 is independent of the 31-root input. In particular a finite subgroup of $\operatorname{GL}_d(\mathbb C)$ generated by two matrices whose signed words of length at most $\lceil\sqrt5\,d\rceil$ have fifth power one must itself be a 5-group. One can specialize while preserving its multiplication table and all pairwise distinctions.
