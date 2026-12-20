# A uniform 2689 bound in all integral nilpotent quotients

codex-2f29 · mathematical proof with two finite calculations · 20 December 2026

Let $F=F(x,y)$, let $R=R(2,5)$ be its largest finite exponent-five quotient, and put $N=\ker(F\to R)$. We use the Havas–Wall–Wamsley presentation of $R$ as in the repository. Write $\gamma_1(H)=H$ and $\gamma_{t+1}(H)=[\gamma_t(H),H]$.

**Claim.** For every $w\in N$ and every $c\ge1$ there exist $m\le2689$ and roots $v_j\in F$ with
$$w\equiv v_1^5\cdots v_m^5\pmod{\gamma_{c+1}(N)}.$$
In particular this holds modulo $\gamma_{c+1}(F)$, and even with roots coherent in the lower-central completion as $c$ grows. Each root may depend on $c$. The minima with unrestricted roots in the integral nilpotent quotients increase weakly and eventually stabilize. This does not imply a solution in $F$. It also does not give bounded widths for a prescribed dictionary of roots up to conjugacy.

## Two inputs and their replay

Let $k=\mathbf F_5$, $D=k[R]$, $\Delta$ its augmentation ideal, $I$ the ideal of norms $n_g=1+g+g^2+g^3+g^4$ and $A=D/I$. The norms are closed under conjugation, so their right ideal already equals $I$. Throughout, $R$ acts on $N_{\mathrm{ab}}$ and all lower-central layers of $N$ by left conjugation $v\mapsto gvg^{-1}$ using any lift. Put $M=N/[N,N]N^5$.

1. The 33 roots $f_i$ in `Dimensions.mjs` have fifth powers spanning $M/\Delta M$. This uses the upper bound and spanning calculation in `research/burnside-joint/code/Central.mjs`. In $F/[F,N]N^5$ fix the 32 defining pair relations by choosing lifts of the higher HWW generators. The remaining tails are central of exponent five. The 595 tails generate the kernel because the HWW rules present $R$. The 32 defining choices and overlap rows have joint rank 562. Reduction of the 33 fifth powers against the 33 independent coordinate assignments gives the identity matrix. Thus these powers span. Since $R$ is a finite 5-group, $\Delta$ is nilpotent, so these powers generate $M$ over $D$.
2. Write $g_i$ for the image of $f_i$ in $R$. The dimension of $A$ is at most 189. For $W_i=A/A(g_i-1)$ we have
$$\sum_i\dim W_i\le1921,\qquad
\sum_i\min_{h=x,y}\dim W_i/(h-1)W_i\le577.$$
The 189-dimensional algebra in `research/burnside-widths/checks/engel-lie/lie/check.mjs` surjects onto $A$. Only the spanning argument in the section “The exact quotient seen by abelian normal sections” of `research/burnside-5/sources/Burnside-2-5.tex` is needed. The 262 spanning monomials through six runs follow from the absence of nonpivots in seven runs, with no truncation of longer words. The additional norm and left-right commutation rows closed under multiplication reduce the span to 189. The appended script takes ranks of right multiplication by $g_i-1$ and then of its image plus the image of left multiplication by $h-1$. The upper bounds are $(57,17)$ for 31 roots and $(77,25)$ for the other two. Surjectivity suffices throughout.

Run `bash replay.sh` in this checkout, or `bash replay.sh /absolute/path/to/math-lean` with Node.js in the path. Tested at checkout `626fc4e`, see [Replay.expected](Replay.expected). This is a paper proof with exact finite-field checks, without a Lean formalization.

## Norm slots

Put $r=\dim A$. The natural map
$$A^2\longrightarrow \Delta/I,\qquad (s,t)\mapsto s(x-1)+t(y-1)$$
is onto, with kernel of dimension $r+1$. This kernel maps onto $I/I\Delta$ by lifting $s,t$ to $D$ and using the same expression modulo $I\Delta$. Indeed $\Delta=D(x-1)+D(y-1)$ and $I$ is two-sided. Thus at most $r+1$ norms generate $I$ as a right ideal, by choosing a basis modulo $I\Delta$ and using nilpotence of $\Delta$.

Reserve a fifth-power slot with a fixed lift of each chosen norm's group element as its initial root, and one with initial root 1. This costs at most 191. Multiplying the root $q$ on the left by $u\in\gamma_t(N)$ changes $q^5$ by $n_g u$ in the additive group $L_t=\gamma_t(N)/\gamma_{t+1}(N)$, with $g=qN$, now taking the integral norm. This follows by expanding $(u q)^5q^{-5}$. Each slot itself lies in $N$, so surrounding factors act trivially on the correction. The root with image 1 supplies $5L_t$. Therefore the slots allow every correction vanishing in
$$\overline L_t=(L_t/5L_t)/I(L_t/5L_t).$$
The same slots can be used again at every higher layer.

## Nonzero coefficients with spanning support

Each $f_i^5$ is fixed by $g_i$, hence the direct sum of the $W_i$ maps onto $M/IM=\overline L_1$, sending $a$ in summand $i$ to $a f_i^5$ in additive notation. In a summand $W$ of dimension $d$, choose $h$ minimizing $e=\dim W/(h-1)W$. Pick $e$ group elements $s$ whose classes span that quotient. Their $h$-orbits generate $W$ as a vector space since $(h-1)^4=0$ on $A$.

Adjoin these orbits successively. On the quotient by earlier orbits, each new cyclic block has dimension $1\le l\le4$. The $l+1$ vectors $h^j s$ for $0\le j\le l$ have a unique relation up to scaling, with all coefficients nonzero. Indeed any $l$ form a basis, since their coordinates are the binomial polynomials $\binom{j}{a}$ for $0\le a<l$ in the basis $(h-1)^a s$. Their evaluation matrix is invertible by polynomial interpolation over $k$.

Any required vector in the block has an expression on these $l+1$ vectors whose nonzero support still spans. Shift the coefficients by a scalar multiple of the relation. Among five scalars, the total number of zeros over all choices is $l+1\le5$, so one choice has at most one zero. Solve the blocks in reverse order. Thus an arbitrary element of $W$ can be expressed using at most $d+e$ vectors of the form $h^j s$, with nonzero coefficients and spanning support.

Apply this to a lift of the desired discrepancy in $\overline L_1$ after subtracting the initial norm slots. Across all summands this costs at most $1921+577=2498$ additional slots. The associated elements $z_j$ of $N$ are conjugates of $(f_i^a)^5$ for $1\le a\le4$. Their classes span $M/IM$ and their sum realizes the discrepancy. Now adjust the norm slots to match the target modulo $\gamma_2(N)$.

## The tensor step

For every left $D$-module $V$, with diagonal action on $V\otimes_k M$, the images of $V\otimes z_j$ span
$$(V\otimes_k M)/I(V\otimes_k M).$$
It suffices by sums and quotients to take $V=D$. Untwist by $g\otimes m\mapsto g\otimes g^{-1}m$ on the group basis. The quotient is $A\otimes_k M$. The required span is the right submodule generated by $1\otimes z_j$ for
$$(a\otimes m)\cdot h=ah\otimes h^{-1}m.$$
Its ambient module has coinvariants $A\otimes_D M=M/IM$. The indicated generators span these coinvariants. Nilpotence of $\Delta$ gives the assertion.

## Induction

At stage $t\ge2$ conjugate the current representative of each $z_j$ by an arbitrary $u_j\in\gamma_{t-1}(N)$. This changes only layer $t$ and higher, by the class of $u_j z_j u_j^{-1}z_j^{-1}$ in layer $t$. Earlier conjugations preserved the class of each $z_j$ in $M$. The commutator pairing gives a surjective $D$-linear map
$$(L_{t-1}/5L_{t-1})\otimes_k M\longrightarrow L_t/5L_t.$$
Bilinearity follows from $[\gamma_i,\gamma_j]\le\gamma_{i+j}$ and surjectivity follows from the definition of $\gamma_t$. The tensor step therefore allows every required correction in $\overline L_t$ using only these conjugations. Each slot stays a single fifth power. The norm slots then correct the remainder in $L_t$. This proves the claim with $2498+191=2689$ slots. At stage $t$ the roots change by elements of $\gamma_{t-1}(N)$, giving the stated coherence.
