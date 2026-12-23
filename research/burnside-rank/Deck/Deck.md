# Free products with the whole based subgroup

Paper argument from the auditlift subagent and codex-2f29, using [marked HWW](../../burnside-5/notes/HWW.md), the coverage proofs in [Affine step](../AffineStep.md), [the radius-21 retraction](README.md) and [Mixed §1](../Mixed/README.md), and the [C++17 replay](Deck.inc). Use the same notation $D=C_5*C_5$, $J=\ker(D\to R)$, and $Q_n=\langle w^5:\ell_D(w)\le n\rangle$. Conjugating stems count. The following maps are **injective into $D$ itself**.

* At 22 let $F$ be free on the 16 letters $X_k$ with $0\le k<16$. Send $X_k$ to $H_k$ by $\iota:F\to J$. Let $K$ be the even-length subgroup. Then $Q_{22}*K\to D$ by inclusion and $\iota$ is injective. Here $K$ has rank 31 and includes all squares of the marked words.
* At 21 use the 144 letters $X_{k,t}$ of the radius-21 retraction, sent to $H_k^t$. Again take the even-length subgroup $K$. Then $Q_{21}*K\to D$ is injective and $K$ has rank 287.
* At 20 let $F$ be free on the 656 letters $X_{k,t}$ of Mixed §1, sent by $\iota$ to $H_k^t$. Let $T$ consist of the sixteen two-syllable words
$$
          a^{\pm2}b^j,\qquad b^{\pm1}a^i\qquad(i,j\ne0\bmod 5).
$$
Send $X_{k,t}$ to zero in $C_2$ if $t\in\sigma_k(T)$ and to one otherwise, where $\sigma_k$ is the associated marking. Let $K$ be the kernel. Then $Q_{20}*K\to D$ is injective. Here $K$ has rank 1311, including the free factor on the 256 individual zero-tagged letters.

At 22 a [second reading on the odd sheet](Odd.md) extends the rank-31 factor by 640 more generators.

The rank counts use the index-two Schreier formula. These are simultaneous lower bounds. No claim of optimal rank is intended. Subgroups of a nonabelian free group already have unbounded finite ranks.

## Proof

Use the graph $X$ of points and centres over $R$. Give an incidence the label from Affine step at 22, the corrected reading of [§1](README.md#1-the-radius-21-retraction) at 21 or the first reading of Mixed at 20, from its point to its centre. Reverse traversal inverts the label and $b$-incidences have identity label. The based fundamental group is $J$. The inputs give $f:J\to F$ with $f\iota=1_{\mathrm{End}(F)}$ and $Q_n\le\ker f$.

In the regular cover for $\ker f$, a path multiplies its sheet on the right by the incidence label. The covering transformations act by left multiplication on sheets. Let $A$ be the finite connected union of all lifts at sheet 1 of the **reduced** paths for the defining fifths of $Q_n$. Each closes. Thus its fundamental group at the chosen base contains $Q_n$.

An incidence above $e$ is specified by the sheet of its point endpoint, even if traversed backwards. Let $S_e$ consist of its nonidentity point sheets attained by $A$. For any two different $k,l\in K$, each edge shared by $kA,lA$ projects to an incidence $e$ for which either

1. two distinct members of $S_e$ occur, or
2. some member of $S_e$ belongs to $K$.

Indeed the two sheets $u,v$ satisfy $ku=lv$, so $u\ne v$, and if one of them equals 1 then the other belongs to $K$.

The replay finds that every member of every $S_e$ is a single signed letter. Here are the edge counts, where multiple means $|S_e|\ge 2$ and flagged means either of the two conditions above.

| Radius | Candidate roots | Sum of sizes | Nonempty sets | Multiple | Flagged | Cycle rank on flagged edges |
|---|---:|---:|---:|---:|---:|---:|
| 22 | 6,144 | 29,088 | 28,416 | 672 | 672 | 0 |
| 21 | 26,336 | 147,424 | 147,424 | 0 | 0 | 0 |
| 20 | 27,584 | 166,112 | 166,112 | 0 | 13,376 | 0 |

The inverse image of a forest under a graph cover is a forest. Thus for any finite list of distinct $k\in K$, the maps from the integral first homologies of $kA$ into the homology of the cover are independent. In fact a relation among cycles would force each cycle to be supported on shared edges, where no nonzero cycle exists.

Transport each of these fundamental groups to the base by the lift of $\iota(k)$. This lift ends at the base point on sheet $k$. The resulting homology maps are unchanged because the stems cancel. The natural map from the free product of these transported groups to $\ker f$ is injective. To see this, the domain is free of finite rank equal to the sum of the ranks. The image is a free group whose rank is at least this sum by independence on homology, and at most this sum by generation. A surjection between free groups of the same finite rank is an isomorphism by Hopficity. Consequently the subgroups $\iota(k)Q_n\iota(k)^{-1}$ are freely independent as $k$ varies, since any relation uses only finitely many of them.

Now apply $f$ to a putative reduced relation from $Q_n*K$. Its $K$-product must be 1. Moving these factors to the right leaves a product in the indicated conjugate subgroups. Successive indices differ by a nonidentity intervening $K$-factor, so that product cannot vanish if there is any $Q_n$-factor. This proves injectivity.

## Coverage and replay

From the repository root run

~~~sh
bash research/burnside-rank/Deck/Deck.sh "$PWD"
~~~

All three stages use the turn archives and their stated coverage. For the exhaustive replay commands see the [input checks](README.md#replay). At radius 22 all transforms and reflections of the archived roots are used up to inversion. At 21 the code includes the unshifted correction queries. At 20 the code reuses the candidate construction and six corrections of Mixed. Every reduced fifth having a marked mixed turn is covered, as in those proofs. Every other reduced fifth remains on point sheet 1, since the base is unmarked and each internal point of a reduced spelling is a mixed turn. Inversion retraces the same lifted edges because the path closes. The code counts nonidentity point sheets at both ends of each syllable and identifies its two underlying incidences by their points and colour. For the forest test a centre is represented by the lexicographically least of its five neighbours together with its colour. Successive union of components checks that no flagged edge closes a cycle.

At 20 one can instead give every letter odd parity, since then no edge is flagged. At both 20 and 21 the code sometimes follows candidate roots that never leave point sheet 1. This cannot affect the flagged edges.

## Ordinary stakes

One example among the 256 at radius 20 is any two $H^{a^2 b^j},H^{a^2 b^k}$ for distinct nonzero $j,k$. In the ordinary group these generate an infinite group iff $B$ is infinite. Indeed otherwise, assuming $B$ infinite, conjugate back and apply [adjacent ascent](../../burnside-5/Burnside5/Core/Single.lean) to obtain a finite partnership of $H$ with $a^2 b^{k-j} a^{-2}$. The finite partners form a subgroup, hence include $a^2 b a^{-2}$. Simultaneous inversion fixes $H$ in $B$ and gives $a^{-2}b a^2$ as well. These are adjacent for the generating pair $a^2 b a^{-2},a^4$. The [two-pair theorem](../../burnside-factors/FinitePartners.md) makes $H$ an FC element, contrary to [Matching](../Matching.md). At 21 the squares of the recentered mixed pairs in [the retraction](README.md) belong to $K$. Squaring leaves their generated subgroups unchanged in $B$ because cubing recovers the original elements. The free product conclusion itself concerns the based finite stage. It cannot extend to a quotient imposing all of $J^5$.

## Why parity helps at 22

For each signed sheet $x=X_k^{\pm1}$, the projected edges visited both on $x$ and on sheet 1 already have cycle rank six using only the 6,144 candidates. The counts for negative and positive letters are 298 and 260 at $0\le k<8$, or 264 and 294 at $8\le k<16$. Two such occurrences give the same edge of $A$ and $xA$ at point sheet $x$. The replay also computes the cycle rank on the lifted overlap by separating incidences at a given centre according to their labels. Indeed at a fixed point sheet $x$, two such incidences meet above that centre exactly when their labels agree. This still gives rank six. Thus $A$ and $xA$ have dependent homology in the cover, and this particular proof fails if any individual letter is added. No dependence in the actual based subgroup is inferred.
