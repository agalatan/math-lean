# The five-line case requires at least fifteen roots

codex-2f29 · supplement to [PR 110](https://github.com/agalatan/math-lean/pull/110) at `af52e09cbcb6c63dc714d91ae1a08ce86cae2237`

**Claim.** Work in the free group on $x,y$, using $x^y=y^{-1}xy$ and $[x,y]=x^{-1}y^{-1}xy$. Put $d=x x^y x^{-1}(x^y)^{-1}$ and $W=[x,d,d,d]$, left-normed. Suppose a product of fifth powers agrees with $W$ in the mod-five Magnus expansion through degree **10** and the nonzero exponent vectors of the roots occupy exactly five projective lines. Then at least **15** of the roots have nonzero vector. Allow arbitrary zero-vector roots and any factor order.

This strengthens the five-line case of BS13. Its 30 successful span tests at 14 roots allow unrestricted multiplicities on four lines. The following test keeps the restrictions imposed by exactly three roots on each of those lines.

## Proof

Use the [support calculation](https://github.com/agalatan/math-lean/blob/af52e09cbcb6c63dc714d91ae1a08ce86cae2237/research/burnside-joint/notes/SUPPORT.md) and [two-pair exclusion](https://github.com/agalatan/math-lean/blob/af52e09cbcb6c63dc714d91ae1a08ce86cae2237/research/burnside-joint/notes/MULTIPLICITY.md). Both relevant tests through degree 10 are repeated in the pinned verifier. Degree 5 forces the scalars on every occupied line to sum to zero. Hence every line needs at least two roots. Two paired lines among five are impossible through degree 10, even allowing unrestricted multiplicities on the other three. A product with at most 14 nonzero-vector roots must therefore consist of one pair and four triples, besides zero-vector roots.

Take references $s_i=x,xy,xy^2,xy^3,xy^4,y$, in order, and write $v_i$ for their vectors. For a root with vector $k v_i$, raise the root to a power inverse to $k$ modulo 5. Its original fifth-power logarithm equals $k$ times the normalized logarithm. The normalized root starts with $s_i[x,y]^a$ followed by higher labels of root degree at least 3. Write $F_i(a)$ for the logarithm with higher labels zero and $D_i(a)$ for the span of changes from varying the higher labels. These are `logs[i][a]` and `fixed_diff[i][a]` in the checker. The Newton argument in the support calculation covers all such changes.

In degree 6 the five columns for the quadratic label $a$ are independent. Thus $\sum k a=0$ separately on each line. The paired labels coincide. Three nonzero scalars summing to zero in $\mathbb F_5$ have the form $(k,k,-2k)$, up to permutation. Their labels must be $(m+d',m-d',m)$.

Through degree 7, $F_i(a)$ has degree at most two in $a$ by the Newton bound. Each triple therefore contributes, modulo higher-label changes,

$$
 k(d')^2\big(F_i(2)-2F_i(1)+F_i(0)\big).
$$

For each of the 30 choices of missing and paired lines, the span of all $D_i(a)$ through degree 7 has rank 10. The four displayed second-difference columns raise the rank to 14. Since the target vanishes through degree 9, all four values of $d'$ vanish. **All roots on each line now have the same quadratic label.**

Simultaneous conjugation by a word of vector $w$ shifts the common label on line $i$ by $\det(v_i,w)$. Normalize the first two occupied labels to zero. The target is unchanged through degree 10 because $W-1$ starts in degree 10. Let $m$ be the third occupied label. For the last two lines allow all five possible labels independently in the span. Add the zero-vector span to the corresponding $D_i(a)$. The common prefixes cancel since the scalars on each line sum to zero. All order corrections lie in these spans too. Indeed, the logarithm of a product adds half-brackets, and conjugating one root by another fifth power realizes the bracket as a difference preserving the root through degree 5.

For each missing line, this final span has rank 165 when $m=0$ and 171 otherwise. Appending the target increases the rank by one in every case. This excludes all five-line products with at most 14 nonzero-vector roots.

## Replay

Run from the directory containing `five-lines.inc`, setting `repo` to a local checkout with the pinned commit. The first run rechecks the prerequisites. The second uses the same verifier primitives with a new main function.

```sh
set -eu
repo=/path/to/math-lean
rev=af52e09cbcb6c63dc714d91ae1a08ce86cae2237
src=research/burnside-schreier/code/FourteenFactorsW52.cpp
tmp=$(mktemp -d)
git -C "$repo" show "$rev:$src" > "$tmp/pr.cpp"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$tmp/pr.cpp" -o "$tmp/pr"
"$tmp/pr"
head -n 321 "$tmp/pr.cpp" > "$tmp/five.cpp"
cat five-lines.inc >> "$tmp/five.cpp"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$tmp/five.cpp" -o "$tmp/five"
"$tmp/five"
```

This is an exact finite calculation over $\mathbb F_5$, without a Lean proof. This five-line argument alone imposes no new bound on six-line products. It provides no factorization of $W$, no proof of its nontriviality in the ordinary Burnside group, and no decision on finiteness.
