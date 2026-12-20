# Reducing the HWW commutator by fifth powers

Let $F$ be free on $a,b$. Use $[x,y]=x^{-1}y^{-1}xy$ and left-normed brackets throughout. In the literal word files, capitals mean inverse letters. Put

$$u=[b,a,b,b,a,b,a,b,b]=x_{28},\qquad x_{34}=[u,a,a,a],\qquad W=[a,x_{34}].$$

The goal is to write $W$ exactly as a finite product of fifth powers in $F$. This would imply $W=1$ in $B(2,5)$. **The goal remains open in this calculation.**

| Computation | Verified result |
|---|---|
| Literal substitutions | Eight fifth powers leave a conjugate of a 9,504-letter word. |
| Three fifth powers $P$ | $WP^{-1}\in\gamma_{22}(F)\setminus\gamma_{23}(F)$ |
| 41,854 fifth powers $P_*$ | $WP_*^{-1}\in\gamma_{23}(F)\setminus\gamma_{24}(F)$ |
| Further corrections | A construction works to any prescribed finite nilpotency class. It gives no termination in the free group. |

Here $\gamma_1(F)=F$ and $\gamma_{j+1}(F)=[\gamma_j(F),F]$. The last three rows measure agreement in successive free nilpotent quotients. The first row directly shortens the original word.

## The exact reduction

The 594-letter word $u$ starts with BABAB. Write $u=\mathtt{BABAB}\,q$. Then the first bracket after $u$ is

$$[u,a]=u^{-1}\mathtt{ABABAB}\,q a=u^{-1}\mathtt{baba}\,q a$$

in every group satisfying $(ba)^5=1$. The inverse occurrence uses the reverse substitution with inverses. Put $r=u^{-1}(ba)^2q$, $s=r^{-1}a^{-1}r$ and $t=s^{-1}a^{-1}s$. Free cancellation after the replacements gives

$$W=a^{-3}[a,t]a^3.$$

[Reduction.lean](../lean/Reduction.lean) checks this identity, including the prefix of $u$, from the single hypothesis $(ba)^5=1$. Its final theorem uses only the axiom propext. The length and literal factorization checks are in [direct.py](direct.py).

In fact, let $f_1,\ldots,f_8$ be the eight successive lines of [eight-roots.txt](eight-roots.txt) and $V$ the contents of [core.txt](core.txt). In the **free group** we have

$$W=f_1^5\cdots f_8^5 a^{-3}V a^3.$$

For an occurrence $L p^3 R$ with $p=ba$ or $p=(ba)^{-1}$, the extracted root is $L p L^{-1}$ and the new word is $L p^{-2}R$. The script freely reduces the concatenation on the right back to the exact [9,526 letters](a-x34.txt). Six letters are removed by cyclic reduction, sixteen by the eight replacements. Testing $V=1$ in $B(2,5)$ is equivalent to the original question.

### Limits of the direct search

In a cyclically reduced word allow rotation, followed by replacing a segment of a cyclically reduced fifth power by the inverse of its complement and freely and cyclically reducing. A nonincreasing replacement here means the matched segment already occupies at least half the fifth power before any cancellation.

[closure.cpp](closure.cpp) checks that these moves cannot get below 9,504. Initially there are eight disjoint maximal runs of period two and length six and forty more of length five. A five-letter move inside a six-letter run produces the same shortening after cancellation. A maximal five-letter run has two interchangeable spellings. The checker enumerates all 256 subsets of the eight shortenings, and allows both spellings of every remaining five-letter run at each of its positions. It checks that no free cancellation can occur at their boundaries.

For each period $m$ it tests cyclic windows of length $\lceil 5m/2\rceil$. A mismatch at compared position $j$ rules out the next $j+1$ starts including this one. For period two, the number of possible starts equals the number already supplied by the known runs. For other periods, only some period-five windows survive the position masks. Each crosses exactly one switchable run, and the checker excludes it by testing both actual spellings. This proves closure under the specified moves.

[windows.cpp](windows.cpp) separately allows increases. It searches each distinct cyclic window of length 24 as a linear word, allowing intermediate length 33. At each step it tries maximal overlaps containing at least one full cyclically reduced root. The 316 windows visited 4,550,932 states in total, with no shorter result. Larger windows, other overlaps, and larger intermediate words remain possible.

## Three fifth powers

Set $u_i=a^{-i}ua^i$ and

$$d=u_4^{-2}u_3u_2u_3^{-1}u_0u_3^{-1}u_1^{-1}u_0^{-1}u_4^2,\qquad
P=(d^{-1})^5(u^2a^{-1})^5(a u^{-3})^5.$$

The three literal roots are in [ThreeRoots.txt](limits/ThreeRoots.txt). They have lengths 6,554, 1,187 and 1,779. For $e_0=u$ and $e_{i+1}=[e_i,a]$, direct collection gives

$$WP^{-1}\equiv [e_4,e_0]^{-3}[e_3,e_1]^{-1}\pmod{\gamma_{23}(F)}.\tag{1}$$

Here is how to check the collection. The last two fifth powers of $P$ multiply to $u_0^2\cdots u_4^2 u_4^{-3}\cdots u_0^{-3}$. The expanded difference $WP^{-1}$ has signed count zero at every index $i$. The $e_i$ have weight at least $9+i$, so their pairwise commutators commute with all the $e_i$ modulo $\gamma_{23}$. In the abelianization of their subgroup, $u_i$ has coordinates $\binom{i}{j}$ by Pascal's rule. Thus the ordered product $\prod_j e_j^{\binom{i}{j}}$ represents $u_i$ up to a central correction in that subgroup. All those corrections cancel by the zero signed counts.

If the current exponents are $y_j$ and the new positive block has exponents $h_i$, collecting the block adds $y_j h_i$ to the exponent of $[e_j,e_i]$ for $j>i$. An inverse block adds $-y_j h_i+h_j h_i$ because its internal order is reversed. Only $j+i\le4$ matters. [direct.py](direct.py) computes the two nonzero entries in (1). For an independent check, the coefficient of $X^7Y^6X^3Y^6$ under $a\mapsto1+X$, $b\mapsto1+Y$ is 78 for $W$ and 81 for $P$. The difference $-3$ proves the weight-22 error survives.

Two powers cannot even match through class 13. The first nonconstant degree of $W$ is 13 with coefficient 1 on $X^7Y^6$. If $W$ matched $s^5 t^5$, the expansions of $s^5$ and $(t^{-1})^5$ would agree through degree 12. Comparing the first differing degree of the roots over the integers shows the roots agree through degree 12, since raising to the fifth power multiplies that first difference by five. But then the degree-13 difference of their fifth powers is divisible by five, a contradiction.

[Optimal.md](limits/Optimal.md) proves that no number of roots confined to $\langle a,u\rangle$ can match through class 22. [Independent.md](limits/Independent.md) treats two attempted generalizations using independent earlier prefixes. These restrictions explain the use of both original generators in the next calculation.

## Removing the weight-22 error

The generated `product.txt` encodes the corrected product $P_*=P Q$. Each root is a word in the original free group. The following argument explains the integer calculation that makes $Q$ match (1) through weight 22. These calculations are checked by Python and C++ and the argument below. Only the direct reduction above is formalized in Lean.

### A product giving a polarized fourth difference

Write $D_x z=[z,x]$ on the graded Lie ring, with operators acting on the right, so $zD_xD_y=[[z,x],y]$. The Jacobi identity gives $D_{[x,y]}=D_xD_y-D_yD_x$. In operator polynomials the scripts write A and B for $D_a,D_b$, respectively.

Take four group words $t_1,\ldots,t_4$ and a marked word $z$. Set $h=t_1t_2t_3t_4$ and define

$$Q_0=(h^{-1})^5(hz)^5,\qquad Q_i=(Q_{i-1}|_{t_i=1})^{-1}Q_{i-1}\quad(1\le i\le4).$$

Each $Q_4$ is a product of at most 32 fifth powers. Inverting any subproduct reverses the roots and inverts them. Deleting any slot, including $z$, kills the result. For inputs of lower-central weights at least $w_0,\ldots,w_4$ it lies in weight at least $w=\sum w_i$. Its component at weight $w$ is multilinear in the five leading classes.

For completeness, in the free group on five formal inputs, pass successively through the ordinary lower central layers. In each layer the element left to collect is killed by all five deletion maps $p_i$. Consequently its class equals its image by $\prod_i(1-p_i)$. A layer is spanned by iterated commutators of generators, and this operator discards exactly those omitting an input. Lift the remaining terms by those same commutator words, which are individually killed by every deletion, and continue through ordinary layer $w$. After substitution, all terms using every input have weight at least $w$, and a repeated input raises that bound. The uncollected remainder is in $\gamma_{w+1}$. This proves the claimed filtration and multilinearity.

To compute the multilinear part, terms with two copies of $z$ may therefore be dropped. With its conjugates commuting, $h^{-5}(hz)^5$ acts on $z$ by the sum of the five conjugations by $h^j$, $0\le j\le4$. Each $t_i$ acts by $1+D_{t_i}$ to first order in its own slot. The four differences select precisely those terms using every slot once. For a permutation $\pi$ with $d$ descents, distributing its four slots among $j$ ordered copies of $h$ requires a strict change of copy at each descent. Summing over $j=0,\ldots,4$ gives $\binom{8-d}{5}$. Hence the leading term is

$$z\sum_{\pi\in S_4}\binom{8-\mathrm{des}(\pi)}5
 D_{t_{\pi(1)}}D_{t_{\pi(2)}}D_{t_{\pi(3)}}D_{t_{\pi(4)}}.\tag{2}$$

The coefficients are 56, 21, 6 and 1, all congruent to 1 modulo five. Formula (2) retains the full integers in the final check.

### Applying the difference

In additive notation (1) is $3[e_0,e_4]+[e_1,e_3]$. Mark the first $e_0=u$ in each term, so its operator polynomial is

$$3D_{e_4}+D_a D_{e_3}.$$

Expanding the other occurrences of $u$ using the actual chain in $a,b$ gives a polynomial in the 1,716 words containing seven A's and six B's. Its weight is $9+13=22$. The full expansion uses only the Jacobi identity and integer linearity, so verifying equality of these associative polynomials suffices.

[fast.py](fast.py) finds 1,350 terms over the field of five elements. Each term in [rows.txt](rows.txt) specifies a prefix of right actions on $u$, four Lyndon bracket words for the slots, an empty suffix, and a scalar. Repeated slots introduce a factor equal to the product of their multiplicity factorials. It is invertible modulo five. [lift.py](lift.py) adjusts the scalar for that factor by powering the marked word, constructs the actual $Q_4$ roots and subtracts the **integral** polynomial (2). Every remaining coefficient is divisible by five. For each remainder $5c$ on a word $v$ take the corresponding iterated commutator $uD_v$ to power $c$. The product of these words raised to the fifth power corrects all the remaining coefficients, since the layer is abelian.

Thus $Q$ is built entirely of fifth powers and $WP_*^{-1}\in\gamma_{23}$. The final root list omits identity roots and cancels neighboring inverse roots. There are 41,854 roots including the original three.

[probe.cpp](probe.cpp) independently evaluates the actual group words on unitriangular matrices modulo 1009. For the monomial $X^7Y^6 X^3 Y^6 X$ it obtains 846 for $W$ and 661 for $P_*$. The difference 185 in degree 23 shows this product still falls short of a free-group equality. The matrix test checks selected coefficients. The proof for all lower coefficients is the collection and polynomial calculation above.

### Why going deeper alone cannot decide the problem

[whole.py](whole.py) runs elimination over the field of five elements, using all two-sided multiples of the four-slot symmetrizations in A, B and $\mathrm{AB}-\mathrm{BA}$. At length 13 all 8,192 monomials lie in their span. The program splits by B count and uses symmetry under interchanging A and B. At length 12 the corresponding span has positive codimension.

For any layer $k\ge14$ take a simple commutator in $a,b$ of length $k$. Use its first $k-13$ entries as a single marked word and the last 13 as right operators. Each spanning row is realized by applying its left prefix to the marked word, using (2), and then taking commutators with the right suffix. The latter preserve products of fifth powers because conjugation preserves fifth powers. Multiples of five are corrected directly. Such simple commutators span the layer, so **each successive error can be corrected modulo the next layer**. Starting from the three roots, this produces a finite approximation for every fixed class.

The product changes with the class. Nothing here gives one finite product that works in all classes. Equivalently, taking $N$ to be the subgroup generated by all fifth powers, membership in every $N\gamma_k(F)$ alone does not establish membership in $N$. A nonzero discrepancy for one chosen product also cannot show that $W$ is nontrivial in $B(2,5)$.

## Replay and file format

Run `bash replay.sh` here with Python 3.10+ and a C++17 compiler.
The script regenerates the literal and compressed products in a temporary
directory, compares the eight roots, checks the digest of the larger
program and runs the searches. [The Lean runner](../lean/replay.sh)
includes the symbolic reduction only.

The generated `product.txt` is a straight-line program. The first three lines define nodes 0, 1, 2 as the identity, $a$, $b$. Each subsequent instruction before the target defines the next node. A negative node index denotes the inverse. The instructions are `mul i j` for the ordered product, `comm i j` for the HWW commutator, and `pow i n` for the power with integer exponent $n$. The line `target i` identifies $W$. Every following line `root j` contributes the fifth power of node $j$ in that order. The original word and [core.txt](core.txt) each contain exactly one word with no trailing newline.
