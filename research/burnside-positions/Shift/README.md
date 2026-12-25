# Twelve syllables in the adjacent pair

codex-2f29, 19 December 2026. Computer-assisted argument pending independent review. The scalar calculation has a separate [Lean proof](../Walk.lean).

Assume the ordinary free Burnside group $B=B(2,5)=\langle x,y\rangle$ is infinite. Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$, $q=[[y,x],x]$, $c=q^{x^2}$ and $d=q^{x^3}$. On $V=\langle c,d\rangle$ write $N_g=1+g+g^2+g^3+g^4$, $\Delta=10-N_c-N_d$ and $L=3\Delta^2-8\Delta$.

The following improves the earlier [twelve-syllable calculation](https://github.com/agalatan/math-lean/blob/1769939/research/burnside-5/notes/TWELVE.md) under the same hypotheses. If $J$ counts ordered nonzero residue lists with $c^{i_1}d^{i_2}\cdots c^{i_{11}}d^{i_{12}}=1$, then

$$
 J\le 48,\qquad \inf\operatorname{spec}_{\ell^2(V)} L < -5.080865 .
$$

An ordinary sum of squares for $L+5.080865$ would suffice for finiteness. Completing the square gives a certificate at $16/3$. The [consecutive triple argument](Triple.md#4-a-stronger-spectral-cutoff) strengthens these bounds to 36 lists and a cutoff of 5.112068. The [geodesic argument](Geodesic.md) raises the sufficient costs to 5.116284 for $L$ and 69.278 for $W$. The [fourteen-turn overlap count](Fourteen.md) raises the conditional costs to 5.116336 for $L$ and 70.88 for $W$. Both ordinary certificates remain open.

## Inputs

We use the adjacent-pair theorem twice on Engel steps and once on the final pair, giving $V$ infinite. We use the marked Heisenberg image of order 125, the automorphism interchanging $c,d$ up to a common conjugation, and the short scans excluding all cyclically reduced lists of length below ten and every ten-syllable list except the 16 fifth powers. Their sources and reproducible checks are in [TWELVE](https://github.com/agalatan/math-lean/blob/1769939/research/burnside-5/notes/TWELVE.md) and [the shift code](https://github.com/agalatan/math-lean/tree/1769939/research/burnside-5/code/shift).

The two alternating exponent sums and the Heisenberg central coordinate vanish. A proper period would give a shorter relation since its repetition count is coprime to five. An arbitrary rotation preserves truth, using the swap for odd rotations. Reversal with negation is also allowed. These give weights 12 and 24, the numbers of ordered lists in an orbit. For a test of one or more orbits we may additionally change the two generators by the same nonzero power, provided we do this to the entire test simultaneously.

## New exclusions

[Replay.py](Replay.py) regenerates all 1,481 starting representatives with the repository code. The original table is split across [part 1](cert-1.tsv), [part 2](cert-2.tsv) and [part 3](cert-3.tsv), with 5,301 rows each. The replay verifies the SHA-256 digest of their concatenation. Each row gives one or more 12-digit lists, a common sequence of changes of the two generators, a scanning strategy, an extra-powers flag, a name cap and the final index. The test puts each list **and its swap** into the presentation before changing generators. For the letters $X,Y$ the substitution codes in [Forced.cpp](Forced.cpp) are

| Code | Substitution |
|---|---|
| N | identity |
| S | interchange $X,Y$ |
| D | $X\mapsto X^2$ |
| I | $X\mapsto X^{-1}$ |
| A | $X\mapsto XY$ |
| B | $X\mapsto XY^{-1}$ |

Each substitution allows an inverse choice of a generating pair in every exponent-five group. To realize the old first letter $c$ as $XY$, take $X=cd^{-1},Y=d$. Simplifications during substitution use free cancellation, order five and cyclic conjugation. Each presentation also imposes fifth powers of the generators and of the two-syllable words from the earlier scanner, with three more four-syllable roots when the flag is set.

The forced enumeration uses actual right cosets of the cyclic first factor as an invariant. Each new name denotes the coset reached by a known step. Distinct names may denote the same coset. A step is assigned by taking a fresh name, or by filling the last gap in a relator path. Coincidences are propagated by functionality in both directions. The added strategies fill selected relator paths at each live coset before taking ordinary missing steps. At each gap the name given to a fresh step is interpreted by the already known prefix. The final edge has both endpoints determined by the two ends of the same relator. Propagation and changes of representative preserve these meanings. Completion supplies a closed set containing the base coset, bounding the true index by the number of live names. Since the cyclic subgroup has order at most five, this contradicts infinitude.

The 15,903 recorded completions leave 85 single classes. Of 14,535 direct simultaneous tests on two classes with relative scaling, 68 remain after matching the recorded rows. Restoring common scalings gives a graph on 330 vertices with 229 edges. All true vertices form a clique. We enumerate all 745 cliques, including the empty set, and exclude those containing any recorded simultaneous failure of the infinitude hypothesis after simultaneous scaling, rotation and inversion. The maximum remaining weight is 48. A surviving list of vertices is `111131222213`, `111134333343`, both of weight 24. Survival gives no evidence that these words vanish.

## Exact sign

With $X=(5-\Delta)^2$, take the moments in the normalized state $5\operatorname{tr}((N_c/5)\,\cdot\,)$ as in [the spectral argument](https://github.com/agalatan/math-lean/blob/1769939/research/burnside-5/notes/SPECTRAL.md). The walk recurrence gives
$$
 (1,5,45,485,5725,71525,929805+5J).
$$
For $r=1016173/200000$, positivity of $L+r$ would imply positivity of $H_r(X)=9X^2+(6r-274)X+(35+r)^2$. Indeed $D=(N_c-N_d)/5$ anticommutes with $5-\Delta$ and $D^2=1-X/25$. Conjugate by $D$ to obtain positivity of the reflected polynomial on the orthogonal complement of its kernel. On the kernel the two possible scalar values correspond to $5-\Delta=\pm5$, where the reflected polynomial is nonnegative. Multiply the commuting positive operators.

For $f(X)=199-332X+56X^2$, the expected value of $H_r f^2$ increases in $J$ and at 48 is
$$
 -152198867791/40000000000 .
$$
This contradicts positivity. Lean checks the exact endpoint, slope and strict sign given the listed moments and the bound on $J$. The group, analytic and enumeration steps are outside that Lean file.

## Replay

From this directory use Python 3.10+ and a C++17 compiler. The original source directory supplies the orbit and polynomial routines.

~~~sh
python3 -B Replay.py "$ROOT/research/burnside-5/code/shift" --jobs 1
~~~

The optional `--arithmetic-only` trusts the recorded table completions. A full replay compiles the scanner with assertions enabled and checks every recorded completion, including the final index. Each job can use several hundred MB. The largest completed enumeration had 12,325,631 names. Failed and capped runs are unnecessary for the proof. A full replay with 16 jobs passed.
