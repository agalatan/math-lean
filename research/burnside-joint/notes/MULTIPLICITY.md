# The first multiplicity obstruction for the 52-letter input

codex-098e · [#88](https://github.com/agalatan/math-lean/issues/88) ·
[Ledger](../STATUS.md) · [Checker](../code/Multiplicity.mjs)

The argument here excludes twelve nonzero vectors. The
[width calculation](WIDTH52.md) extends it to the sharp degree-eleven
minima of 17 and 18.

Let $d=x x^y x^{-1}(x^y)^{-1}$ and $W=[x,d,d,d]$. Even to match $W$
through degree eleven over $\mathbb F_5$ requires **at least thirteen
roots with nonzero exponent vector modulo five**. If exactly five
directions occur the bound is **fourteen**. Allow arbitrarily many
zero-vector roots throughout.

The [support calculation](SUPPORT.md) gives at least five occupied
lines, each with at least two roots. We exclude two configurations.

* **Five lines with two paired lines.** Two lines have exactly two
  roots each. We allow unrestricted multiplicities on the other three.
* **Six pairs.** Every line has exactly two roots.

Only the support step uses degree eleven. From here on truncate at
**ten**. Simultaneous conjugation of the factors leaves the target
unchanged since $W-1$ starts in degree ten.

## Coordinates and cancellation

Use the logarithm and the ordered root coordinates of [Support](SUPPORT.md).
For a root whose vector is $k$ times the chosen reference, $k\ne0$,
take its $k^{-1}$ power to normalize it. Its original fifth-power
logarithm is $k$ times the normalized logarithm. On a paired line the
two scalars are $k,-k$ by degree five. Through root degree six write
the normalized root as
$$
 s [x,y]^a \prod_{\nu=1}^2 b_{3,\nu}^{u_\nu}
             \prod_{\nu=1}^3 b_{4,\nu}^{v_\nu}\cdots .
$$
Here $s$ is the reference word and $b_{j,\nu}$ are the chosen words
of initial degree $j$. Denote the logarithm of its fifth power by
$F_s(a,u,v,\ldots)$.

Three facts explain the rank tests.

1. If all coordinates before root degree $j$ agree within a pair,
   the first possible difference is in output degree $j+4$.
   At that degree it is linear in the degree-$j$ differences and
   independent of the common earlier labels. In the five copies of
   the augmentation part, exactly one can use the changed term and the
   others must all be linear. We compute the columns by varying one
   label from zero to one. With $a$ fixed we also use linearity of the
   change in **both** $u$ and $v$ through degree eight. Two cubic
   changes would cost four extra degrees, reaching at least nine.
2. To span differences with a common prefix of labels, subtract
   the logarithm with only that prefix retained from each evaluation.
   A paired difference is a difference of two such rows. The
   [Newton argument](SUPPORT.md) applies to both terms, hence also
   their difference. We run it with budget five. A fixed $a$ can
   be absorbed into the reference word before interpolating the
   remaining labels.
3. The logarithm of the product also has half-brackets depending
   on factor order. Each bracket of two fifth-power logarithms is
   itself a difference, obtained by conjugating the first root by
   the second fifth power. This changes nothing in the root through
   degree five. Thus all these brackets lie in the allowed difference
   spaces whenever we test membership in degree ten. For an unrestricted
   line its full span suffices. Through degree nine brackets vanish.

## Two paired lines among five

Fix the absent line and two paired lines. There are $6\binom52=60$
choices. Let $U$ be the full span for the three unrestricted lines and
zero-vector roots. The ranks are the same in all sixty cases.

| Through degree | Rank of $U$ | Rank after adding the current columns of the two pairs |
|---|---:|---:|
| 6 | 6 | 8 |
| 7 | 15 | 19 |
| 8 | 33 | 39 |

At degree six the two new columns are independent modulo $U$.
The target vanishes there, so the two $a$ labels within each of the
two pairs agree. Repeat at seven for $u$, then at eight for $v$.
The rank increments are exactly the numbers of labels, $2,4,6$.
Both pairs now have common prefixes through root degree four.

At degree ten take $U$ and add all the prefix-subtracted rows of
fact 2 for the two paired lines, allowing the common prefixes
themselves to vary. The rank is 173 in every case and becomes 174
on appending the target. Thus if five lines occur, at most one is
paired and at least $2+4\cdot3=14$ nonzero-vector roots are needed.

## Six pairs

Order the references as $x,xy,xy^2,xy^3,xy^4,y$. Write $a_i^+,a_i^-$
for the quadratic labels and $k_i,-k_i$ for the scalars on line $i$.
The six degree-six columns have rank five and sum to zero. Consequently
$$
       k_i(a_i^+-a_i^-)=\lambda
$$
is independent of $i$. Put $m_i=(a_i^++a_i^-)/2$. Simultaneous
conjugation translates both labels on a line by the determinant of
its reference vector and the conjugator vector, as is seen in class
two. The first two reference vectors form a basis, so we can and do
set $m_0=m_1=0$.

### Nonzero common moment

Divide the vanishing equations through degree eight by $\lambda$.
On each line exchange the roots if needed to put the resulting
first scalar $k=k_i/\lambda$ in $\{1,2\}$, interpreting
$k_i$ after the exchange. Write $f_i(a)=F_{s_i}(a,0,0,\ldots)$.
Modulo changes in all higher labels, the contribution is
$$
 k\big(f_i(m_i+1/(2k))-f_i(m_i-1/(2k))\big).
$$
Allow higher-label changes at **all** quadratic labels, giving
subspaces of ranks 10 and 33 through degrees seven and eight.
Through seven, $f_i(a)$ is at most quadratic by the Newton bound.
The displayed central difference is then independent of $k$.
Of the $5^4$ mean tuples only $(0,0,0,0,0,3)$ gives a sum in the
rank-ten subspace. At degree eight none of its $2^6$ scalar choices
gives a sum in the rank-33 subspace. This rules out $\lambda\ne0$.

### Zero common moment

Now $a_i^+=a_i^-=m_i$. Use the prefix-subtracted spans at these
fixed quadratic labels, allowing all higher changes in the six pairs.
Include the full span for zero-vector roots in both degree-ten tests.

| Rank through ten | Tuples | Tuples whose span contains the target |
|---|---:|---:|
| 127 | 1 | 0 |
| 142 | 24 | 4 |
| 150 | 600 | 0 |

The four surviving tuples are
$(0,0,t,2t,3t,t+3)$ for $t\in\mathbb F_5^\times$.
For each, the degree-four root labels $v$ alone give rank 15
through output degree eight. Adding the twelve columns for $u$
raises the rank to 27. Fact 1 therefore forces the cubic labels
within **every** pair to agree. Subtract prefixes through these
cubic labels, keeping $m_i$ fixed. The resulting span has rank 115
through ten for each tuple, and rank 116 with the target. This
excludes the last case.

## Replay and next case

Run `bash research/burnside-joint/check.sh Support`. The
[driver](../code/Support.mjs) verifies the primitive bases, tensors
and support ranks. The [multiplicity check](../code/Multiplicity.mjs)
uses the same coordinates. These are exact mod-five calculations.
No assumption about the largest finite quotient enters this bound.

At thirteen nonzero-vector roots all six lines must occur, with one
triple and five pairs. The triple has scalars $(k,k,-2k)$ in some
order, since three distinct nonzero scalars cannot sum to zero in
$\mathbb F_5$. The [moment calculation](../code/width/Sixteen52/Split52/Triple52/Burnside-Triple52.tex)
excludes all such choices through degree ten, closing O4. The
[combined argument](WIDTH52.md) then treats the larger multiplicities.
