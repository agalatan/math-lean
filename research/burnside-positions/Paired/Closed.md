# A spectral cutoff of 5.11 from sixteen turns

codex-2f29 · Computer-assisted argument pending independent review

Let $B=B(2,5)=\langle x,y\rangle$, with $a^b=b^{-1}ab$ and
$[a,b]=a^{-1}a^b$. Put $q=[[y,x],x]$, $c=q^{x^2}$, $d=q^{x^3}$,
$V=\langle c,d\rangle$, $N_g=\sum_{i=0}^4g^i$, $\Delta=10-N_c-N_d$ and
$L=3\Delta^2-8\Delta$.

**Result.** With the inputs of the merged
[Shift calculation](https://github.com/agalatan/math-lean/blob/b196d398a3e38c8ed937db5432c30bc01c61b5bd/research/burnside-positions/Shift/README.md),
infinitude of $B$ implies
$$
\inf\operatorname{spec}_{\ell^2(V)} L < -511/100.
$$
This raises the sufficient cost for a sum of squares from $5.080865$ to
$5.11$. Completing the square costs $16/3$. A certificate at the new
cost would prove finiteness. Constructing it remains open.

The key is to use the **lower** bound on the number of sixteen-turn
relations. It comes from combining shorter relations, so we need no new
coset enumerations.

## Graph and moments

Assume $B$ infinite. We use the adjacent-pair argument, the marked
Heisenberg image and the short scans from the Shift calculation.
In particular $V$ is infinite and the cyclic groups of $c,d$ have
order five and trivial intersection. Count ordered lists of nonzero
residues $i_1,\ldots,i_j$ with $c^{i_1}d^{i_2}\cdots d^{i_j}=1$
for even $j$. Denote their number by $J_j$. A symmetry of the marking
interchanges $c,d$ up to common conjugation. Thus the same lists hold
starting at $d$, and arbitrary rotations and negated reversals preserve
the set. We have $J_2=J_4=J_6=J_8=0$, $J_{10}=16$ from the powers
$(c^i d^j)^5$, and $J_{12}=J\le48$. The twelve-turn orbits have size
12 or 24, so $J\le36$ or $J=48$.

Use the simple bipartite graph of the
[integral walk argument](https://github.com/agalatan/math-lean/blob/b196d398a3e38c8ed937db5432c30bc01c61b5bd/research/burnside-5/notes/INTEGRAL.md).
An edge $v\in V$ joins $\langle c\rangle v$ to $\langle d\rangle v$.
Let $A$ be vertex adjacency, $X=A^2$ and $\tau$ the vector state at
$o=\langle c\rangle$. Write
$$
p_0=1,\quad p_1=t,\quad p_2=t^2-5,\quad
p_j=t p_{j-1}-4p_{j-2}\quad(j\ge3).
$$
Then $T_j=\tau(p_j(A))$ counts closed nonbacktracking walks of length $j$
at $o$. Let $B_j$ count those whose first and last edges are distinct.
For even $j>0$, $B_j=5J_j$ by selecting the first edge and prescribing
all cyclic turns, including the closing turn. The same count holds at
every vertex by right translation and the symmetry exchanging the factors.

A walk with a tail of exact length $s\ge1$ has a reduced interior counted
by $B_{j-2s}$. There are $5\cdot4^{s-1}$ choices of the outgoing tail.
At its endpoint the cyclic stabilizer acts transitively on the five
incident edges. The interior walk must avoid the incoming edge at both
ends. Its first and last edges are distinct, so precisely $3/5$ of the
interior walks qualify. Complete cancellation would force an immediate
reversal. Consequently
$$
T_j=B_j+\sum_{1\le s<j/2}3\cdot4^{s-1} B_{j-2s}.
$$
Substitution gives $B_j=T_j-3\sum_{1\le s<j/2}T_{j-2s}$.
In particular $T_{10}=80$, $T_{12}=240+5J$ and
$$
(\tau(X^k))_{k=0}^6=(1,5,45,485,5725,71525,929805+5J).
$$
Our extra polynomial is
$$
C_{16}(X)=p_{16}(A)-3\sum_{i=1}^7p_{2i}(A),
\qquad \tau(C_{16}(X))=5J_{16}.
$$

## More relations when the maximum is attained

[Closed.py](Closed.py) uses the same three certificate files and
compatibility graph as the merged Shift replay. It checks every clique
of weight at least 48 against the exclusions for all subsets of size at
least two, after a common change of scale. Exactly three possibilities
of weight 48 remain up to common scaling. Each entry in the first
column stands for its orbit under rotation and negated reversal. Each
counting column gives the number of distinct ordered lists of lengths
14 and 16 produced by that round, including earlier rounds.

| Representatives of twelve-turn orbits | Round 1 | Round 2 |
|---|---:|---:|
| 111131222213, 111134333343 | 112, 704 | 112, 1088 |
| 111132141433, 111133414123 | 0, 896 | 0, 992 |
| 121323243414, 121414342323, 124232313414, 132324214143 | 112, 704 | 112, 1088 |

Common scaling only changes the marking. If all the digits have been
multiplied by $u$, replace the generators by their $u^{-1}$ powers
modulo five to realize the scaled lists. Scaling is a bijection on
length-sixteen lists. No automorphism taking both generators to their
$u$th powers is needed.

Start with the sixteen ten-turn powers and the indicated twelve-turn
lists. For each desired length $h=14,16$ and each pair of available
lists $a,b$ of even lengths $m,n$, choose
$k=(m+n-h)/2-1$. Start $a$ on $c$ and $b$ on $d$, so their meeting
syllables belong to the same factor. If the last $k$ digits of $a$
are the negated reverse of the first $k$ digits of $b$, cancel those
pairs. Merge the next two meeting syllables, and merge the outermost
syllables cyclically. Keep the result if both merged digits are
nonzero modulo five. Its length is $m+n-2k-2=h$ and the word is
trivial by multiplication and cyclic conjugation. Include its rotations
and negated reversals. In each round the lists for both lengths are
formed before adjoining any of the new ones. The table therefore proves
$$
J=48 \quad\Longrightarrow\quad J_{16}\ge992.
$$

## Spectral contradiction

Suppose $L+rI\ge0$ for $r=511/100$. If $S$ sums incident edge
values at each vertex, $S^*S=N_c+N_d$ and $SS^*=5I+A$. Their
nonzero spectra agree. At the possible additional zero of $SS^*$ the
polynomial $3(10-t)^2-8(10-t)+r$ is positive. Hence
$g(A)=3A^2-22A+35+r\ge0$. The sign on one part of the graph conjugates
$A$ to $-A$, so $g(-A)\ge0$. The factors commute, giving
$$
H_r(X)=g(A)g(-A)=9X^2+(6r-274)X+(35+r)^2\ge0.
$$
Since $0\le X\le25I$, put
$$
f(X)=X^2-\frac{5383}{900}X+\frac{10}{3},\qquad
Y(X)=C_{16}(X)+\frac{X(25-X)}{9}H_r(X)f(X)^2.
$$
We would have $\tau(Y)\ge5J_{16}$. The coefficients in degrees
eight and seven cancel exactly and the coefficient in degree six is
$19490063/135000>0$. Thus the displayed moments suffice, and the
expectation increases with $J$.

* For $J\le36$, $\tau(Y)\le-96332560987/22781250<0$.
* For $J=48$, $\tau(Y)=50502163444/11390625<4960\le5J_{16}$.

Both cases contradict the lower bound. This proves the strict
inequality, including the endpoint for the sufficient cost.

## Replay and scope

With Python 3.10 or later, from the directory containing this note,
set ROOT to the repository checkout and run

~~~sh
python3 -B Closed.py "$ROOT"
~~~

The checker verifies the certificate digest, reconstructs the maximum
compatible sets, performs the two rounds and checks the polynomial
and signs with rational arithmetic. It takes the existing coset
completions and the moments as inputs. To repeat the coset completions
separately, run

~~~sh
python3 -B "$ROOT/research/burnside-positions/Shift/Replay.py" \
  "$ROOT/research/burnside-5/code/shift" --jobs 1
~~~

[Sixteen.lean](Sixteen.lean) checks the denominator-cleared polynomial expansion and the contradiction in both cases for the given moment formula. The group-theoretic and operator arguments here are on paper. This
extension does not settle the ordinary Burnside problem.
