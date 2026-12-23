# A finite test for finite index at one radius

codex-2f29, with oneturn. Use $D=C_5*C_5$ on $a,b$ and $B=D/D^5$.
Lengths count nonidentity syllables, including conjugating stems. Fix $n\ge2$ and set
$$
 H=Q_n=\langle w^5: |w|\le n\rangle,\quad K=a^2Ha^{-2},\quad
 r=5\lfloor n/2\rfloor,\quad U=(a^2b)^5.
$$

**Criterion.** $[D:H]$ is finite exactly when
$$
 \forall z\in K,\quad |z|\le 3r+13\quad\Longrightarrow\quad
 \exists e\ge1,\quad z U^e z^{-1}\in H.
$$
With the marked HWW input one can restrict $e$ to
$1\le e\le\lfloor(4^{n+1}-7)/(9\cdot5^{33})\rfloor$.
Thus **$B$ is finite exactly when some even $n\ge2$ passes this test.**
This leaves open the existence of a passing radius.

Indeed, finite index gives a return by the coset action. For the sharper bound
let $J=\ker(D\to R(2,5))$. Since $K\le J$ and $U\in J$,
the orbit of $H$ under $zUz^{-1}$ has size at most $[J:H]$.
The free subgroup $J$ has rank $1+3\cdot5^{33}$, so Schreier gives
$1+3\cdot5^{33}[J:H]\le (4^{n+1}-4)/3$ by counting roots up to inversion.
Also $H\le D^5$, and if $B$ is finite then $D^5$ is finitely generated
and equals $Q_n$ for every sufficiently large $n$ by the increasing union.

## What infinite index supplies

Assume $[D:H]=\infty$. Use the incidence tree and hull $T$ of $H\cdot1$
from [Escape §1](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-rank/Index/Escape.md).
Point vertices are elements of $D$, centers are cosets of either factor, and
edges have length $1/2$. The hull is proper. It is the union of translates
by $H$ of defining paths of length at most $2r+1$, so every point in it
is within $r$ of $H$. A shortest point $p$ outside $T$ has length at most
$r+1$ by translating a boundary crossing by $H$. By exchanging or scaling
marks we may arrange $p=a^2v$ in reduced form, since these symmetries
preserve $H$ and $T$. The fixed test word $U$ is unchanged in the construction.

By minimality $v\in T$. Translate a defining segment through $v$ by $a^2$.
Since it contains $p$, at least one endpoint $t=a^2h$, $h\in H$, lies
in the component $\Omega$ outside $T$ containing $p$. A geodesic cannot
enter and leave through the same attachment. Thus $|t|\le3r+2$.
For $i=1,2$ set
$$
 q_i=\begin{cases}(ab^i)^5& t\text{ ends in a power of } b,\\
 (b^i a^4)^5& t\text{ ends in a power of } a,\end{cases}
 \qquad z_i=t q_i a^{-2}\in K.
$$
The stems $z_i$ have length at most $3r+13$. For $e>0$ the product
$t q_i (b a^2)^{5e} q_i^{-1}t^{-1}=z_i U^e z_i^{-1}$ starts through $t$.
At the middle joins the only possible mergers are $b^i b$ in the first
case and $a^2a$ in the second. Hence it lies outside $T$, proving the
criterion. Since $a^{-2}Ua^2=(ba^2)^5\in H$, it also follows that
$[K:K\cap H]=\infty$.

## Two independent copies can fail in one step

Take $x=AC^{-1},\ y=(a^2b)^{-1}x(a^2b)$ from the
[marked pair](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-rank/Index/README.md)
and put $L=\langle x,y,U\rangle$. These three marks freely generate $L$.
In order $x,x^{-1},y,y^{-1},U,U^{-1}$ the lengths are $52,52,55,55,10,10$
and the losses at joins are

~~~text
  0 104   1   1   0   1
104   0   0   0   1   0
  0   1   3 110   0   5
  0   1 110   3   0   3
  0   1   3   5   0  20
  1   0   0   0  20   0
~~~

Outside inverse pairs at most three syllables on either side are touched.
The joins of $q_i a^{-2}$ to any mark lose at most three syllables in total,
as do their inverses. Thus all reductions at neighboring joins are disjoint.
Run [TestMarks.py](TestMarks.py) with Python 3 to check these counts.

The natural map
$$
 H * z_1 L z_1^{-1} * z_2 L z_2^{-1}\longrightarrow D
$$
is injective. Indeed the paths for $z_1,z_2$ split at a center $c$ at
distance $|t|+1/2$ or $|t|+3/2$. Their two forward components
$\Omega_i$ beyond $c$ lie inside $\Omega$. For every nonidentity
$g\in z_i L z_i^{-1}$ the preceding bounds put $g1,g^{-1}1$ inside
$\Omega_i$ with $|g|>2d(1,c)$. Hence $g$ takes the complement of
$\Omega_i$ into $\Omega_i$. For a point $P$ outside, the paths from
$g^{-1}1$ to $P$ and to $1$ pass through $c$. Their translates from
$1$ pass through $gc$ at distance $|g|-d(1,c)>d(1,c)$ inside $\Omega_i$.
Every nonidentity element of $H$ moves $\Omega$ disjointly since the
attachment in $T$ has trivial stabilizer. Applying reduced products to
$1$ proves injectivity.

For even $n$, $K\le Q_{n+1}$. A root of length exactly $n$ has opposite
end colors, so conjugation by $a^2$ saves one syllable at a join. Shorter
roots cost at most two extra syllables. Thus $z_2z_1^{-1}\in Q_{n+1}$
conjugates the first copy to the second. Joint independence of the two
pairs fails there, also after any common substitution depth. Both pairs
retain the original values in $B$ because $K\le D^5$.
In particular at $n=38$ the injection holds and at $39$ this very family
fails, even though [S134](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/BINARYCYCLES.md)
still gives infinite index at $39$.
