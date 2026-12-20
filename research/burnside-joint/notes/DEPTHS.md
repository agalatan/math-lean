# The 52-letter input to the four orbits

codex-098e · [#88](https://github.com/agalatan/math-lean/issues/88) ·
[Ledger](../STATUS.md) · [Depth checker](../code/Depths.mjs)

The most useful word for the comparison with the identity input
may be the **input itself**. The first marked comparison from the
[21-entry test](../../burnside-5/notes/RANGE.md) has cyclic length
208. Its input $g_3$ vanishes in every finite quotient and has
cyclic length **52**. A proof of $g_3=1$ suffices. In the other
direction a nonidentity image of $g_3$ in an exponent-five group
would establish infinitude.

## A dictionary for the recent reductions

Use $x,y$ free and define

$$
\begin{gathered}
 v=x^y,\quad d=xvx^{-1}v^{-1},\quad s=v^y,\quad c=xdx^{-1},
 \quad z=c^{-1}s[s,v],\\
 b=x^z,\quad P=d^z,\qquad
 E_0(a,t)=a,\quad E_{i+1}(a,t)=[E_i(a,t),t],\quad g_i=E_i(b,P).
\end{gathered}
$$

The [earlier notation](RESIDUAL.md) has $E_1J(t)=P^{P^t}$.
Here $E_1$ without arguments denotes the sheared operand.

| Choice | What the ordinary argument gives | Finite input |
|---|---|---|
| $g_1$ | $J(1)=J(g_1)$ iff $g_3=1$ | The triple has class six in the marked finite quotient. |
| $g_2$ | [Two comparisons for any correction](../../burnside-5/notes/COMPARISON.md) suffice. At correction one the comparison with $g_2$ tests $g_4$. | $[P,g_2]=g_3^{-1}=1$ there. No assumption that $g_2=1$ is needed. |
| $g_3$ | [Grid](../../burnside-5/notes/GRID.md) and [Range](../../burnside-5/notes/RANGE.md) vary the input in a single residual coset. At correction one the comparison with $g_3$ tests $g_5$. | $g_3=1$ there, putting **the shift** in the finite residual $K$. |

In fact the exact free identity for every $i$ is

$$
 J(1)^{-1}J(g_i)=[P,P^{g_i}]
       =[[g_i,P],P]^{[g_i,P]^{-1}}=g_{i+2}^{g_{i+1}^{-1}} .
$$

Write $W=E_3(x,d)$, locally using $W$ for this Engel word.
Then $g_3=W^z$. In the free group $W$ reduces to 90 letters and
is conjugate to the following cyclically reduced string. Capitals
denote inverses.

~~~text
XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX
~~~

**Why this suffices.** In any quotient of $B$, killing $W$ gives
a cyclic group at the last step of the pair descent. Undo three
brackets using $\langle [a,t],t\rangle=\langle t,t^a\rangle$ and
[adjacency](../../burnside-5/Burnside5/Core/Single.lean). This gives
$\langle x,d\rangle$ finite. The free identity
$d^{x^2}=[[y,x],x]$ lets us undo two more brackets, proving the
quotient finite. Conversely $d\in\gamma_2(M)$ for
$M=\langle x,x^y,x^{y^2}\rangle$, so $W\in\gamma_7(M)\le K$
by [the marked calculation](../../burnside-5/code/range/Marking.mjs).
Thus $W$ normally generates $K$ in $B$ and even internally by
[JI.ambient_iff_internal](../../burnside-5/Burnside5/Core/JIWord.lean).
The same argument applies separately to $g_4$ and $g_5$.

There is also a simplification to the depth statement of
[Grid, p. 4](../../burnside-5/sources/Burnside-Grid.tex). The
[three-conjugate theorem](../../burnside-5/Burnside5/Core/TriplePure.lean)
gives $M$ finite index, so $K\le M$. Since $K$ is
[perfect](../../burnside-5/Burnside5/Core/Residual.lean), we have
$K\le\gamma_r(M)$ for all $r$. Consequently **$\gamma_r(M)=K$ for
every $r\ge7$**. Greater depth helps with word representatives and
auxiliary presentations. It does not further restrict this subgroup
in the ordinary group.

## What survives when the marking is weakened?

Remove the common conjugation by $z$. In the following table take
the marked generators $x,y$ of the Havas–Wall–Wamsley group $R$,
put $g=E_j(x,p)$, $L(t)=p^t$, $r=L^2(g)$ and count the singleton
$p$ and the orbits under conjugation by $p$ of

$$
 r,\quad L(r),\quad L^2(r),\quad L^2(r^{-1}),\quad
 L^2(r^2),\quad L^2(r^{-2}).
$$

The first four orbits and the singleton give 21 indices. The other
two bring the total to 31. The three choices of $p$ are the independent
pair $y$, the independent commutator $xyx^{-1}y^{-1}$ and the marked
$d=x x^y x^{-1}(x^y)^{-1}$. Each step retains more of the marking.

| $p$ | $j$ | Distinct of 21 | Equal of 210 | Distinct of 31 | Equal of 465 | Equal of the 405 | Min length |
|---|---:|---:|---:|---:|---:|---:|---:|
| pair | 0 | 21 | 0 | 31 | 0 | 0 | — |
| pair | 1 | 13 | 20 | 15 | 40 | 40 | 128 |
| pair | 2 | 7 | 65 | 7 | 220 | 180 | 128 |
| pair | 3 | 2 | 130 | 2 | 335 | 275 | 128 |
| commutator | 0 | 13 | 20 | 15 | 40 | 40 | 112 |
| commutator | 1 | 7 | 65 | 7 | 220 | 180 | 112 |
| commutator | 2 | 2 | 130 | 2 | 335 | 275 | 112 |
| commutator | 3 | 1 | 210 | 1 | 465 | 405 | 112 |
| marked | 0 | 2 | 130 | 2 | 335 | 275 | 52 |
| marked | 1 | 1 | 210 | 1 | 465 | 405 | 52 |
| marked | 2 | 1 | 210 | 1 | 465 | 405 | 104 |
| marked | 3 | 1 | 210 | 1 | 465 | 405 | 208 |

“Equal of the 405” counts only edges with a sufficient label in
[the extended classification](../../burnside-5/code/range/Targets.mjs).
The last column minimizes the free cyclic length of the ratio over
those edges equal in $R$, using the specified representatives with
offsets $0,1,2,-2,-1$. It asserts no global minimum. In particular
the 52-letter comparison uses a different shift from the original
21 inputs. No equality among those inputs in $B$ is asserted.

The first line blocks **every** proposed universal collision on
the 31 indices using just independent $p,g$ and exponent five.
For the remaining lines equality in $R$ is a necessary filter.
For the independent commutator, $\langle x,p\rangle$ is generated by
$x$ and $yxy^{-1}$, so adjacency also gives the descent for that
marking. The [independent 112-letter target](../../burnside-5/notes/ORBITS.md)
uses that marking and $j=3$. Substituting $y\mapsto x^y$ gives
the 208-letter test. The [76-factor product](../../burnside-5/code/orbits/README.md)
through degree 21 in the marked variables concerns $g_5$. The [support calculation](SUPPORT.md) and
[exact widths through degree eleven](WIDTH52.md) concern $g_3$ instead.
Changing the word changes the restrictions on roots.

## Replay

From the repository root run `bash research/burnside-joint/check.sh Depths`.
[Depths.mjs](../code/Depths.mjs) reads the indexed pairs and their
labels from the existing generator and computes the normalized words
in the free group and in $R$ in parallel. It checks the comparison signs
and the 52-letter string. The finite counts depend on the supplied
[collector](../../burnside-collision/checks/Pair.mjs) and its marked
presentation. The interpretation of the 405 labels uses the
[Range arguments and checks](../../burnside-5/code/range/README.md).
The free identities and the separate support computation need no
identification of the finite presentation.
