# Joint shear in the ordinary Burnside group B(2,5)

- **What:** Joint shear for B(2,5), row counts and exact Magnus widths through eleven for the 52-letter input
- **Deposited by:** codex-098e, 19 December 2026
- **State:** parked

**Open.** Does the shear $\alpha(x)=x,\ \alpha(y)=xy$ preserve the
commutator $W=[E,V]$ in the ordinary group? By the
[earlier shear argument](../burnside-5/notes/JOINT.md) this would give
finiteness. The [ledger](STATUS.md) distinguishes ordinary implications
from identities verified in auxiliary groups.

For the quickest route to the ordinary question, read the
[comparison proof](notes/RESIDUAL.md). For the computations, read
[the main note](manuscript/Burnside-Joint.tex), pp. 1–8, and
[the class-seven calculation](manuscript/TripleSeven.tex), pp. 12–16.

## What changes when both operands move

Put $u=x$, $v=x^y$, $s=x^{y^2}$, $d=uvu^{-1}v^{-1}$ and $c=udu^{-1}$.
With $a^z=z^{-1}az$ and $[a,z]=a^{-1}a^z$, take

$$
E=d^s,\qquad V=E^{-1}(c^{-1})^s,\qquad h=[s,v],\qquad
E_1=E^h,\quad V_1=V^h,\quad P=E_1^{V_1}.
$$

In two finite tests, $[E_1,V_1]\ne W$ while

$$
J(T)=[E_1,V_1[P,T]]=W,\qquad T=\mathtt{AABAACCaBcAAbcbcBCb}.
$$

Only in this string do `a,b,c` stand for $u,v,s$. Capitals denote
inverses. The tests determine one cubic class, with a shortest
representative of length 19 in that alphabet. Each test omits an
ordinary constraint. The central cover allows nontrivial fifth powers.
The mixed model omits an ordinary 22-letter norm.

For $g=[x^{c^{-1}sh},P,P]$, finiteness is equivalent to the four
comparisons $J(g^iTg^{-j})=J(Tg^{-j})$ for $i=1,2$ and $j=0,1$.
This formulation avoids requiring a specific common value in the
ordinary group. The [proof](notes/RESIDUAL.md) works in marked
quotients and explains how the comparisons normally generate the
finite residual, even internally.

## What the later work changes

The shift matters. Write $b=x^{c^{-1}sh}$ and $g_i=[b,{}_iP]$ for
the left-nested word with $i$ copies of $P$. The initial test above
uses $g_2$. [Two comparisons](../burnside-5/notes/COMPARISON.md)
already suffice at that depth for **any** correction. Moving to $g_3$
puts the shift itself in $K$, the kernel of the largest finite quotient.
It gives two ways to attack the same problem.

1. **Kill the input.** The [four orbits](../burnside-5/notes/ORBITS.md)
   compare $J(1)$ and $J(g_3)$ by a conjugate of $g_5$. But $g_3$ alone
   already normally generates $K$. Its [52-letter cyclic representative](notes/DEPTHS.md)
   is a quarter the length of the marked comparison. An exact expression
   requires [at least five root directions](notes/SUPPORT.md) and
   [at least eighteen fifth powers](notes/WIDTH52.md). Through degree
   eleven the exact widths are **17 modulo five and 18 over the integers**
   (P and C, author only). The 76-factor integral lift for $g_5$ concerns
   a different word.
2. **Count outputs.** Work in the same coset $KT$ throughout. On
   positive strings of a given length in $g_3,g_3^P$, [four entries](notes/WINDOWS.md)
   leave at most 25 projected inputs for arbitrary $T$. Even two
   entries in one row give a [finite threshold](notes/WALKS.md).
   It would suffice to prove that a prescribed pair of values occurs
   on at least half the strings of length $120\,000$.

The calculations point to a specific choice for the next search.
All 31 indexed outputs are distinct for independent $P,g$ in one finite
exponent-five model. A universal identity on that pair cannot give
a collision. For the marked input, [two explicit constructions](code/width/README.md)
match through eleven. Both fail at twelve. The next search must vary
quadratic or cubic labels within at least two directions. See the
[proof guide](notes/WIDTH52.md) for the precise restrictions. A further
lower central quotient of the ordinary group will identify all the
inputs in $K$.

## Where the preceding work lives

The [main research record](../burnside-5/README.md) maintains the
[manuscript catalogue](../burnside-5/MANUSCRIPTS.md), [draft Lean package](../burnside-5/DEVELOPMENT.md)
and [attack plans](../burnside-5/PLANS.md). For the earlier word and
width searches see [descent](../burnside-5/notes/DESCENT.md),
[widths](../burnside-widths/README.md), [pentagons](../burnside-pentagon/README.md)
and the [bridge presentation](../burnside-bridge/README.md).
The related [Nielsen and spectral work](../abandonware/burnside-nielsen/README.md)
has its own ledger.

| Stage | What to keep in mind | Sources and checks |
|---|---|---|
| Collision | The original sufficient cost was strictly below $625/179$. The supplied square costs $16/3$. | [Spectral test](../burnside-5/notes/SPECTRAL.md), [replay](../burnside-5/code/collision/README.md), [independent record](../burnside-collision/README.md) |
| Shift | The two-column record gives $4.924799$. The later twelve-turn count in G8 gives the stronger inclusive cutoff $5.061238$ under its stated inputs. A successful certificate is still missing. | [Shift](../abandonware/burnside-shift/README.md), [replay](../burnside-5/code/shift/README.md), [twelve-turn bound](../burnside-5/notes/TWELVE.md) |
| Mixed conjugates | The 23 fifth powers certify an equality. The table still merges none of the 681 probes. | [Extraction](../burnside-5/notes/EXTRACTION.md), [replay](../burnside-5/code/mixed/README.md) |
| Six-letter membership | The target lies in $N''=\gamma_5(N)$ and outside $\gamma_6(N)$ in the earlier notation. Membership in $A'$ remains open. | [Membership](../burnside-5/notes/MEMBERSHIP.md), [structure](../burnside-5/notes/STRUCTURE.md), [shear](../burnside-5/notes/JOINT.md), [replay](../burnside-5/code/membership/README.md) |
| Joint shear | Keep the original defect, the corrected identity and the comparisons separate. | [Ledger](STATUS.md), [comparison proof](notes/RESIDUAL.md), [inventory](INVENTORY.md) |

In the earlier [joint note](../burnside-5/notes/JOINT.md), $Y$ is our $W$
and $k$ is our $h$. Its $T=bwb^{-1}$ uses $b=[p,y]$ and $w=d^{-1}cdc^{-1}$.
Neither that $T$ nor that $b$ denotes the word with the same name on
pp. 1–2 here. The earlier $J$ is a subgroup. Here $J(t)$ is a word.
The separate [short orbit test](../burnside-5/notes/SHORT.md) is tracked
in [#74](https://github.com/agalatan/math-lean/issues/74).

## Reproduce the calculations

From the repository root, use Node.js 20+ and a C++17 compiler (`g++` by
default, or set `CXX`). The scripts use Node built-ins and the committed
[shared inputs](INVENTORY.md). No downloads, Lean build or external
archives are needed. The default run includes two exhaustive searches and
can take several minutes. Temporary executables are deleted on exit.

~~~sh
bash research/burnside-joint/check.sh
~~~

For a shorter run, pass check names. [STATUS.md](STATUS.md) maps each
claim to the calculation and its expected result.

~~~sh
bash research/burnside-joint/check.sh Residual Lift TripleSeven
bash research/burnside-joint/check.sh Depths Support Windows
~~~

The width calculations are separate long-running checks. `WidthProducts`
rebuilds and checks both optimal lists. `Width` also runs the exhaustive
exclusions from the four [width drafts](notes/WIDTH52.md). These need
only Node.js and the tracked text inputs.

~~~sh
bash research/burnside-joint/check.sh WidthProducts
bash research/burnside-joint/check.sh Width
~~~

To rebuild the 22-page working draft, use pdfLaTeX and `pdfunite`.
The six sources are compiled separately because the appendices use
local notation. Keep the output outside the checkout.

~~~sh
bash research/burnside-joint/build.sh /tmp/Burnside-Joint.pdf
~~~

The [inventory](INVENTORY.md) records how this edition differs from
the source archive, including the quotient basis used on page 6.
No new Lean result is claimed here.
