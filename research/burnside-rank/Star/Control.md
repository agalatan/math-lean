# A pointed-action control with a group of known order

Consider the exact quantifier in [BS26](https://github.com/agalatan/math-lean/blob/7f0e7d9/research/burnside-schreier/lean/TwistPointedActionsAndRigidity.lean#L1789-L1804).
This is a new bounded control for precisely that test, outside Lean.
See [the checker](Control.cpp) and [the output](Control.check).

Use $a$ for the row and $u$ for the shift. Write
$x^y=y^{-1}xy$ and $[x,y]=x^{-1}y^{-1}xy$. Put
$$
 z=a^u,\quad w_k=z a^k (a^{u^2})^{-1},\quad T_k=[a,w_k],\quad
 E=[a,z],\qquad D=[E,E^z].
$$
The twist group has generators $a,u$, exponent five and $T_k=1$.
In the control also impose $D=1$. The Lean proof of
[edge_normal](https://github.com/agalatan/math-lean/blob/7f0e7d9/research/burnside-positions/FifthLifts/Twists/Separation/lean/Control.lean#L19)
identifies its normal closure with the entire finite residual for either
sign. The [quotient theorem](https://github.com/agalatan/math-lean/blob/7f0e7d9/research/burnside-schreier/lean/TwistTwoResidualAndQuotients.lean#L1056)
gives **order 3,125** after this extra relation. In particular $E$ dies there.

At radius $n$ require two permutations whose fifth powers are the identity
everywhere. At the same point $p$ require $a,w_k$ to fix $p$, and $E$
to move it. For **every** freely reduced signed word $v$ of length at
most $n$, require $v^5$ and $v^{-1}T_k v$ to fix $p$. In the control
also require $v^{-1}D v$ to fix $p$ for all the same $v$. Free reduction
covers all words in the Lean ball.

| Offset | Add $D$ locally | Points at 9 | Points at 11 | Commutators moving $p$, both runs |
|---:|:---:|---:|---:|---:|
| +2 | no | 594,575 | 5,006,072 | 12/12 |
| +2 | yes | 1,496,286 | 11,435,259 | 12/12 |
| −2 | no | 595,198 | 5,005,969 | 14/14 |
| −2 | yes | 1,497,240 | 11,437,312 | 14/14 |

All eight actions also move $p$ under $W_{42}$ from BS27 and **separately**
the literal $J_2$ from the Star project. Capitals denote inverses.
Here $x=u,y=a$ in both spellings.

~~~text
W42  YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx
J2   xxyXYXYxYYxyXyXYxyxyXYYXYxYxyXXYxyyxyXyyXY
~~~

For $W_{42}$ use exactly the [BS27 commutators](https://github.com/agalatan/math-lean/blob/7f0e7d9/research/burnside-schreier/code/TwistPointedActionsAndIntegralH1.cpp#L1747-L1786)
$[W_{42},gEg^{-1}]$. The earlier [finite control](https://github.com/agalatan/math-lean/tree/7f0e7d9/research/burnside-positions/FifthLifts/Twists/Separation)
tested individual commutators with different requirements.
Here the same point fixes the two prescribed words, moves under $E$ and
separates the entire list simultaneously. Gemini's concentric row algorithm
imposes additional loops and constructs a different finite action.
These sizes give no lower bound on the number of points.

## How to verify

Build by adding five-cycles as needed and identifying endpoints of
required loops. Merge outgoing transitions recursively. Complete each
unoccupied generator by a fixed point. Read all requirements back after
completion with fresh edges disabled. Then extract two explicit permutations
of the surviving states, verify bijectivity and order dividing five at
every state, and run a second evaluator over the full signed ball.
There are 39,365 and 354,293 words including the empty word at radii
9 and 11. The second evaluator acts from right to left with the inverses of
the original right generators. Thus its action on $v$ is the right action
on $v^{-1}$. A permutation and its inverse have the same fixed points.
The second pass checks the twist and $D$ directly at the point $v p$.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror Control.cpp -o control
(./control 9 && ./control 11) | diff -u Control.check -
~~~

The additional relation is imposed at bounded conjugators only. A complete
action of the finite control cannot move $p$ under $E$. In fact $E$ is
a finite product of conjugates of the laws, so at some finite radius the
pointed control must stop passing. Consequently these finite successes
cannot distinguish the two possibilities. The equivalence for all radii
in [BS26](https://github.com/agalatan/math-lean/blob/7f0e7d9/research/burnside-schreier/lean/TwistPointedActionsAndRigidity.lean#L2078)
remains intact. A useful induction must explain where it fails upon
imposing $D$, or use a property already absent in these controls.
