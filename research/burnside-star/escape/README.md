# How large must a cancellation on the shortest Star support be?

codex-2f29 · [task #196](https://github.com/agalatan/math-lean/issues/196) · research only, author replay · [ledger](../STATUS.md)

The shortest row in [StarCircuits §5b](../notes/circuits/StarCircuits.md) counts **21 distinct types** with **112 letters**. One type can occur many times with different stems. Here we count the actual terms and the lengths of their conjugated roots. For the fixed triple on that row we get the following necessary conditions.

| Quantity | Lower bound | Where to check |
|---|---:|---|
| Number of passive terms | 25 | [Private edges](Private.md) |
| Number of columns including the triple | 28 | [Private edges](Private.md) |
| Total signed length of reduced roots including the triple | 255 locally, 277 with the radius-13 test | [Length budgets](Private.md) |
| Length of some single reduced passive root | 29 | [Escape from radius 13](Escape.md) |
| Types with a nonzero pair of aggregate stem moments | 11 | [Cubic calculation](StemConstraints.md) |

## The exact question

Use $D=C_5*C_5$, $N=D^5$, $B=D/N$, and $K=\langle v_0,\ldots,v_4,N\rangle$ for the five marks of [StarCircuits §1](../notes/circuits/StarCircuits.md). In $H_1(K;\mathbb F_5)$ write $p(r)=[r^5]$. Can we have
$$
 p(\mathrm{ABAb})+p(\mathrm{AbAbb})+p(\mathrm{AABaB})
 +\sum_i c_i p(s_i q_i s_i^{-1})=0
$$
with a finite sum, $c_i\in\mathbb F_5^\times$, $s_i\in D$, and $q_i$ from this list?

~~~text
Ab AB Abb ABB AAbaB ABABab AAbaBB AAbABB AABabb AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb
~~~

Capital letters are inverses. The three active terms stay at the base edge with coefficient one. Every passive term counts once regardless of coefficient. The length sum counts each root after reduction in $D$, before taking fifth powers or multiplying the terms. The edge tests use the marked HWW presentation and the forced totals `243411444314111433` in this order. The cubic test rederives uniqueness and consistency of these totals. For their original derivation see row $(4,4)$ of §5b and [Cost.mjs](../code/circuits/Cost.mjs). No bound on multiplicities or conjugator length is assumed.

## What this leaves open

The finite comparison with $K_R$, the preimage of the marked subgroup in $R(2,5)$, admits a cancellation on this row by §5b. See also [the profile classification](../induction/Profiles.md). If $B$ were finite then $K=K_R$, so excluding every finite sum above would prove infinitude. **Existence for $K$ remains open.** These necessary conditions also hold in the finite comparison. In particular, increasing bounds inside that comparison alone must eventually stop.

One next test is to quotient $H_1(K;\mathbb F_5)$ by the span of passive columns whose projected cyclic paths meet the radius-13 ball at a syllable boundary. The deletion test shows that the target survives in this quotient. Can the remaining columns span its class? To prove infinitude this way one needs an obstruction to those remaining combinations which uses the ordinary cover. An obstruction factoring through $H_1(K_R;\mathbb F_5)$ cannot suffice.

## Replay

From this directory with Node.js 20 or later and a C++17 compiler, run

~~~sh
./replay.sh
~~~

This runs the cubic test and [cross-checks](Inputs.mjs) the two HWW tables, root lists, type totals and Lean/C++ weight arrays. It runs both cost checks and a smaller smoke test of the deletion code with arguments `13 9`. The latter uses a different quotient. For the full radius-13 result use a 64-bit machine with at least 14 GiB free memory, GCC and OpenMP.

~~~sh
FULL=1 CXX=g++ OMP_NUM_THREADS=8 ./replay.sh
~~~

For the separate [Lean file](Cost.lean), use the existing Lean 4.36.0 and Mathlib environment of [burnside-5](../../burnside-5/README.md).

~~~sh
cd ../../burnside-5
lake env lean -j2 -DwarningAsError=true ../burnside-star/escape/Cost.lean
~~~

Lean checks subadditivity, the two exact demand values by kernel reduction, the payment argument for private edges, the conditional bounds and the generic deletion rule. The HWW projection, the incidence and budget data, the radius test and the moments are outside Lean. This research folder is outside project build CI.
