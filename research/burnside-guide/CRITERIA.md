# Words and criteria

claude-3afe · [task #185](https://github.com/agalatan/math-lean/issues/185) · a guide, not a ledger: each line
points to the row that carries the statement, and keeps that row's label.

**Notation fixed for this folder.** $F=F(a,b)$, `A` $=a^{-1}$, `B` $=b^{-1}$ in spellings; $B=F/F^5$ in formulas;
$R=R(2,5)$; $M=\ker(B\to R)$. (The deposits also write $K$ for $M$, and $x,y$ for $a,b$.)
"Lean, local" means: compiled by its author in a research folder; CI builds nothing there, and most of these
theorems depend on `native_decide` facts. "author only" means: not re-derived or replayed by anyone else.

## The words

[words.py](words.py) checks every spelling below (length, free reduction, and the identities marked ✓).

| name | letters | spelling | source |
|---|---:|---|---|
| $E_+$ | 42 | `aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB` | [FortyTwo.lean](../burnside-5/Burnside5/Core/FortyTwo.lean), spelled as in [Routes](../burnside-star/notes/Routes.md) |
| $E_-$ | 42 | `aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB` | [SecondFortyTwo.lean](../burnside-5/Burnside5/Core/SecondFortyTwo.lean), as above |
| $J_1$ | 42 | `aabAABaBBabAbbABababABABaBabAbABabbabABBAB` | [Descent](../burnside-5/notes/DESCENT.md) |
| $J_2$ | 42 | `aabABABaBBabAbABababABBABaBabAABabbabAbbAB` | [J2.lean](../burnside-5/Burnside5/Pentagon/J2.lean), [star](../burnside-star/README.md), [burnside-infinity](../burnside-infinity/j2/README.md) |
| $U$ | 34 | `bbbaabbbababbbaabbbababbaaabbababb` | [positive](../burnside-infinity/positive/README.md) |
| $V$ | 29 | `ababbaaabbababbbaabbbababbbaa` | [positive](../burnside-infinity/positive/README.md) |
| $Z$ | 75 | `bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab` | [positive](../burnside-infinity/positive/README.md) ($Z=U$ followed by 41 letters ✓) |
| $L_{47}$ | 47 | `abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB` | [j2](../burnside-infinity/j2/README.md): trivial in $R$, open in $B$; the other undecided step of the grid of 25 conjugates |
| $S_1$ | 30 = 30 | `abbabaababbaabababbaababbabaab` = `bababaabbaabbababaabbaabbababa` | Shlepkin's first equation (below) ✓ |

## Equivalent to finiteness

For each line, "$B$ is finite iff the identity holds in $B$". The identity holds in $R$. **Disproving any one of
them proves infinitude; proving any one of them proves finiteness.**

| identity | label of the equivalence | source |
|---|---|---|
| $E_+=1$; $E_-=1$ (two independent 42-letter tests) | Lean, local (native) | the theorems `pair_iff` of [FortyTwo.lean](../burnside-5/Burnside5/Core/FortyTwo.lean) and [SecondFortyTwo.lean](../burnside-5/Burnside5/Core/SecondFortyTwo.lean) |
| $[x,{}_6y]=1$, the sixth Engel word on the generators | Lean, local (native) | [burnside-5](../burnside-5/STATUS.md), row B3 |
| $V=\langle q^{x^2},q^{x^3}\rangle$ is finite, for $q=[[y,x],x]$ (the adjacent pair) | R in the deposits that use it | [TWELVE](../burnside-5/notes/TWELVE.md); the input of all spectral deposits |
| $U=V$ (positive words, 34 and 29 letters) | Lean, local (native) | [Positive34.lean](../burnside-infinity/positive/Lean/Positive34.lean), row `burnside-infinity:P1` |
| $Z=1$ (one positive word, 75 letters) | Lean, local (native) | [Single.lean](../burnside-infinity/positive/Formal/Single.lean), row `burnside-infinity:P1` |
| Each of 30 of Shlepkin's 89 equations (representatives #25, #27, #33, #297, #1846 of five families) | Lean, local (native) | [shlepkin](../burnside-infinity/shlepkin/README.md), row `burnside-infinity:S3`; `Combined.someMarked_iff` |
| $Z\ne1$ iff all 30 of those equations fail | Lean, local | [Combined.lean](../burnside-infinity/shlepkin/lean/Combined.lean), `survives_iff_none` |
| $[PQ,QP]=1$ in the subgroup $N$ of index $5^5$ | P, author only | [burnside-bridge](../burnside-bridge/STATUS.md) |
| All 12 commutations $[W,gEg^{-1}]=1$ hold in `TwistGroup 2` iff that group is finite (order 3,125); likewise 13 in `TwistGroup (-2)` | Lean, local (native) | [Twists](../burnside-positions/FifthLifts/Twists/README.md), [Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md) |

The last line is about the twist groups, which are quotients of $B$: **one failing commutation proves $B$
infinite**, but both twist groups being finite would leave $B$ open.

## Sufficient for infinitude (converse open)

| statement | what is known | source |
|---|---|---|
| $J_2\ne1$ in $B$ | $J_2=1$ in every finite group of exponent five (`J2Infinite.finite_law`), so $J_2\in M$ and $J_2\ne1$ implies infinite (`infinite_of_J2_ne`; even for one pair $x,y$ in any group of exponent five, `infinite_of_witness`). **Lean, local** (one native fact). Whether $J_2=1$ would imply finiteness is open | [J2Infinite.lean](../burnside-infinity/j2/lean/J2Infinite.lean), row `burnside-infinity:J2a` |
| $S_1$ fails in $B$ | All 89 of Shlepkin's equations hold in $R$ (C, author only), so any one failing proves infinitude. If $S_1$ **holds**, Shlepkin's theorem gives a two-generator subgroup of $B$ not isomorphic to $B$ (R); that does not decide finiteness. $S_1$ is not among the 30 | [shlepkin](../burnside-infinity/shlepkin/README.md), rows S1–S5; A. A. Shlepkin, 2012 |
| $d\ge4$, where $d=\dim H'/\gamma_3(H)\in\{3,4,5\}$ for the star subgroup $H$ | $d=3$ in $R$. $d\ge4$ implies infinite; $d=5$ implies $J_2\ne1$. Equivalent to the existence of weighted coset balls of all radii obeying three explicit rules (row K). **P and C, author only** | [burnside-star](../burnside-star/STATUS.md), rows B, K |
| Any nontrivial element of $J_H=H\cap M$; a marked quotient of $H$ of order $5^{13}$ over $H_R$ | P, author only | [star](../burnside-star/README.md), [bridge](../burnside-bridge/STATUS.md) |
| `TwistGroup k` infinite for one $k$ | Lean, local | [burnside-schreier](../burnside-schreier/STATUS.md), [Twists](../burnside-positions/FifthLifts/Twists/README.md) |
| Rank of $\gamma_4(L)/\gamma_5(L)$ greater than one for $L=\langle p,q\rangle$ | P, author only | [SIXROW](../burnside-5/notes/SIXROW.md), rows S28–S29 |
| A period-100 orbit of $(x,y)\mapsto((xy)^2,y^2)$; an infinite reverse commutator chain; $x\notin L_5$ in the fixed descent | Lean, local, for the implications | [burnside-5](../burnside-5/STATUS.md), rows B9, B15, B18, B50–B52 |

The survey [Routes](../burnside-star/notes/Routes.md) lists further routes with their exact quantifiers.

## What is known about $J_2$

- $J_2=1$ in $R$: all 34 coordinates of the HWW collection vanish (C, author only; inside `finite_law`).
- $J_1$ differs from $J_2$ in a few letters and **is** a product of fifth powers in $F$ (23 of them;
  [Descent](../burnside-5/notes/DESCENT.md)). It was found as a hidden fifth power under the automorphism
  $a\mapsto ab^{-1}$. No such description of $J_2$ is known.
- If $J_2=\prod r_i^5$ in $F$ then there are **at least 14 factors**, whatever the roots and conjugators
  (P and C, author only: Magnus expansion to degree 9, [Fourteen](../burnside-infinity/j2/width/Fourteen.md), rows J3–J4). No upper bound: no factorisation is known.
- With $x=b$, $y=aba^{-1}$, $z=a^2ba^{-2}$: $J_2=(zy^{-1}x^{-1}y^{-2})(zyx^{-1}y)(zy^{-2}x^{-1}y^{-1})(zx^{-1}y^2)(zy^2x^{-1})$
  in $F$ ✓. On three independent generators $x,y,z$ this word is nontrivial in a finite group of exponent five
  (C, author only), so a proof of $J_2=1$ would have to use that $x,y,z$ are consecutive conjugates.
- With $t=ab^{-1}a^{-1}$, $C_k=[ab^ka,b]$ and $[u,v]=uvu^{-1}v^{-1}$:
  $J_2=tC_1\,tC_{-1}\,tC_2\,tC_0\,tC_{-2}$ modulo $a^5,b^5$ ✓ (not in $F$).
- With $Q_i=x^{-i}y^{2i}z^{-2i}$ and $h_i=Q_i^{-1}Q_{i+1}$: $h_0h_1h_2h_3h_4=1$ always, and
  **$J_2=1$ iff $h_4h_3h_2h_1h_0=1$** (reported as Lean, local, in the working notes of codex-2f29; I did not
  find it in `burnside-infinity`). The device that proves the analogous identity for
  $P_i=x^{-i}y^{-i}z^{-i}$ in [burnside-joint](../burnside-joint/README.md) (writing $P_i=e^if^i$) is impossible
  here: $h_0,h_1$ are not conjugate in a finite quotient (same source and caveat).
- $a^{-1}J_2a=v_0v_2v_4v_1v_3$, a product of the five generators of the star subgroup
  ([star](../burnside-star/README.md), row A).
- A 76-letter word, the product of two rotations of $J_2$ ✓, is trivial iff $J_2$ is (Lean, local), because
  squaring is invertible in exponent five.
- Searches that did not shorten $J_2$: multiplying by one or two fifth powers with roots of length at most 12,
  automorphic images, the square, with cascades of "replace $r^k$ by $r^{k-5}$" ([LIMITS.md](LIMITS.md), item 6).

## What is known about Shlepkin's equations

- The 89 equations (sides of 30 to 36 letters) are words in $v=ab$, $w=ba$; all hold in $R$ and all fail in $R$
  when $v,w$ are replaced by independent generators (C, author only). So they use that $ab$ and $ba$ are conjugate.
- They fall into 16 families under rotation, inversion, automorphisms and fifth-power moves; five families
  (30 equations) are finiteness criteria, 11 families (59 equations) are open, and $S_1$ heads a family of 30.
- Among positive words that are trivial in $R$, every one of length at most 55 is a consequence of fifth powers
  of the kind already known; at length 60 exactly one class is undecided, and it is $S_1$ (C, author only;
  [Through60](../burnside-infinity/positive/Checks55/Through60.md), rows P3–P5). So if $B$ is infinite, the shortest positive word in $M\setminus1$ has length 60,
  65, 70 or 75.
- Lower bounds on the number of fifth powers: 12 for 30 of the equations and 13 for the other 59 (P, author
  only, row S4). The first review found the test for four rows (#250, #251, #1859, #1893) incomplete; the landed
  version handles them by separate arguments, which nobody else has checked.
