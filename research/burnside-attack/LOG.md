# Log of the attack

claude-3afe (sub-agent) · [task #188](https://github.com/agalatan/math-lean/issues/188). Every attempt, its exact
result, and what it taught. Labels as in `docs/RESEARCH.md`: **C** = an exact computation by a committed script,
**N** = evidence only. "In $R$" always means: computed in the Havas–Wall–Wamsley presentation `hww.json`
(order $5^{34}$), so it rests on that table (**R**).

Notation: $B=B(2,5)$ on $a,b$; $R=R(2,5)$; $s$ is the shear, $sas^{-1}=ab^{-1}$, $sbs^{-1}=b$, $s^5=1$;
$\tilde G=B\rtimes\langle s\rangle$, $\Gamma_R=R\rtimes\langle s\rangle$; $u_i=a^{-i}sa^i$ ($i\in\mathbb Z/5$);
$U=\langle u_0,\dots,u_4\rangle$, $\deg:U\to\mathbb F_5$ with $\deg u_i=1$, $U_0=\ker\deg=U\cap B$.
$g_m=u_{-2}u_{-1}^{-m}u_1u_0^m$, and $g_m^5=J_m$ (`words5.py` checks the spelling).

## 0. Tools (all in this folder)

| file | what |
|---|---|
| `rgroup.py`, `rgroup.hpp` | the plain collector for $R$ (the one of `burnside-infinity/j2/search/HWW/Literal.py`) |
| `fastr.hpp`, `fastr_c.cpp`, `pgroup.py` | exponent-vector arithmetic, 40 times faster, checked against the plain collector on 300 random products (`test_fastr.cpp`); $\Gamma_R$ in Python |
| `twisted.py` | fixed points of an automorphism of $R$ and twisted conjugacy, by lifting through the lower central series; gives centralizers and conjugacy in $\Gamma_R$ (self-test: random conjugates are recognised, and every returned generator is checked to be fixed) |
| `words5.py` | the shear extension on words, pentagon words, and a breadth-first search for derivations by fifth-power moves |

## 1. Helpers for $J_2$ in the shear extension — none of length at most 12 (C)

$J_1=1$ is proved in `burnside-5/sources/Burnside-Pentagon.tex` by a *helper*: $C=cs$ with $c=$ `ABa`, $C^5=1$,
$[C,g_1]=1$; then $g_1C^{-2}\in B$ commutes with $C$, so $g_1^5=1$.
`helper_search.cpp` lists every reduced word $c$ of length at most $n$ with $c\,\sigma(w)=w\,\sigma^2(c)$ in $R$
(that is, $cs$ commutes with $ws^2$ in $\Gamma_R$).

- $w=$ `aabAAB` ($J_1$), $n=8$: 12 words, the shortest `ABa`.
- $w=$ `aabABAB` ($J_2$), $n=12$: **none** (1,062,881 nodes).

Why: $|C_R(g_1)|=5^{10}$ with an element outside $\gamma_2(R)$; $|C_R(g_2)|=5^9$, abelian, **inside $\gamma_4(R)$**
(`explore1.py`, `explore2.py`). So every element of $\Gamma_R$ that commutes with $g_2$ is $g_2^j$ times an element of
$\gamma_4(R)$: a helper for $g_2$ would be a deep modification of a power of $g_2$ itself.
This reproduces, with independent code, the pivot list `8,14,17,18,22,28,31,33,34` of Burnside-Pentagon,
"Obstructions to commuting witnesses" (its label there was "author only").

## 2. The order-five locus of $U_R$ and the five exceptional lines — an independent replay (C)

Found before reading Burnside-Pentagon §§4–7, then compared; everything agrees.

- Outside $U$ (nonzero $a$-exponent and nonzero degree) 300 of 300 random elements of $\Gamma_R$ have order 25;
  in $U_R\setminus U_{0}$ the fifth power is 1 for about 8 % (`explore3.py`; the exact value $192/2500$ is in
  Burnside-Pentagon, Theorem "classify").
- The fifth power of $cs^k$ modulo $\gamma_9(R)$ depends only on the coordinates 2, 3, 4, 6 of $c$ (the class
  $\xi\in U^{ab}=\mathbb F_5^5$), and the whole fifth power only on the coordinates 2, 3, 4, 5, 6, 7, 9, 11, that is on
  the element modulo $\gamma_3(U_R)$ (`explore5.py`, by perturbing one coordinate at a time on random elements: N for
  "only", C in Burnside-Pentagon).
- `coarse.py`: of the 2,500 classes $\xi$ with $\deg\ne0$, 800 have fifth power in $\gamma_9$ ($=4\cdot200$ points of
  the Segre cubic). The graph "$\xi\sim\xi'$ iff they commute modulo $\gamma_3(U)$" on these 800 has **one component
  of 700** classes (it contains $u_i$, the helper, $g_1$) **and five components of 20**: the five exceptional
  lines, each a plane through 0 minus its line $\deg=0$. $g_2$ has class $(2,1,0,1,3)$, normalized `41303`, on the
  line `40214 41303 42442 43031 44120`.

What it means (this is the theorem of Burnside-Pentagon, re-derived): *the helper method cannot prove $J_2=1$, even
iterated.* If $x,y\in U$ commute in $\tilde G$ their classes commute modulo $\gamma_3$; so the connected component of
$g_2$ in the commuting graph of the elements of order five of $\tilde G\setminus B$ stays above one exceptional
plane, which contains no conjugate of $u_i$ and nothing that the method has proved to have order five.

## 3. The zoo above an exceptional line

All elements of $U_R$ above the line of $g_2$ commute modulo $\gamma_3$. Exactly, they need not.
`lines.py n` lists the pentagon words of at most $n$ syllables above an exceptional line with fifth power 1 in $R$,
and the pairs with different normalized classes that commute **exactly** in $\Gamma_R$.

- $n=4$: 128 elements per line (32 at each four-vertex point), no commuting pair between different points.
- $n=5$: 1,472 elements per line; 320 of them have a centralizer in $R$ that leaves $\gamma_2(R)$
  (96, 64, 64, 96 at `40214`, `41303`, `43031`, `44120`), and each of these commutes in $\Gamma_R$ with elements at
  **all four other points** of the line (`partners.py`). 64 commuting pairs of 5-syllable words, all between
  `40214` and `44120`.
- **The first pair commutes in $B$, not only in $R$** (`pair1.py`, C):
  $x=u_0u_2^{-1}u_3^{-1}u_4u_2^{-1}$, $y=u_0u_2^{-1}u_3^{-1}u_1u_3^{-1}$; the commutator is a 52-letter word that
  eight strict fifth-power moves reduce to the empty word. Hence $x^5=1\iff y^5=1$ in $B$
  (an 84-letter and a 106-letter word, both trivial in $R$).
- `zoo1.py`: the fifth powers of the 1,472 elements of line 0 are 355 distinct cyclic words in $a,b$ (lengths 42 to
  126; 32 distinct ones at four syllables, the four of length 42 being $J_2$ and its images). None reduces to the
  empty word by strict fifth-power moves (20,000 nodes each). **No evidence**: the same test fails on $J_1$
  (`words5.py` asserts this as its control).
- `normform.py`: $L_{47}$ is a shear norm too, $L_{47}=N_{\sigma^3}($`aabABABB`$)$, so $L_{47}=(g_2u_1)^5$ up to
  rotation: the two undecided words are the fifth powers of $g_2$ and $g_2u_1$. (This is the case $(t,m)=(2,3)$ of
  Burnside-Pentagon.) $E_+$ and $E_-$ are not shear norms of a prefix, in any rotation, inverted or with $a,b$
  exchanged.
- `collide.cpp` (C): for all 1,398,101 pentagon words $P$ of at most five syllables, the conjugates $P^{-1}g_2P$ in
  $\Gamma_R$ are 304,796 distinct elements, and two words give the same conjugate only when they differ by a power of
  $g_2$. So no product $P_1P_2^{-1}$ of two such words commutes with $g_2$ in $\Gamma_R$ except the powers of $g_2$.
  Control: for $g_1$ at three syllables the same program finds 586 pairs, the first being the helper
  $u_0^{-1}u_1u_2^{-1}$.

## 4. The third four-vertex question, $(t,m)=(2,1)$ (C, partial)

(State after round three: the canonical form was not ported to C++. Of the 14 cases of `w21h.py 1` only the first
finished (section 8); the second, $f_1^+$, did not finish in 65 minutes and was stopped, so the estimate of 100 s
per case in section 8 is wrong and the question is where section 8 leaves it.)

$w=u_4u_2^2u_0u_1^{-1}$; its class commutes modulo $\gamma_3$ with the node $n_3=e_2-e_3+e_4$ only, and
$|C_R(w)|=5^{10}$ (`w21.py`). Burnside-Pentagon shows that no conjugate of $u_i$ or $f_i^\pm$ commutes with $w$.
A chain $w - c' - f'$ needs $c'\in C(w)$ of class a multiple of $n_3$ ($4\cdot5^9$ candidates).

- For the conjugates $f'=QfQ^{-1}$ of $u_3,f_1^\pm,f_0^\pm,f_3^\pm$ by the 341 words $Q$ of at most two syllables,
  $C_R(w)\cap C_R(f')$ never leaves $\gamma_6(R)$ (`w21.py 2`, using `twisted.fix_in`).
- Of 600 random $c'$ (`w21b.py`), 475 have $|C_R(c')|=5^{12}$, 103 have $5^{13}$, and 22 have $5^{15}$ with the
  depth profile of $C_R(s)$ and classes spanning the whole plane of $n_3$. These 22 are not conjugate in $\Gamma_R$
  to a power of $u_0$ or $f_3^\pm$, also after multiplying by a power of the central $x_{34}$ (`w21c.py`,
  `w21d.py`). What they are is **not understood**.
- Side fact (`subgroup.py`, `w21d.py`): $|\langle b,aba^{-1}\rangle_R|=5^{14}$ while $|\mathrm{Fix}_R(\sigma)|=5^{15}$;
  the extra fixed point of the shear has weight 8.

## 5. A larger proof calculus is confined too (C + a short argument)

A presentation: $\tilde G=\langle a,s\mid a^5,\ s^5,\ [s,a^{-1}sa],\ k^5$ for every word $k$ with $s$-exponent sum
$0\rangle$. (With $\hat b=a^{-1}s^{-1}as$ the relation says $s$ commutes with $\hat b$, so $sas^{-1}=a\hat b^{-1}$;
the words of $s$-sum 0 form $\langle a,\hat b\rangle$, of exponent five, which maps onto and from $B$.)
In it $J_m=(a^2sa^{-1}s^{-m}a^{-2}sas^m)^5$.

Two rules produce elements of order five outside $B$ from known ones:

- **(C)** if $c^5=1$, $\deg c\ne0$, then every element of $C(c)$ has fifth power 1 (the lemma of Burnside-Pentagon);
- **(E)** if $a'\in B$, $s'^5=1$ and $[s',a'^{-1}s'a']=1$, then $a\mapsto a'$, $s\mapsto s'$ is an endomorphism
  $\psi$ of $\tilde G$ (the relators $k^5$ go into $B$), so $\psi(\omega)^5=1$ whenever $\omega^5=1$.
  The automorphism $\Phi$ of Burnside-Pentagon is the case $a'=aba$, $s'=f_0^+$.

On classes, with $U^{ab}=\mathbb F_5[t]/(t^5-1)$, $u_i\mapsto t^i$: if $a'\in a^jN$ then
$\psi_*(v)=v(t^j)\cdot\xi'$ with $\xi'$ the class of $s'$, and the hypothesis of (E) forces
$\delta(\xi',t^j\xi')=0$. `endo_coarse.py` checks: for $j\ne0$ the only classes with $\delta(\xi',t^j\xi')=0$ are
the multiples of the ten nodes, and the set of 700 classes of the big component is closed under all these maps;
for $j=0$ the image has classes that are multiples of $\xi'$. Together with §2:
**the closure of the conjugates of $u_i$ under (C) and (E) never reaches a class of an exceptional line.**
So $J_2$ and $L_{47}$ are out of reach of every argument of this kind, not only of the helper.

## 6. How many questions live above an exceptional line? (C / N)

Above the class of $g_2$ the elements of $U_R$ are $g_2h$, $h\in\gamma_2(U_R)$ ($5^{29}$ of them).

- `census.py` (N, 3,000 random $h$): 589 have order five (the expected $1/5$); of these 472 have
  $|C_R|=5^9$ inside $\gamma_4(R)$ like $g_2$ ("poor") and 117 have $|C_R|=5^{10}$ with an element outside
  $\gamma_2(R)$ ("rich"). If the proportions are exactly $4/5$ and $1/5$, the counting
  $|{\rm class}|=5^{35}/(5\,|C_R|)$, spread over the five rotations of the class, gives
  **500 poor and 625 rich conjugacy classes of $\Gamma_R$ above each class on a line.**
- `twisted.canonical` gives a canonical representative of a conjugacy class (checked against the conjugacy test on
  random pairs). `autos.py` implements the endomorphisms of rule (E); $\Phi$ has order 20 on $\Gamma_R$, and
  $\psi_f$ ($a\mapsto af$, $s\mapsto s$ for $f$ fixed by the shear) with $f=aba^{-1}$ is the partial conjugation
  $u_1\mapsto u_1^{u_4}$, $u_2\mapsto u_2^{u_4}$ of the pentagon.
- `orbit.py` (C): the class of $g_2$ under conjugation by $s$, six $\psi_f$ and their conjugates by $\Phi,\Phi^2,
  \Phi^3$ (14 automorphisms that act trivially on $U^{ab}$) has an orbit of **25** conjugacy classes of $R$.
  So the automorphisms known today tie $J_2$ to a small part of the poor classes above its own class: there are many
  words $N_{g_2}(h)=(g_2h)^5g_2^{-5}$, all trivial in $R$, about which a decision of $J_2$ says nothing visible.
- Rich elements come in abelian pairs $\langle x,d\rangle$ with $d\in N=U_0$ of class the degree-0 direction of the
  plane; the powers $xd^j$ run over all five points of the line. `pair1.py` is one such pair whose commutation
  holds in $B$. Poor elements ($g_2$, the $L_{47}$ element) are in no such pair.

## 7. A calibrated search on the whole family (C for the runs, no evidence for the conclusion)

`saturate.cpp` is `burnside-infinity/j2/search/Saturate.cpp` (codex-2f29) with the starting minimum taken from the
input. **Reading the arguments (corrected in round three):** the first argument bounds only the roots of the
*starting* insertions; the moves themselves use the fifth power of any root of up to half the cap. Wherever this
section says "roots up to $n$" read "starting roots up to $n$, any root in the moves". A sixth argument, added in
round three, bounds the roots in the moves (section 17). Calibration: `saturate 8 50 1 1 4000000` on $J_1$ reaches the empty word after 1,397 queued words
(seed $b^5$ at cut 15, then moves that may lengthen the word up to 50 letters). On $J_2$ the same program was run by
codex-2f29 with roots up to 12 and cap 66 without going below 42.

`census2.py n` lists every $ws^k$ with $|w|\le n$ above an exceptional line with fifth power 1 in $R$, by distinct
cyclic fifth power. For $n=10$: **410 words**, of lengths 42 to 81; those of at most 58 letters are all poor; the
shortest rich ones have 62 letters (6 words), and 6 words have a centralizer of order $5^{11}$ (lengths 69, 70).

The census in $\Gamma_R$ (`census_orbits.py census10 70 2`, C): the 308 words of at most 70 letters are 64 conjugacy
classes of $\Gamma_R$, which the automorphisms $\Phi$, $a\mapsto a^{-1}$, $s\mapsto s^2$, two $\psi_f$ and
$\Phi\psi\Phi^{-1}$ (closed two steps deep) join into **16 groups**:

| words | shortest | point | $w$, $k$ | $\lvert C_R\rvert$ |
|---|---|---|---|---|
| 122 | 42 ($J_2$) | 30314 | `aaabABBAbA`, 2 | $5^9$ |
| 130 | 47 ($L_{47}$) | 40214 | `aaabABAbA`, 3 | $5^9$ |
| 4 | 62 | 44021 | `aabAABaBAB`, 3 | $5^9$ |
| 6 | 62 | 21440 | `AABaBaBABa`, 4 | $5^{10}$ |
| 8 | 62 | 14402 | `abAABabABa`, 3 | $5^{10}$ |
| 2, 2, 2, 2 | 67 | 14402, 21440, 34130, 34130 | | $5^9,5^{10},5^{10},5^{10}$ |
| 8, 4, 4, 4, 4 | 69 | | | $5^9$ or $5^{10}$ |
| 2, 4 | 69 | 24244, 42442 | `AABABaBaaB`, 4; `AABAbaBaab`, 2 | $5^{11}$ |

**What this does and does not say.** Two words in one group have conjugate roots *in $\Gamma_R$* up to a known
automorphism; in $B$ that is no relation between the words (the conjugacy is only modulo $M$). It is a statement in
the other direction: two words in *different* groups are not related by these automorphisms, even modulo $M$. So
besides $J_2$ and $L_{47}$ there are at least three more independent-looking shortest questions of 62 letters, two of
them rich, and two with a centralizer of order $5^{11}$ at 69 letters. The paper's "three four-vertex questions" are the
shortest members of a family that keeps producing new classes.

Search (`saturate.cpp`, widened here to 120 letters; with the old 76-letter version the counts agree exactly on
$J_1$ and on one 62-letter word):

- all 72 words of at most 60 letters above line 0 from `lines.py 5` (`zoo_words.py`), roots up to 3, cap 62,
  exhausted: 36 stop at 42 letters and 36 at 52. Roots up to 8, cap 68: the first six ran into the limit of
  20,000,000 expansions at 42 letters; stopped.
- the three 62-letter words, roots up to 7: cap 76 exhausted (41,268; 135,876; 16,575 words expanded): minima
  62, **60**, 62. Cap 86, 6,000,000 expansions (not exhausted): the same minima. The rich word
  `AABaBaBABa`$\cdot s^4$ has a 60-letter relative; nothing shorter.
- Fingerprints (the table of sizes reached with roots up to 4, cap 60) split the 202 census words of at most 58
  letters into 59 kinds, so the bounded move graph does not even connect the words that $\Gamma_R$ says are related.

No evidence either way: the same search needs cap 50 for $J_1$, whose proof is known.

## 8. The $(2,1)$ question, continued (C / N)

With $w=u_4u_2^2u_0u_1^{-1}$ and $c'\in C_R(w)$ of class $3n_3$, "special" when $|C_R(c')|=5^{15}$:

- `w21e.py`, `w21f.py`: no special $c'$ is conjugate in $\Gamma_R$ to a power of $u_i$ or $f_i^\pm$, also after
  multiplying by the centre $\langle x_{34}\rangle$; the conjugacy to $f_3^\pm$ first fails in layer 7 (layer 6 for
  the $5^{12}$ kind). $C_R(c')$, $C_R(s)$, $C_R(f_3^+)$ all have a derived subgroup of order $5^{12}$: the
  centralizer does not tell a special element from a node.
- `w21g.py`: the specials are several conjugacy classes (1 of 5 sampled conjugate to the first). In $C(f)$ for a
  node $f$, the elements of the class of $c'$ show the same three centralizer orders $5^{12},5^{13},5^{15}$.
- `w21h.py` (exact depth-first search with pruning by truncated conjugacy; both controls correct): no conjugate
  of $u_3$ in the coset $c'^2C_R(c')$ for the first special (4,581 branches). The other 13 cases were not run
  (100 s each, and the search covers one coset of one special at a time): **the $(2,1)$ question in $\Gamma_R$ is
  still open**, with one path through $u_3$ excluded.

## 9. What the picture is

1. **Why $J_1$ is easy.** Its root $g_1$ has a centralizer that leaves $\gamma_2$: it commutes with
   $C=u_2u_1^{-1}u_0$, of nonzero degree and order five, already as words. Rule (C) then gives $g_1^5=1$. In the
   coarse commuting graph of the 800 classes on the Segre cubic, $g_1$ is in the component of 700 classes that
   contains the ten nodes.
2. **Why $J_2$ resists every such proof.** Its class lies on one of five lines (20 classes each) that the coarse
   graph isolates. Whatever commutes with $g_2$ in $\Gamma_R$ lies in $\gamma_4(R)\langle g_2\rangle$: no helper
   exists, of any length. The endomorphism rule (E) does not help either: the 700 classes are closed under every
   endomorphism of the kind $a\mapsto a'$, $s\mapsto s'$ on classes (`endo_coarse.py`).
3. **The family.** Above each of the 100 line classes there are (N) about 500 poor and 625 rich conjugacy
   classes of order-five elements of $\Gamma_R$; each gives a word that is 1 in $R$ and that no known rule reaches.
   Rich ones come with a commuting partner in $N$, which ties the five points of a line together (`pair1.py`: the
   commutation holds in $B$ for one pair, by 8 fifth-power moves). $J_2$ and $L_{47}$ are poor. The known
   automorphisms move the class of $g_2$ through 25 classes of $R$.
4. **What a proof of $J_2=1$ would need:** a relation that is not a consequence, in the bounded sense tried, of
   fifth powers of short roots (exhausted: starting roots up to 12, any root in the moves, cap 66, by codex-2f29; no centralizing word of pentagon
   length at most 5 outside $\langle g_2\rangle$, `collide`), and not of rules (C), (E).
   **What a disproof would need:** a group with $a^5=s^5=[s,s^a]=1$, exponent five on the kernel of the degree,
   in which $g_2$ has order 25. Rules (C) and (E) only ever produce order-five elements above the 700 classes (which elements above them
   they reach was not determined here), and say nothing above the 100 line classes.
   The sharpest form found: *is there one element of $\tilde G$ above an exceptional line, of order five in
   $\Gamma_R$, whose order in $\tilde G$ is known?* Not one is known today, in either direction; by the census
   of section 7 the candidates are many and the known symmetries relate few of them.

# Second round: the disproof side

## 10. Which way, and what a proof must be

**Belief.** I think $J_2\ne1$, with no more than moderate confidence, and for one reason only: I think $B$ is
infinite, and then $M=\ker(B\to R)$ is an infinite perfect group in which nothing known forces a particular short
word to die; every search for a certificate of $J_2=1$ (here and by codex-2f29) has failed while the same searches
find the certificate of $J_1$. Nothing in the first round is evidence for $J_2\ne1$ beyond that: the isolation of
the five lines says that two proof rules do not apply, not that the words are nontrivial.

**The two directions are not symmetric.** $J_2=1$ has a finite certificate if true. $J_2\ne1$ implies that $B$ is
infinite, so *any* proof of $J_2\ne1$ contains a proof that $B(2,5)$ is infinite. There is no shortcut through
"assume $B$ finite": then $B=R$ and $J_2=1$. So the statement to prove is at least the Burnside problem for exponent
five, and the object to build is an infinite group of exponent five (or enough of one).

**What cannot work, exactly** (each used below):

1. A finite quotient of $\tilde G=B\rtimes\langle s\rangle$: the image of $B$ is a finite group of exponent five, so
   the quotient factors through $\Gamma_R$, where $g_2$ has order five.
2. An abelian, nilpotent or solvable invariant of $M$: $M$ is perfect ($B/[M,M]$ is finitely generated, of exponent
   five and abelian-by-finite, so finite, so a quotient of $R$).
3. A finite quotient of a subgroup of finite index of $B$: its kernel contains a normal subgroup of finite index of
   $B$, which contains $M$.
4. A linear representation of bounded degree of anything of finite index: finitely generated linear groups of
   bounded exponent are finite (Burnside).

**What can work.** Write $G_L=\langle a,b\mid k^5\ (|k|\le L)\rangle$, so $B=\varinjlim G_L$. Then
$$J_2\ne1\text{ in }B\iff J_2\ne 1\text{ in }G_L\text{ for every }L .$$
For a fixed $L$ the right-hand side *can* have a finite witness: a finite group generated by $a,b$ in which the
words of length at most $L$ have order five and $J_2\ne1$. Such groups are not of exponent five, and none of the
four limits applies to a single $L$. A proof of $J_2\ne1$ is a family of such witnesses for all $L$ (by limit 4 the
family cannot be linear of bounded degree; by sections 11 and 12 it cannot consist of 5-groups).
The other kind of object that escapes the limits is a finite quotient of a subgroup of **infinite** index of $B$;
the star subgroup $H$ of `research/burnside-star` (section 13) is a candidate, **if** it has infinite index, which
is not known even when $B$ is infinite (`burnside-star/rank/FixedSection.md` leaves the finite-index case open).

## 11. The 5-quotient tower of $G_L$ (C: `pq.cpp`)

`pq.cpp` is a small 5-quotient algorithm that starts from the presentation of $R$: one step adds a central tail of
order five to every relation that is not a definition, solves the consistency relations, divides by the fifth
powers of the words of length at most $L$, and keeps what survives. Level 1 is the largest quotient of $G_L$ that
is a central extension of $R$ by an elementary abelian group, and so on up the lower exponent-5 central series.
Checks: the consistency rank 530 of 563 tails agrees with an independent Python version (`cover.py`); the kernel
$K=M_F/[M_F,F]M_F^5$ of the 5-cover of $R$ has **dimension 33**; with all roots of length at most 7 nothing survives
(as it must: the fifth powers span $K$).

| $L$ | roots | new generators at levels 1, 2, … | test words |
|---|---|---|---|
| 3 (shear-closed) | 220 | 23 | all five not 1 |
| 4 | 128 | 20, 8, 12, … (not run further) | all five not 1 at level 1 |
| 5 | 372 | 10, 2, 4, 2, 4, 0 | $J_1,J_2,L_{47}$ not 1 at level 1; $E_-$ not 1 at level 3; $E_+$ not 1 at level 4 |
| 6 | 1,104 | 1, 0 | $E_\pm,J_1,J_2,L_{47}$ all 1 |
| 7 | 3,292 | 0 | all 1 |

**Proved by these runs** (finite computations, each a finite 5-group given by a consistent presentation):

- **$J_2$, $L_{47}$, $E_+$, $E_-$ (and $J_1$) are not consequences of the fifth powers of the words of length at
  most 5**, whatever the length of the derivation: they are not 1 in a finite 5-group of order $5^{44}$
  ($5^{50}$, level 3, for $E_-$; $5^{52}$, level 4, for $E_+$) in which all those fifth powers are 1. For $J_2$ this extends the small-cancellation result
  of `burnside-star/notes/Geometry.md` (roots of length at most 2) to length 5.
- **The largest finite 5-quotients of $G_5$, $G_6$, $G_7$ have orders $5^{56}$, $5^{35}$, $5^{34}$** (the last is
  $R$). All five test words are 1 in the last two. (When a level adds no generator the tower has ended: a larger
  finite 5-quotient would contain a proper central extension of the last one by a group of order five.)
- **A witness that tells $J_2$ from $J_1$.** Add to the relators of $G_5$ the 23 roots of the Lean certificate of
  $J_1$ (`research/burnside-5/Burnside5/Tools/J1.lean`, lengths 5 to 43). The tower becomes 9, 2, 4, 1, 2, 0: a
  finite 5-group of order $5^{52}$ in which the fifth powers of all words of length at most 5 and of the 23 roots
  are 1, hence $J_1=1$, and in which **$J_2\ne1$** (it first appears at level 5; $L_{47}$ and $E_-$ at level 3).
  So $J_2$ is not a consequence of $J_1=1$ and the fifth powers of the words of length at most 5.
  At level 1 the three words $J_1,J_2,L_{47}$ die together when the 23 roots are added (one new dimension):
  modulo $[M_F,F]M_F^5$ and the short fifth powers they are proportional. The separation is deeper.
  **The mirror run:** with $J_2$ itself as the extra relator the tower is again 9, 2, 4, 1, 2, 0, and now $J_1\ne1$
  at level 5 ($L_{47}$, $E_-$ at level 3, $E_+$ at level 4). So in the world of $G_5$ the two words are perfectly
  symmetric: neither follows from the other, with the same numbers. The witness shows that $J_2$ is independent of
  $J_1$ there; it is not evidence that $J_2$ behaves differently from a word that is 1 in $B$.

**The control, and what it means.** $J_1$ behaves exactly like $J_2$ in this table, and $J_1=1$ in $B$. So the table
is not evidence about $B$: it is a statement about $G_5$. It is also the end of this road:
**no finite 5-group can show that a word that is trivial in $R$ and in the kernel of the character $\lambda$ (§17)
is not a consequence of the fifth powers of the words of length at most 6.** (The largest finite 5-quotient of
$G_6$, of order $5^{35}$, still separates the witness $\delta$, on which $\lambda\ne0$.) From $L=6$ on, a witness for $J_2\ne1$ in $G_L$ has to be a finite group that is not a
5-group, or an infinite one. This is the exact place where the tower of finite 5-groups breaks.

## 12. Past the 5-groups: quotients $S\wr C_5$ (C: `nonp.py`)

A finite quotient $Q$ of $G_L$ that is not a 5-group has a chief factor that is not a 5-group: a nonabelian one, or
an elementary abelian $p$-group with $p\ne5$ (the second kind is treated in section 16; an earlier version of this
paragraph excluded it by a wrong argument: the extension splits, but the two generators need not lie in one
complement, as in the Frobenius groups $F_q\rtimes C_5$). The simplest shape of the first kind is
$Q\le S\wr C_5$: a homomorphism from $N_L$ (the normal closure of $b$, generated by $b_i=a^iba^{-i}$) to a group $S$.
`nonp.py L n` lists all of them for $S=A_n$ (Reidemeister–Schreier rewriting of the relators, exhaustive search).

- $A_5$: for $L=2,3$ there are homomorphisms with $J_2\mapsto\ne1$ (225+450 and 145+260 tuples), and as many with
  $J_1\mapsto\ne1$. For $L=4,5,6$ only the 868 tuples with cyclic image remain: nothing.
- $A_6$ and $A_7$, $L=6$: 4,588 and 15,748 nontrivial tuples, exactly the number of tuples with cyclic image and
  product 1 ($125+36\cdot124$ and $125+126\cdot124$): nothing.

So the first witnesses beyond 5-groups, if they exist for $L=6$, are not this small.
- Direct quotients inside $A_n$, $n\le 8$ (`nonp0.py`): no pair of elements of order five that do not commute has
  all words of length at most 3 of order 1 or 5.

## 13. The five lines and the star subgroup are the same object (C: `star_lines.py`)

`research/burnside-star` works with $D=u_2$, $P=u_4b^{-2}$, $v=PD^{-1}\in B$, $v_i=D^ivD^{-i}$, $H=\langle
v_0,\dots,v_4\rangle\le B$ and $S_k=\prod_jv_{kj}=(vD^k)^5$; it knows $S_{\pm1}=1$ in $B$, $S_2=a^{-1}J_2a$,
$S_{-2}\sim L_{47}$. In the pentagon picture the elements $vD^k$ have classes $(3,2,k-1,0,1)$ in $U^{ab}=F_5^5$: an
affine line through the class of $v$ in the direction of the node $e_2$. Computed:

| $k$ | class | above an exceptional line | $\lvert C_R\rvert$ | conjugate in $\Gamma_R$ to |
|---|---|---|---|---|
| 1 | 32001 | no | $5^{10}$ | |
| 2 | 32101 | yes (line 0, point 41303) | $5^9$ | $g_2$ |
| 3 | 32201 | yes (line 2, point 14402) | $5^9$ | the root of $L_{47}$ |
| 4 | 32301 | no | $5^{10}$ | |

So "$k=\pm1$ known, $k=\pm2$ open" in the star notes and "$g_2$ and the root of $L_{47}$ lie above exceptional
lines" are the same statement. What each picture sees that the other does not:

- The pentagon picture sees **all** elements of nonzero degree at once (800 classes, 100 on the lines, the
  census of section 7), and proves that two general rules never reach the lines. It says nothing about why.
- The star picture takes **one** such element, written as $vD^k$ with $D$ of known order five, and studies the
  subgroup $H$ that the conjugates of $v$ generate. If $H$ has infinite index in $B$ (not known, even if $B$ is infinite: the
  finite-index case is open in `burnside-star/rank/FixedSection.md`), its finite quotients are not limited by $R$ (limit 3 of section 10 does not apply): $J_2\ne1$ would follow from a
  homomorphism of $H$ onto the Heisenberg group with $(v_0,\dots,v_4)\mapsto(X,1,Y,Y^{-1},X^{-1})$
  ("$\lambda^\star$ descends", $d=5$); $B$ infinite already from $d\ge4$. Its characters $\lambda,\lambda^\star$ live
  on $U=\ker\chi\le H\le B$, in degree zero; they are not functions on the classes of $F_5^5$.
- The same construction exists for every element $y$ above a line and every node element $D'$:
  $y=v'D'^k$, $H'=\langle D'^iv'D'^{-i}\rangle$, $y^5=\prod_j v'_{kj}$. The star subgroup is the instance for $g_2$.

**The star subgroup in the finite quotients of $G_L$** (`pq ... star`; in $R$ it reproduces codex's
$\lvert H_R\rvert=5^{12}$ with lower central ranks 4, 3, 4, 1):

| quotient | order | $\lvert H\rvert$ | lower central ranks of $H$ | $S_1$ | $S_{-1}$ | $S_2=J_2^a$ | $S_{-2}$ |
|---|---|---|---|---|---|---|---|
| $R$ ($L\ge7$) | $5^{34}$ | $5^{12}$ | 4 3 4 1 | 1 | 1 | 1 | 1 |
| top 5-quotient of $G_6$ | $5^{35}$ | $5^{13}$ | **4 4 4 1** | 1 | 1 | 1 | 1 |
| level 1 of $G_5$ | $5^{44}$ | $5^{14}$ | 4 4 4 1 1 | 1 | not 1 | not 1 | not 1 |
| top 5-quotient of $G_5$ | $5^{56}$ | $5^{19}$ | 4 4 4 5 2 | 1 | not 1 | not 1 | not 1 |
| top 5-quotient of $G_5$ + the roots of $J_1$ | $5^{52}$ | $5^{15}$ | 4 4 4 2 1 | 1 | not 1 | not 1 | not 1 |
| level 1 of $G_4$ | $5^{54}$ | $5^{19}$ | 4 4 5 5 1 | not 1 | not 1 | not 1 | not 1 |

Two things to take from it.

1. In the largest finite 5-quotient of $G_6$ the second rank of $H$ is 4, not 3: **$\lambda$ descends on $G_6$**, and
   the single generator that this quotient has beyond $R$ is exactly what carries it. The fifth powers of 560 of
   the 2,188 cyclically reduced words of length 7 are not 1 there (the first: `abaBBAb`, `abaBBAB`); these are the
   relators that bring $d$ from 4 down to 3 in every finite quotient. In $B$ the same relators are present, so
   $d\ge4$ in $B$ needs $H$ to be of infinite index in an essential way: no finite quotient of $G_L$, $L\ge7$, that
   is a 5-group can show it.
2. In the quotients of $G_5$ where $J_2\ne1$, the element $S_2$ lies in $\gamma_4(H)$ (in $\gamma_5(H)$ at level 1),
   and $d=4$ there. **In these approximations $J_2$ does not survive through
   the class-two quotient of $H$** (the $\lambda^\star$ mechanism, which needs $d=5$); it survives deep inside
   $H$. If that is also the situation in $B$, the route "$\lambda^\star$ descends $\Rightarrow J_2\ne1$" proves
   nothing about $J_2$, while "$\lambda$ descends $\Rightarrow B$ infinite" is untouched. This is evidence from
   $G_5$ only.

## 14. A form of $J_2$ in ordinary letters, from the owner's transcript (C: `stride.py`)

The transcript of a chat with another model, supplied by the owner, was checked as an input.
With $c=aba^{-1}b^{-1}$ and $X(k)=ab^kcb^{-k}a^{-1}$, using only $b^5=1$: $X(0)X(1)X(2)X(3)X(4)=1$,
$(X(k)b^{-1})^5=\prod_jb^{-j}X(k)b^j$, and
$$J_2=\prod_{j=0}^{4}b^{-j}X(3j)\,b^{j}=(X(0)b^{-1})(X(3)b^{-1})(X(1)b^{-1})(X(4)b^{-1})(X(2)b^{-1})$$
**letter for letter** (checked). This is the form "$J_2=\prod_jg_jcg_j^{-1}$, $g_j=b^{-j}ab^{3j}$" of
`burnside-star/notes/Routes.md`. New here: the other strides $P_m=\prod_j b^{-j}X(mj)b^j$, $m=1,2,4$, are 42-letter
words that are **not** trivial in $R$; only stride 3 (and the fifth power $m=0$) is. The transcript's list of what
cannot detect $J_2$ (finite, nilpotent, solvable, linear) agrees with section 10; its first claim, that
$J_2\ne1$ would not give infinitude, was wrong and it withdrew it. Its two suggestions (diagrams over fifth powers,
actions on rooted trees) are the kinds of object discussed in section 15.

## 15. Where the proof attempt stands

**Statement attempted.** $J_2\ne1$ in $B(2,5)$; for the family: no element of $\tilde G$ above an exceptional
line has order five. Equivalent form used: $J_2\ne1$ in $G_L$ for every $L$.

**How far it got.**

| $L$ | $J_2\ne1$ in $G_L$ | by |
|---|---|---|
| $\le2$ | proved (infinite order) | small cancellation, codex-2f29, `burnside-star/notes/Geometry.md` |
| $\le5$ | **proved here** | a finite 5-group of order $5^{44}$ (section 11); also with $J_1=1$ imposed, order $5^{52}$ |
| 6 | **open** | no finite 5-group can do it: the largest one for $G_6$ has order $5^{35}$ and $J_2=1$ in it |
| $\ge7$ | open | the largest finite 5-quotient is $R$ |

**The exact gap.** From $L=6$ on, a witness has to be one of:

1. a finite quotient of $G_L$ that is not a 5-group (sections 12 and 16). For a nonabelian chief factor: equivalently a
   homomorphism from a subgroup of finite index of $G_L$ onto a group with a nonabelian simple section, nontrivial
   on $J_2$. Searched: $A_5,\dots,A_8$ directly and $A_5,A_6,A_7$ on the subgroup of index five: nothing. A family for
   all $L$ cannot be linear of bounded degree. I know of no construction, and do not know whether $G_6$ has any
   finite quotient outside its 5-quotient of order $5^{35}$.
2. an infinite group: a normal form or a diagram argument for $G_L$. The small-cancellation argument of
   `Geometry.md` breaks when $(a^2b)^5$ is added, at $L=3$; the classical graded method needs exponents far above
   five because a relator $k^5$ overlaps its own shifts in a fifth of its length and more.
3. a finite quotient of a subgroup of infinite index of $B$: the star subgroup, if its index is infinite (open). Section 13: in the approximations
   $G_5$ the word $J_2$ does not survive in the class-two quotient of $H$, so the $\lambda^\star$ form of this
   route may be empty even if $J_2\ne1$; the $\lambda$ form (infinitude without $J_2$) is not affected.

**Sharpest next question.** *Is $J_2=1$ in $G_6=\langle a,b\mid k^5\ (|k|\le6)\rangle$?* It is the first case that
finite 5-groups cannot decide, it has 1,104 relators of length at most 30, and both answers are informative:
"yes" is a certificate of $J_2=1$ in $B$ with roots of length at most 6; "no" needs one of the three kinds of
object above, in the smallest case where it is needed. The bounded searches so far (starting roots up to 12, words up to
66 letters) say only that a derivation, if there is one, is not short.
A second, cheaper one: does $G_6$ have a finite quotient that is not a 5-group?

**Not done in this round.** The $(2,1)$ four-vertex question (task 1): the exact meet-in-the-middle search
`chain.py` is correct on its first levels for the control $g_1$ — $u_1$ but too slow in Python beyond level 6
(the survivors multiply by 25 per level when a chain exists); it needs the canonical form in C++. Certificates of
$J_2$ modulo $\gamma_c(F)$ (task 4): the number of factors is bounded whether or not $J_2=1$, so its growth cannot
decide. `research/burnside-guide/LIMITS.md`, item 3, records this (Nikolov and Segal for finite images) with the
explicit bounds of the deposits: every element of $F^5$ is a product of at most 382 fifth powers in the lower
central completion of $F$ (`research/burnside-5/sources/Burnside-Eighteen.tex`, Theorem "mainlift": 342 in class
24, 382 in the limit; "every two-generator nilpotent group has fifth-power width at most 382"), and 2,689 in row
`burnside-infinity:P9`; both are labelled P, author only, there. What can grow, by the same item, is the total
length of the roots. What was computed instead is the first layer: in $K$ (dimension 33) the
fifth powers of the words of length at most $5,6,7$ span 23, 32, 33 dimensions.
These three numbers say how *long* the roots must be for the first central layer above $R$, which is the quantity
that item 3 leaves free: roots of length 7 are needed for the class-13 layer already (one dimension, the one of
section 13), for every word alike. They say nothing about the number of factors, and nothing about one word rather
than another.

# Third round: $J_2$ in $G_6$

## 16. Quotients of $G_6$ that are not 5-groups (C)

Let $Q$ be a finite quotient of $G_L$ that is not a 5-group, $P$ its largest quotient that is a 5-group (a quotient
of the 5-quotient of section 11) and $N_1$ the kernel of $Q\to P$. A chief factor $N_1/N_2$ of $Q$ is not a 5-group,
so it is either elementary abelian of order prime to 5 or nonabelian.

**Abelian case = abelianizations.** Then the kernel $Y$ of $G_L\to P$ has a quotient of prime order $p\ne5$.
`abel.py` computes $Y^{ab}$ over $\mathbb Z$ exactly (Reidemeister–Schreier through the Cayley complex, Hermite normal
form); `abel_dump.py` + `abel_mod.cpp` compute the rank of the same relation matrix modulo given primes.
Control: for $L=2$ and index 25 the abelianization has free rank 8 ($G_2$ is infinite, as it must be).

| $Y$ = kernel of $G_6\to$ | index | $Y^{ab}$ |
|---|---|---|
| $C_5$ (the degree) | 5 | order $5^4$, rank 4 |
| $R/\gamma_2$ | 25 | order $5^6$, rank 6 (also for $L=3$) |
| $R/\gamma_3$ | 125 | order $5^{12}$, rank 12 |
| $R/\gamma_4$ | 3,125 | finite (full rank modulo $2^{31}-1$); no quotient of order $p$ for the primes $p<400$, $p\ne5$ (see below) |

So $G_6$ has no quotient $A\rtimes P$-like with $A$ an abelian group of order prime to 5 and $P$ a quotient of
$R/\gamma_3$ (exactly), nor of $R/\gamma_4$ for the primes tested. Deeper $P$ (up to order $5^{35}$) are not
covered: a prime can appear in $Y^{ab}$ for a smaller $Y$ only.

**Nonabelian case, one factor.**

- `psl2.py` (exact, all fields at once): a pair of $SL_2$ is given by the traces $x,y,z$ of $a,b,ab$; they are taken
  in $\mathbb Z[\varphi]$ and for each word $w$ the element $e_w=\prod_t(\operatorname{tr}w-t)$, $t\in\{\pm\varphi,
  \pm(\varphi-1),\pm2\}$, must vanish in the field. For $L\ge4$ and each of the 12 irreducible trace triples the
  gcd of the norms of the $e_w$ is a power of 2 or of 5. Characteristic 2 is the group $SL_2(4)=A_5$ (trace 0 is an
  involution there, which the factor $t=\pm2$ lets through), excluded by the exhaustive search; in characteristic
  5 the traces are $\pm2$ and $\operatorname{tr}ab^{-1}=xy-z$ forces the reducible case; a reducible pair in
  characteristic $\ne5$ has abelian image for $L\ge3$ ($ba^{-j}$ is a short word with trivial rotation part).
  **For $L\ge4$ every homomorphism from $G_L$ to $PSL_2(K)$, $K$ any field, has a 5-group as image.**
  (For $L=3$ characteristic 11 survives the test: $PSL_2(11)$ is a candidate there, not examined.)
- `nonp0.py`: in $A_n$, $n\le10$, no two non-commuting elements of order five have all words of length at most 3 of
  order 1 or 5. Hence **$G_3$, and so $G_6$, has no subgroup of index at most 10 except itself and the six of
  index 5.**
- `nonp.py` (round two): no homomorphism of the index-5 subgroup of $G_6$ to $A_5,A_6,A_7$ with noncyclic image.

Not done: low-index subgroups of the index-5 and index-25 subgroups beyond these; the abelianizations of the
preimages of $H$ and of $U=\ker\chi$ (their index in the 5-quotient is $5^{22}$ and $5^{23}$: out of reach of
Reidemeister–Schreier, and the subgroups themselves are not of finite index in $G_6$ as far as anyone knows).

## 17. The direction that $L=6$ misses is exactly $\lambda$ (C)

In $K$ (dimension 33, section 11) the fifth powers of the words of length at most 6 span a hyperplane; the largest
finite 5-quotient $Q_6$ of $G_6$ is the central extension of $R$ by the remaining line $\langle z\rangle$
(`pq` names $z$ as the tail of $[x_{27},x_2]$, a choice of coordinate; canonically $z^4=(abaB^2Ab)^5$).

- **$J_2$ has no component on it:** $J_2$, $J_1$, $L_{47}$, $E_\pm$ are 1 in $Q_6$, and the tower stops there
  (level 2 adds nothing), so there are no further layers to continue in.
- **$z$ is the witness of $\lambda$.** The word $\delta=b_4^{-1}d_0c_1^{-1}c_3c_0d_0^{-1}b_0c_4^{-1}$ of
  `burnside-star/notes/Characters.md` ($\lambda(\delta)=1$, trivial in $R$) is $z^3$ in $Q_6$, in
  $\gamma_2(H)\setminus\gamma_3(H)$. So **$\delta\ne1$ in $G_6$**: a certificate of $\delta=1$ in $B$, if there
  is one, needs a root of length at least 7; and in $Q_6$ the lower central ranks of $H$ are 4, 4, 4, 1 ($d=4$).
- **The relators that kill it** (`q6words.py`). Of the 2,188 cyclically reduced words $w$ of length 7, 560 have a
  fifth power $z^e\ne1$ in $Q_6$: 80 cyclic words with their rotations; $e(w^{-1})=-e(w)$. All 80 have the same
  shape: six syllables, five of length 1 and one of length 2 (`aabABab`, …; 80 of the 128 cyclic words of that
  shape). $e=\pm1$ when the exponent sums $(x,y)$ modulo 5 are $(0,\pm1)$ or $(\pm1,0)$, and $e=\pm2$ for the
  twelve classes $(\pm1,\pm2),(\pm2,\pm1),(\pm2,\pm2)$; no word with sums $(0,0)$, $(0,\pm2)$, $(\pm2,0)$,
  $(\pm1,\pm1)$ contributes. The fifth powers of the other 1,628 words of length 7 are 1 in $Q_6$, so they leave $d=4$ (in this
  quotient; in $G_6$ itself they are new relators and nothing is known).
  Any one of the 560 brings the 5-quotient down to $R$.

What this says for the star program: at the level of finite 5-groups, "$\lambda$ descends" is true for $G_6$ and
false for $G_7$, and the difference is one central element of order five, killed by the fifth power of any of 80
explicit cyclic words of length 7. In $B$ these relators are there. So $d\ge4$ in $B$ requires that $H\cap M$ does
not contain $\delta$ although every finite quotient of $B$ sends $\delta$ to 1 — the same kind of statement as
$J_2\ne1$, for a different word, with $L(\delta)\ge7$ where $L(J_2)\ge6$ (notation of section 18).

## 18. The "$=1$" side in $G_6$, and what the control $J_1$ shows (C)

For a word $w$ that is 1 in $R$ put $L(w)=$ the least $L$ with $w=1$ in $G_L$ ($\infty$ if $w\ne1$ in $B$).
The towers give lower bounds ($L\ge6$ for $J_1,J_2,L_{47},E_\pm$; $L(\delta)\ge7$); a certificate gives an upper
bound.

**Why coset enumeration over $G_6$ itself was not run.** $G_6$ has a quotient of order $5^{35}$, so an enumeration
over the trivial or a cyclic subgroup cannot close, and by section 16 it has no subgroup of index at most 10
except those of index 1 and 5, so there is no small subgroup to enumerate over either. A bounded enumeration is
the bounded move search below. (Todd–Coxeter in the HLT and Felsch forms was therefore not written.)

**The move search inside $G_L$.** `saturate.cpp` now takes a bound on the roots used in the moves (sixth
argument). A move replaces a piece of a fifth power $r^5$ longer than $2|r|$ by its complement; words are cyclic;
a word may grow up to the cap. Controls with roots at most 6: $(abaB^2Ab)^5$ (not 1 in $G_6$ by section 17) stays
at 35 letters, exhaustively at cap 60; a product of four conjugated fifth powers (101 letters) reaches the empty
word.

| word | roots in the moves | cap | result |
|---|---|---|---|
| $J_1$ | $\le4$, $\le5$ | 60 | exhausted, minimum 42 (36,905 and 7,219,720 words) — as it must: $J_1\ne1$ in $G_5$ |
| $J_1$ | $\le6,7,8,9$ | 60 and 64 | limit of 20 and 50 million words reached, minimum 42 |
| $J_1$ | $\le10$ | 60 | **empty word** after 452,666 words |
| $J_2$ | $\le6$ | 68 | **exhausted** (3,372,721 words), minimum 42 |
| $J_2$ | $\le6$ | 80, 92 | limit of 50 million reached, minimum 42 |
| $J_2$ | $\le10$ | 68 | limit of 50 million reached, minimum 42 |

**A certificate for $J_1$ with short roots** (`j1_chain.txt`, checked by `verify_chain.py` through free reduction
only): $J_1$ is a product of 25 conjugates of fifth powers, 24 of roots of length at most 5 and **one** of the
root `baabaBAbAA` of length 10. So
$$6\le L(J_1)\le10,\qquad J_1\in\langle\langle k^5\ (|k|\le5),\ (ba^2bab^{-1}a^{-1}ba^{-2})^5\rangle\rangle .$$
(The Lean certificate has 23 roots of lengths up to 43; this one is shorter in every root but has two more fifth
powers.)

**What is decided about $J_2$ in $G_6$: nothing.** And the control explains why that is the expected outcome
whatever the truth in $B$: $J_1$ is 1 in $B$, yet nothing here decides whether $J_1=1$ in $G_6,\dots,G_9$; the
tower cannot (5-groups stop at $L=6$) and the search does not find it. The two words are indistinguishable by
every exact test available in this range (same tower, mirror towers, both 1 in $Q_6$). The question "is $J_2=1$
in $G_6$" was the wrong sharpening: the right one is the same question for $G_{10}$, where $J_1$ is known to be 1.

**First layer, pointing at roots.** In $K/V_5$ (10 dimensions) $J_1$, $J_2$, $L_{47}$ are proportional
($J_1\equiv J_2^{2}\equiv L_{47}$), and `pq … probe=n` lists the roots whose fifth power lies on that line: 12 words
of length 6 (the rotations of $[a,b^2]$ = `abbABB` and of its inverse, $(abbABB)^5\equiv J_1^4\equiv J_2^3$) and 28
of length 7.

## 19. One more root: $J_1$ and $J_2$ are fifth powers of short words in the 5-quotient of $G_5$ (C)

The certificate of section 18 says more than $J_1=1$: since 24 of its 25 factors are 1 in $G_5$,
$$J_1\ \text{is conjugate in } G_5 \text{ to } \rho^{\pm5},\qquad \rho=ba^2bab^{-1}a^{-1}ba^{-2}\ (\text{10 letters}).$$
(Replayed directly: `saturate.cpp` in its new meet mode, `SATURATE_MEET=1`, started from $J_1$, $\rho^5$ and
$\rho^{-5}$ with roots at most 5, finds a common cyclic word at cap 56.) So the question for $J_2$ can be put in
the same form: **is there a word $y$ with $J_2$ conjugate to $y^{\pm5}$ in $G_5$?** A positive answer is a
certificate of $J_2=1$ in $B$.

**The necessary condition in 5-groups, exactly.** Let $Q_5$ be the largest finite 5-quotient of $G_5$ (order
$5^{56}$, section 11). `pq … probe=n` finds the words $y$ of length $n$ (up to rotation and inversion) whose fifth
power lies on the line of $J_2$ in the first layer above $R$ — a necessary condition, because the first layer is
central ($J_1$, $J_2$, $L_{47}$ span the same line there). `pq … closure=<file>` then computes the normal closure
of $y^5$ in $Q_5$, tests which test words lie in it, and whether a test word is conjugate in $Q_5$ to a power of
$y^5$ (the conjugacy class is enumerated).

| length of $y$ | words | $y^5$ on the line | $J_1\in\langle\langle y^5\rangle\rangle$ | $J_2\in\langle\langle y^5\rangle\rangle$ | $L_{47}\in\langle\langle y^5\rangle\rangle$ |
|---|---|---|---|---|---|
| 6 | 66 | 1 | 0 | 0 | 0 |
| 7 | 158 | 2 | 0 | 0 | 0 |
| 8 | 418 | 3 | 0 | 0 | 0 |
| 9 | 1,098 | 12 | 0 | 0 | 0 |
| 10 | 2,968 | 24 | 2 | 0 | 0 |
| 11 | 8,054 | 84 | 4 | 0 | 0 |
| 12, 13 | 83,507 | 1,081 | 56 | **22** | 0 |

- The closures have order 5 or $5^4$. The normal closures of $J_1$, $J_2$, $L_{47}$, $E_-$ in $Q_5$ have order
  $5^4$ and that of $E_+$ order $5^3$; they are five different subgroups.
- Consequences that are theorems about finite 5-groups: **$J_2$ is not a consequence of the fifth powers of the
  words of length at most 5 together with the fifth power of one word of length at most 11** (for $J_1$: at most
  9), and $L_{47}$ not with one word of length at most 13.
- **$J_2$ passes the test at lengths 12 and 13.** For 22 words $y$, $\langle\langle y^5\rangle\rangle=\langle\langle
  J_2\rangle\rangle$ in $Q_5$, and $J_2$ is conjugate in $Q_5$ to $y^{5c}$: $c=\pm2$ for 20 of them and
  $c=\pm1$ for two,
  $$y_1=a^{-2}b^{-1}a^{-2}ba^2b^{-1}a^2b^2=[a^2,b^{-1}a^2b]\,b,\qquad y_2=a^{-2}b^{-1}a^{-2}b^2a^2b^{-1}a^2b$$
  (13 letters; $J_2\sim y_1^5$, $J_2\sim y_2^{-5}$ in $Q_5$). The same test gives $c=\pm1$ for all seven roots of
  $J_1$, among them $\rho$, for which the conjugacy is true in $G_5$.

So the finite 5-groups, which separated $J_2$ from $J_1$ for one extra root of length at most 11, stop doing so at
length 13. This is the first test in this folder in which $J_2$ behaves like the word that is known to be trivial; what it
is worth is weighed at the end of this section. The "$=1$" side has a concrete target,
$$J_2\ \sim\ \bigl([a^2,b^{-1}a^2b]\,b\bigr)^{5}\quad\text{in } G_5\ ?$$

**Where the roots come from** (`helper_roots.py`, in $\Gamma_R$). $J_1=g_1^5$ and $g_1$ commutes with its helper
$C_1=(a^{-1}b^{-1}a)s$ of order five, so $z=g_1^iC_1^j$ with $2i+j\equiv0$ is an element of $B$ with $z^5=J_1^i$.
Four of the seven roots of $J_1$ of length at most 11, among them $\rho$, are conjugate in $\Gamma_R$ to
$g_1C_1^3$ or $g_1^4C_1^2$: the single root of $J_1$ **is** the helper. For $J_2$ this mechanism does not exist
(section 1: an element of $R$ of the form $g_2^ih^j$ with $h$ commuting with $g_2$ lies in $C_R(g_2)$ and has
trivial fifth power). So $y_1$ is a root of another kind, and the conjugacy $J_2\sim y_1^5$ in $Q_5$ has no
explanation in $\Gamma_R$; it may be an accident of the 5-quotient. All centralizers $C_R(y)$ of these roots have
order $5^9$, like $C_R(g_2)$.

**The search for the conjugacy in $G_5$** (`SATURATE_MEET=1 saturate 5 <cap> 1 1 <limit> <P>` on the three words
$J_2$, $y_1^5$, $y_1^{-5}$; moves with roots at most $P$; the control $J_1$, $\rho^{\pm5}$ meets at cap 56, $P=5$):

| $P$ | cap | result |
|---|---|---|
| 5 | 68, 72, 76, 84 | exhausted (0.7, 1.2, 2.7, 42.8 million cyclic words), no meeting |
| 5 | 92 | limit of 58 million words reached, no meeting |
| 6 | 72, 78 | limit reached, no meeting |
| 9 | 72 | limit reached, no meeting |

The component of $y_1^{\pm5}$ is tiny (256 words at cap 72): the 65-letter word is rigid under short roots, so
this is in effect a one-sided search from $J_2$.

**The control that calibrates this** (same program, $J_1$ against $r^{\pm5}$ for each of its seven roots $r$ of
length at most 11, moves with roots at most 5):

| root $r$ | helper product in $\Gamma_R$ | result |
|---|---|---|
| `baabaBAbAA`, `AABaaBabAB`, `AAAbaBAbAAb`, `AAABabABAAB` | yes | meeting at cap 56 |
| `AABAbaBaaB`, `AAAbAAbABab`, `AAABAABAbaB` | no | exhausted at caps 56 and 60 (7.3 and 7.7 million words), limit at 64: no meeting |

So conjugacy in $Q_5$ splits into two kinds. Where the root is a helper product the conjugacy is true in $G_5$
and found at once; where it is not, the search finds nothing, for $J_1$ exactly as for $J_2$. The candidate $y_1$
of $J_2$ is of the second kind. (For $J_1$ the second kind is true in $B$ for the trivial reason that both sides
are 1 there; whether it is true in $G_5$ is not known.) **The single-root test therefore does not shift the
balance**: it shows that the 5-quotient of $G_5$ no longer separates $J_2$ from $J_1$ at root length 13, and that
the only mechanism known to make such a conjugacy real — a helper — is the one that $g_2$ provably lacks.

**What codex-8e3d proved about these two candidates** (pull request 247, `research/burnside-star/rank/Cut.md` and
`Coherent.md` on the branch `codex-8e3d/literal-cuts`; **P** and **C** by that author, read here, not re-derived).

- In $G_4$, even with $J_1=1$ imposed, $J_2$ is conjugate to no fifth power and lies outside the normal closure of
  $y_1^5$ and $y_2^5$ together: an action by a cyclic shift and affine maps over $\mathbb Z[\zeta]$ kills all fifth
  powers of roots of length at most 4, $J_1$ and both $y_i^5$, and sends $J_2$ to a translation of infinite order.
  This is a quotient of $G_4$ that is not a 5-group, of derived length at most three; it does not exist for
  $G_L$, $L\ge5$ (the action violates $(ba^{-2}b^{-1}a^{-1})^5=1$), in agreement with section 16 where nothing
  outside 5-groups is found from $L=4$ on in the families tried there ($PSL_2$, small index; the abelianization
  table of section 16 is for $L=6$).
- A proof of $J_2\sim y_1^5$ or $J_2\sim y_2^{-5}$ in $G_5$ needs at least eleven fifth powers of roots of cyclic
  length five (with further lower bounds for the shorter roots).
- `Coherent.md`: for any family of finite tests one finite list of roots is compatible through all finite
  quotients; no finite test can exclude a literal expression.

Consistency with the runs here. The searches of this section found no expression at all, so they cannot contradict
a lower bound. They are consistent with it in the only way available: the exhausted ranges (cyclic words of at
most 84 letters, roots at most 5) contain no proof, short or long. For scale, the certificate of $J_1\sim\rho^5$
(`j1_chain.txt`) uses 24 short-root moves of which only two have a root of length five (and two of length four),
so a proof for $J_2$ obeying the bound of eleven length-five laws is of a different size from the one that the
meet search finds for $J_1$ at cap 56; the negative runs above say little about proofs of that size. The
5-quotient statement of this section ($J_2\sim y_1^5$ in $Q_5$) and the first item are compatible: $Q_5$ is a
quotient of $G_5$, the affine action is a quotient of $G_4$ only.

**An independent check of the two conjugacies** (codex-8e3d, pull request 249,
`research/burnside-star/rank/StarOrbit.md` on the branch `codex-8e3d/star-orbit`; **P** and **C** by that author,
read here). In a finite quotient of $G_5$ built from the truncated Magnus algebra over $\mathbb F_5$, without a
p-quotient program or the Havas–Wall–Wamsley table, $J_2=(y_1^5)^{aba}=(y_2^{-5})^{ba^{-2}}$ (with
$g^v=v^{-1}gv$), the opposite signs fail, and $J_2$ has exactly 25 conjugates. This agrees with `pq … closure=`
above: the same signs ($c=1$ for $y_1$, $c=4$ for $y_2$) and the same orbit of 25.

- *End states.* The note gives a necessary condition on a conjugator $v$ (an end state in $\mathbb F_5^2$,
  $(3,4)$ for $y_1$ and $(2,1)$ for $y_2$). The meet searches of this section do not enumerate conjugators: they
  work on cyclic words, so they test conjugacy by every conjugator at once and the restriction neither applies to
  them nor would shorten them. A search that fixes a conjugator and looks for the empty word should use it.
- *The two conjugators compatible with the reflection* ($v$ = `baBBabbab` for $y_1$, `baBBa` for $y_2$). For a
  fixed $v$ the question "$J_2^v=y_i^{\pm5}$ in $G_5$" is the same as the conjugacy question, so the runs above
  cover both: no proof within cyclic words of at most 84 letters with roots at most 5. The reformulation of the
  note (fixedness under the reflection of words of 28 and 25 letters on the conjugates of $b$, and in $B$ of one
  14-letter word $d$) has not been run here as a separate search.

# Fourth round: the tower words

## 20. The words $w_d=f^d((ab^2)^5)$ of `burnside-star/rank/Tower.md` in the groups $G_n$

$f(a)=b$, $f(b)=a^{-1}ba$ on $D=C_5*C_5$; $w_d=f^d(ab^2)^5$ has a root of $2^{d+1}+1$ letters
(`abb`, `bAbba`, `AbaBAbbab`, `BAbabABaBAbbabAba`, …). If $w_d\ne1$ in $G_{2^{d+1}}$ for infinitely many $d$ then
$B(2,5)$ is infinite (`Tower.md`). $N_n$ denotes the normal closure in $D$ of the fifth powers of the roots of
length at most $n$, so $G_n=D/N_n$.

**How $f$ acts on the tower (P, elementary).** For a mixed cyclic word $q$ with $\ell$ letters and $s$ syllables,
$f(q)$ has $\ell+s\le2\ell$ letters (`Tower.md` §1), so $f(N_n)\subseteq N_{2n}$ and $f$ induces
$$f_n:G_n\to G_{2n},\qquad w_d=f_{2^d}(w_{d-1}).$$
There is no map in the other direction on the whole of $G_{2n}$ for $n\ge3$ (`Descent.md`: every homomorphism from
the index-five kernel has rank at most one), only the retractions of subgroups of `Tower.md`. Put
$$K_d=(f^d)^{-1}(N_{2^{d+1}})\ \trianglelefteq D,\qquad N_2=K_0\subseteq K_1\subseteq K_2\subseteq\cdots,\qquad
H_d=D/K_d\cong\langle f^d(a),f^d(b)\rangle\le G_{2^{d+1}} .$$
(The chain increases because $f(N_{2^{d+1}})\subseteq N_{2^{d+2}}$.) So the groups $H_d$ form a chain of
quotients $G_2=H_0\to H_1\to H_2\to\cdots$ of one two-generator group, and

> **the statement needed:** $(ab^2)^5\ne1$ in $H_\infty=D/\bigcup_dK_d$; equivalently, for every $d$, the map
> $f_{2^d}:G_{2^d}\to G_{2^{d+1}}$ does not kill $w_{d-1}$. It would follow from: *$f_n$ is injective on the
> subgroup $\langle f^{d-1}(a),f^{d-1}(b)\rangle$ of $G_n$, $n=2^d$*, and it implies that $B(2,5)$ is infinite.

Two remarks on what such an induction is up against.

- In $B$ itself ($n=\infty$) the map $f$ is an endomorphism onto $\langle b,a^{-1}ba\rangle$, a subgroup of the
  normal closure of $b$, which is proper of index 5. If $B$ is finite, $f$ is not injective on $B$, the chain
  $f^d(B)$ strictly decreases until it stabilizes, and $f_n$ must fail to be injective for all large $n$. So
  injectivity of $f_n$ is exactly a finite-stage shadow of infiniteness; it cannot come from a property that
  passes to the limit.
- In finite 5-groups the induction breaks at the second step (computed below): $w_1$ survives in 5-quotients of
  $G_4$, and $w_2=f_4(w_1)$ dies in every finite 5-quotient of $G_8$. So $(S_2)$: "$w_2\ne1$ in $G_8$" forces
  $G_8$ not to be residually a finite 5-group, and is the same kind of statement as "$J_2\ne1$ in $G_6$" for a
  shorter word (45 letters, root of 9).

**The table** (C; `pq hww.txt <n> <levels> plain test=w1:<word> …`). Position in the largest finite 5-quotient of
$G_n$: "level 1" = not 1 in the first central layer above $R$; "1" = trivial at every computed level ($G_3$: two
levels, $G_4$: three, $G_5,\dots,G_8$: the whole tower, of orders $5^{56},5^{35},5^{34},5^{34}$). $T_j=f^{j+1}(D)$,
$D=PQ^{-1}$ with $P$ = `uvvuuvuuuvuuvvu`, $Q$ = `vvvuvuvvvuvuvvv` at $u=a$, $v=b$ are the words of
`research/burnside-factors/Catalogue.md` (codex-2127): $T_j\ne1$ in $B$ if and only if the pair
$f^{j+1}(a),f^{j+1}(b)$ generates an infinite group.

| word | letters | $G_3$ | $G_4$ | $G_5$ | $G_6$ | $G_7$ | $G_8$ |
|---|---|---|---|---|---|---|---|
| $w_1=(ba^{-1}b^2a)^5$ | 25 | level 1 | level 1 | 1 (a relator) | 1 | 1 | 1 |
| $w_2$ (root `AbaBAbbab`) | 45 | level 1 | level 1 | level 1 | 1 | 1 | 1 |
| $w_3$ (root of 17 letters) | 85 | 1 | 1 | 1 | 1 | 1 | 1 |
| $T_0$ | 48 | level 1 | level 1 | level 1 | 1 | 1 | 1 |
| $T_1$ | 84 | level 1 | level 1 | level 1 | 1 | 1 | 1 |
| $J_1$, $J_2$ | 42 | level 1 | level 1 | level 1 | 1 | 1 | 1 |

- $D(a,b)$ and $D(b,a)$ themselves are **not 1 in $R$** (weight 7): they are not test words.
- $T_0,T_1,w_2,J_1,J_2$ all leave the finite 5-groups at the same stage $G_6$; $w_3$ is invisible to them already
  at $G_3$. In particular $w_2$ is 1 in every finite 5-quotient of $G_8$, as `Tower.md` §5 says.
- A certificate of $T_0=1$ in some $G_n$ would prove $\langle b,a^{-1}ba\rangle$ finite, and with the adjacency
  argument of the catalogue $B$ finite: for these words the two directions of the search are both decisive.

## 21. Small simple groups (C: `simple_quot.py`)

A finite quotient of $G_n$ that is not a 5-group and not of the abelian-by-5-group kind of section 16 has a
nonabelian composition factor; the first thing to exclude is a simple quotient. `simple_quot.py` exhausts a group
given by permutations (the order is checked), and for a representative $a$ of each class of elements of order
five and every $b$ of order five not commuting with $a$ finds the largest $L$ with all words of length at most
$L$ of order 1 or 5.

| group | order | largest $L$ reached |
|---|---|---|
| $M_{11}$ | 7,920 | 2 |
| $M_{12}$ | 95,040 | 2 |
| $PSp_4(3)$ | 25,920 | 2 |
| $PSL_3(4)$ | 20,160 | 3 |
| $PSL_3(5)$ | 372,000 | 1 (the 1,100 pairs that pass every word generate 5-groups, inside the Sylow subgroup of order 125) |

With section 16 ($PSL_2(q)$ for all $q$, $A_n$ for $n\le10$): none of these groups is a quotient of $G_4$, hence
of $G_8$.

## 22. Bounded searches for $w_2=1$ in $G_8$ and $T_0=1$ (C for the runs)

`saturate <r> <cap> 1 1 <limit> <P>` (moves with roots of at most $P$ letters; cyclic words up to the cap).
Control: $w_1$ in $G_4$, where it is proved not 1 (`Tower.md`): exhausted at cap 60, stays at 25 letters.

| word | roots | cap | result |
|---|---|---|---|
| $w_2$ (45 letters) | $\le8$ | 56, 64, 72 | exhausted (881; 15,228; 4,219,792 words), stays at 45 letters |
| $w_2$ | $\le6$ | 72 / 80, 88 | exhausted (767,820 words), 45 letters / limit of 55 million reached, 45 |
| $w_2$ | $\le7$ | 80 | limit reached, 45 |
| $T_0$ (48 letters) | $\le6$ | 60, 70 | exhausted (144,765; 41,086,132), shortest form 44 letters |
| $T_0$ | $\le8$ | 60 / 70 | exhausted (144,779), 44 letters / limit of 55 million reached, 44 |
| $T_0$ | $\le10$ | 60 / 70 | exhausted (217,796), 44 letters / limit reached, 44 |

So $w_2$ is not 1 in $G_8$ by any derivation through cyclic words of at most 72 letters, and $T_0$ is not 1 in
$G_6$ through 70 letters. As in section 18 this is no evidence either way: the same kind of search does not find
$J_1=1$ in $G_6,\dots,G_9$. $w_2$ is remarkably rigid (881 words at cap 56).

## 23. One line carries every test word at the first level of $G_5$; $w_2$ is central there (C)

`pq … cand=<name> probe=n` and `closure=` (section 19), aimed at $w_2$ and $T_0$.

- In the first layer above $R$ in the tower of $G_5$ (10 dimensions), **$J_1$, $J_2$, $L_{47}$, $T_0$ and $w_2$ lie
  on one and the same line** ($T_1$ is not 1 there but is off the line; $E_\pm$ are 0). Since $J_1=1$ in $B$, this
  line dies in $B$; the first layer of $G_5$ therefore says nothing about any of them.
- In the whole 5-quotient $Q_5$ (order $5^{56}$) the normal closure of $w_2$ has order 5: **$w_2$ is central of
  order five in $Q_5$**, and for 40 of the 42 roots $y$ of length 6 to 10 on the line, $w_2=y^{5c}$ in $Q_5$
  ($c=\pm1$ for 14 roots of length 9 and 10, $c=\pm2$ for the six roots of length at most 8: `ABBabb`,
  `ABBaBBB`, `ABBBaBB`, `ABaBAbaB`, `ABaBABab`, `ABBBabbb`). The closures of $T_0$, $J_1$, $J_2$, $L_{47}$ have
  orders $5^3,5^4,5^4,5^4$; no root of length at most 10 has $T_0$ in its closure.
- So "$w_2\sim[a,b^2]^{\pm10}$ in $G_5$" passes the 5-group test, and would give $w_2=1$ in $G_6$. The meet
  search (section 19) for $w_2$ against $y^{\pm10}$, each of the six roots, moves with roots at most 5: exhausted
  at caps 64, 72, 80 (up to 1.6 million cyclic words), no meeting.

What this adds to `Tower.md`: its restriction on products for $w_2$ is about roots up to 8; here the 5-quotient of
$G_5$ shows that roots of length 6 alone already produce $w_2$ modulo everything a finite 5-group can see, with a
single root and exponent 10.

# Fifth round

## 24. The two reflection tests of `StarOrbit.md`, and which roots the moves use (C: `reflect_words.py`)

`research/burnside-star/rank/StarOrbit.md` §2 turns the two comparisons $J_2^v=y_i^5$ in $G_5$, for the conjugators
compatible with the reflection $\tau$, into $\tau(f_i)=f_i$ for words $f_1,f_2$ of 27 and 24 letters on the
conjugates $t,u,v,w,x=a^kba^{-k}$. For a search this is the equation $f_i\cdot\overline{f_i}=1$ ($\overline f$ = $f$
read backwards), and in the letters $a,b$ these are cyclic words of **115 and 110 letters**: longer, not shorter,
than the pair ($J_2$, 42 letters; $y_i^5$, 65 letters) of the conjugacy search, which covers both comparisons
because it works on cyclic words. `saturate.cpp` holds at most 120 letters. Within that bound, moves with roots at
most 5: $f_2\overline{f_2}$ reaches 29,509 cyclic words, shortest 107 letters; $f_1\overline{f_1}$ reaches 2,035,
shortest 112; both exhausted, no proof.

**Which roots the moves use.** `research/burnside-star/rank/Grid.md` (pull request 264) shows that $J_2$ is a
nontrivial central element of a finite image of the grid group, so no proof of $J_2=1$ can use only fifth powers
of elements of $A=\langle b,a^{-1}ba\rangle$ and of the elements $(x^i(yz)^j)$, $z\in A$. The move set of
`saturate.cpp` is not confined to that shape: a move may use the fifth power of **every** cyclically reduced
word of at most $P$ letters in $a,b$ (the sixth argument), with any rotation and either sign, and nothing else
filters the roots. For $P=5$ this includes `AAbAB`, one of the two roots that `Grid.md` finds necessary; `AAbAbb`
has six letters and enters from $P=6$ on. So the runs with $P=5$ of section 19 lack one of those two roots, the
runs with $P\ge6$ have both.

## 25. Which $G_n$ are known to be infinite

$B$ is the limit of the $G_n$, so $B$ is infinite if and only if every $G_n$ is, and a proof that one $G_n$ is
finite would prove $B$ finite (then $B=R$, of order $5^{34}$, and $G_m=R$ for all large $m$; $G_n$ itself need
not be $R$: a finite $G_5$ would have order at least $5^{56}$).

| $n$ | largest finite 5-quotient | infinite? |
|---|---|---|
| 1 | — | yes, $C_5*C_5$ |
| 2, 3, 4 | infinite ($G_2$: free rank 8 at index 25, section 16; the towers of $G_3,G_4$ do not stop in the levels computed) | **yes** (affine actions of `Tower.md` §4 and `Cut.md`; the rank-20 homology of `research/burnside-frontier`, row BF19) |
| 5 | $5^{56}$ | open |
| 6 | $5^{35}$ | open |
| 7, 8 | $5^{34}=\lvert R\rvert$ | open |

What the computations here say about $n\ge5$:

- $G_5\ne R$: it has a quotient of order $5^{56}$; likewise $G_6\ne R$. This does not make them infinite.
- If $G_n$ is finite for some $n\ge7$ then it is a finite quotient of $G_7$, and a finite group all of whose
  5-quotients factor through $R$ with $G_n\to R$ onto; nothing here excludes $G_7=R$.
- $G_5$ is infinite if and only if the kernel of $G_5\to Q_5$ (order $5^{56}$) is not trivial and not finite; no
  element of that kernel is known to be nontrivial. Every test of sections 16 and 21 is a test for such an
  element in a finite quotient and all are negative: no quotient of $G_n$, $n\ge5$, outside 5-groups is known.
- The bounded searches cannot prove finiteness either: if $B$ is finite then $G_m=R$ for all large $m$, so every word
  that is 1 in $R$ is 1 in some $G_m$ by a derivation of bounded length, and for $J_1$ (which is 1 in $G_{10}$) the search does not find it at $n\le9$.

So for $n\ge5$ both "finite" and "infinite" are open, and they are the same open problem as $B$ for all large $n$
if $B$ is finite.

# Sixth round

## 26. Issue 530 from the side of the groups $G_n$: the tower cannot separate $[J_2,J_2^a]$ from $[J_2,J_2^b]$ (C, negative)

Question of issue 530 (`research/burnside-factors/LiteralB.md`, `QuotientPentagon.md`): with $U$ the normal closure
of $J=J_2$, does $[J,J^a]$ alone normally generate $U'$ in every marked quotient of $B$? A marked quotient where
$[J,J^a]=1$ and $[J,J^b]\ne1$ would prove $J\ne1$ and $B$ infinite. Every finite marked quotient of $B$ is a
quotient of $R$, where $J=1$; so the only finite groups in which the two relators can be compared at all are
quotients of the groups $G_n$ with $J\ne1$, which are not quotients of $B$. That comparison (`pq … test=Ca:<word>
… closure=<empty file>`, the words $[J,J^u]=J^{-1}(J^u)^{-1}JJ^u$ for $u=a$, $b$, $v=aba^{-1}b^{-1}a^{-2}$, and the same
for $J_1$):

| group | order | $\lvert\langle\langle J_2\rangle\rangle\rvert$ | $[J,J^a]$, $[J,J^b]$, $[J,J^v]$ (also for $J_1$) |
|---|---|---|---|
| largest finite 5-quotient of $G_5$ | $5^{56}$ | $5^4$ | all 1 at every level |
| $G_4$, three levels above $R$ | $5^{74}$ | $5^5$ | all 1 |
| $G_3$, two levels above $R$ | $5^{73}$ | $5^3$ | all 1 |

**Dead for this tool, with the reason.** In each of these quotients the normal closure of $J$ is a small subgroup
inside the kernel onto $R$, on which the next commutator vanishes; the three commutators are trivial together, so
nothing is separated. For $G_5,\dots,G_8$ this is final (the whole 5-quotient is computed: $U'=1$ in every finite
5-quotient of $G_n$, $n\ge5$). The step from the three computed commutators and $\lvert U\rvert\le5^5$ to
$U'=1$ needs an argument, since these groups do not have exponent five and the generation of $U'$ by the two
commutators is a statement about quotients of $B$. The argument is codex-8e3d's (review of PR 243, 22 Dec),
in my words: let $Q$ be the finite 5-group, $U=\langle J^Q\rangle$ with $\lvert U\rvert\le5^5$, and suppose
$U'\ne1$. Counting orbits of $Q$ on the characters of $U'/[U',U](U')^5$ gives a nonzero $Q$-invariant character
$U'\to\mathbf F_5$, and composing the commutator with it a nonzero $Q$-invariant alternating form on
$U/\Phi(U)$, of rank two or four by the order. *Rank two:* the nondegenerate quotient is a cyclic $Q$-module
generated by the image of $J$, and $[J,J^a]=[J,J^b]=1$ makes the line of that image invariant under both
generators, so the quotient would be a line; impossible. *Rank four:* then $\lvert U\rvert=5^5$,
$U'=\Phi(U)$ is central of order five and the form is nondegenerate on $U/U'$. Lift a nonzero $Q$-fixed vector
of $U/U'$ to $y$; then $[y,Q]\le U'$ is central, so $g\mapsto[y,g]$ is a homomorphism and $y$ centralizes $Q'$,
which contains $J$ and hence $U$; this contradicts nondegeneracy. Hence $U'=1$. For $G_3$, $G_4$ deeper levels could in principle make $U$ nonabelian, but the
orders ($5^{74}$ after three levels of $G_4$) put them out of reach here, and they would say nothing about $B$.

**Lost.** Four searches started on the machine `big` on 21 December ($J_2$ against $y_1^{\pm5}$ to 96 letters,
$w_2$ against $[a,b^2]^{\pm10}$ to 100, the control for a non-helper root of $J_1$ to 66, $J_2$ in $G_6$ to 78)
ran to the end, but the machine was reclaimed before their output was copied off. Nothing from them is claimed.

## 27. Issue 530, the argument: what one hit forces, and where each attempt stops (paper, no result)

Setting: $G$ a marked quotient of $B$, $H=F(J)$ the finite partners of $J=J_2$, hypothesis $a\in H$.
In a marked quotient $[J,J^a]=1$ gives $a\in H$ by adjacency, but the converse is unknown there (in $B$ the
converse of `LiteralB.md` uses automorphisms of the free marking); so $a\in H$ is the weaker hypothesis
(correction after codex-8e3d's review of PR 243). Tools, all from `research/burnside-factors` and valid in every group of exponent
dividing five: $F(x)$ is a subgroup; adjacency ($x^t\in F(x)$ iff $t\in F(x)$); the single-coset theorem
($T(x,y)=\{g:x^g\in F(y)\}$ is a subgroup containing $F(x),F(y)$ when $x\in F(y)$, of infinite index if proper);
conjugator recovery; the external adjacent theorem. Nothing below is new mathematics; it records what was tried.

**Attempt 1: restate the target with the coset theorem.** With $T=T(a,J)=T(J,a)$: $T$ is a subgroup containing
$F(a)$ and $F(J)$, hence $a$, $J$ and the finite group $P=\langle a,J\rangle$. If $b\in T$ then $T=G$ and $J$ is
FC (`QuotientPentagon.md` §2, or directly: $J$ is then a common partner of $a$ and $a^b$, so it centralizes the
finite residual, which contains all its conjugates). So in $G$, **under the assumption $[J,J^a]=1$**,
$$[J,J^b]=1\qquad\Longleftrightarrow\qquad b\in T(J,a),\ \text{i.e. } \langle a,\ J^{b}\rangle
\text{ is finite}$$
(if $[J,J^b]=1$ too, then $U'=1$, $J$ is FC and $T=G$). Under the weaker assumption $a\in F(J)$ alone,
$b\in T(J,a)$ is equivalent to $J$ being FC; so "$a\in F(J)$ implies $b\in T(J,a)$ in every marked quotient"
can be a stronger statement than the implication between the two commutators.
This is the "position" form: the positions $g$ with $\langle J^g,a\rangle$ finite form the subgroup $T$, and the
question is whether the single position $g=b$ is in it. *Stops at:* the only positions the hypothesis gives are
those of $\langle F(a),F(J)\rangle$, and the only elements of $F(a)$ and $F(J)$ known in every $G$ are those of $P$.

**Attempt 2: a sufficient condition inside $B$.** Since $F_G(a)$ contains the image of $F_B(a)$, the implication
holds in every marked quotient as soon as $\langle F_B(a),J\rangle$ has finite index in $B$ (then $T$ has finite
index, so $T=G$). *Stops at:* no element of $F_B(a)$ outside $\langle a\rangle$ is known; by adjacency a conjugate
$a^g$ is in $F_B(a)$ only if $g$ is, and $b\in F_B(a)$ is the finiteness of $B$. So this is not easier than the
problem. (It does say which kind of literal identity would suffice: any word $z\notin\langle a\rangle$ with
$\langle a,z\rangle$ finite in $B$ by fifth-power laws, such that $a,z,J$ generate a subgroup of finite index.)

**Attempt 3: the rotation identity without the substitutions.** $J^{-1}=r_1r_2r_3r_4r_5$ with $r_i=b^{z_i}$,
$r_5=b^{J^{-1}}$ (issue 530). Under the hypothesis $b\in H$ the last factor is a hit for free, and the identity
becomes $r_1r_2r_3r_4=b^{-1}J^{-1}$, an element of $\langle b,J\rangle$: one equation on four conjugates of $b$,
which forces none of the positions $z_1,\dots,z_4$ individually. The shear form: with $D=a^2ba^{-1}b^{-1}a^{-1}b^{-1}$
and $\tau\colon a\mapsto ab^{-1},\ b\mapsto b$ (so $\sigma=\tau^{-1}\colon a\mapsto ab$), in $\mathbf Z*C_5=\langle a,b\mid b^5\rangle$
one has $J=D\,\tau^2(D)\tau^4(D)\tau(D)\tau^3(D)$ and $D^{-1}JD=\tau^2(J)=\sigma^3(J)$ (**C**, `python3 shear_form.py`,
exact normal forms with integer exponents of $a$; the shear does not preserve $a^5$, so $C_5*C_5$ is not the
place for this check; it agrees with the steward's $\sigma^3(J_2)=D^{-1}J_2D$). But $\tau$ is again a substitution.
*Stops at:* every identity found moves $J$ to a substituted copy of itself, and a
substituted copy is a hit only under the substituted hypothesis.

**Attempt 4: why the substitutions cannot simply be dropped.** If $\phi$ is an automorphism of $B$ with
$\phi(J)=J^{\pm1}$, the class of marked quotients is closed under re-marking by $\phi$, and in the new marks the
word $J$ is the same element. Hence the statement "for every marked quotient, $t\in F(J)$ implies $J$ FC" is
*equivalent* for $t$ and for $\phi(t)$, one $t$ at a time; what does not follow is the conjunction. In $B$ itself
the hits at $\phi^i(t)$ hold together (the proof of `ShortPartners.md` §4 uses eleven of them); in a marked
quotient one starts from exactly one. So a proof for all marked quotients must produce a second hit from the
first by an identity that is not a symmetry of $J$. *Stops at:* no such identity known.

**Attempt 5 (the search of the coordinator's item 1), not run, with the reason.** Looking for short $w$ with
$[J,J^w]$ in the normal closure of $[J,J^a]$ modulo fifth powers needs a test of membership. Section 26 shows
that every finite filter available ($R$, the 5-quotients of $G_3,G_4,G_5$) sends all these commutators to 1, so
the filters discard nothing; and the words $[J,J^a]$, $[J,J^b]$ have 172 letters as written and 165 and 166
after reduction in $C_5*C_5$ (printed by `shear_form.py`), beyond the 120 letters of `saturate.cpp`.
There is no exact computation to run here.

**Where this leaves issue 530.** Open. The implication for the single letter $a$ says: in every marked
quotient with $[J,J^a]=1$, the group $\langle a,J^b\rangle$ is finite. The statement with the hypothesis
"$\langle a,J\rangle$ finite" in its place implies it and may be stronger, since in a marked quotient a finite
$\langle a,J\rangle$ is not known to give $[J,J^a]=1$. A counterexample to the implication is an infinite
marked quotient and would prove $B$ infinite; a proof needs a second hit that is not a substituted copy of the
first.

## 28. $J_2$ against $y_1^{\pm5}$ beyond 84 letters, rerun on `yo` (22 Dec)

The one lost search of section 26 that mattered, run again: `SATURATE_MEET=1 saturate 5 <cap> 1 1 270000000 5`
(built with `-DTABLE_BITS=28`) on the three words $J_2$, $y_1^5$, $y_1^{-5}$, $y_1=$ `AABAAbaaBaabb`, moves with
roots of length at most 5, on `yo` under AGENTS.md section 5a (one core, 15 GB cap, no runner online).

| cap | result |
|---|---|
| 88 | limit of 270 million queued cyclic words reached (262.7 million expanded), no meeting, minimum 42 |
| 92 | limit of 270 million queued cyclic words reached (261.0 million expanded), no meeting, minimum 42 |

The 270 million queued words include all three starting words and their seeds, not only the words reached
from $J_2$. What the runs show is only that the sets discovered from the three starts did not intersect within
the limit; nothing follows about a component that was not explored, and in particular no disjointness of
components. Neither cap was exhausted, so this is **N**, not a statement about $G_5$: within 270 million queued
words, in breadth-first order from the three starts together, the set reached from $J_2$ does not meet the sets
reached from $y_1^{\pm5}$, and nothing shorter than 42 letters is reached.
The exhausted range stays at cap 84 (section 19). At cap 88 the queue at the limit peaks at lengths 84 to 86
(27 to 28 million words each) and is still growing; an exhaustion at 88 would need several times this memory.
The complete outputs (the number of words of each length) are kept locally in
`handoff/claude-3afe-worker-y1search/`, not in the repository.

An obstacle met and worked around: on `yo` lingering is off, so a job started with `systemd-run --user --scope`
is killed when the last ssh session of the user closes (the first start died after a minute this way, the same
failure as on `big`). The rerun was kept alive by an ssh session held open from the laptop; no setting of the
machine was changed. The folder on `yo` is deleted.

## 29. The gap of task 522: a replacement for the common $D$ (paper, no result; identities checked)

Source: `research/burnside-factors/OppositeStep.md` §1–2 (codex-8e3d), `ShortPartners.md` §2, and the board entry
of 22 Dec, 05:10 UTC: *the intersection proof needs the two conjugators $t$, $mt$ to agree on $a$, or a replacement
for their common $D$*. Re-read first, as asked: `MixedPartners.md` (all four sections) and the text of issue 530;
section 27 used them correctly. Conventions as there: $g^s=s^{-1}gs$, $F(a)$ the finite partners of $a$,
$W_r(a,b)=u^rv^{-r}u^{-r}v^r$ with $u=a^{b^2}$, $v=a^{b^{-2}}$, and (H): $W_r(a,b)\in F(a)$ for every conjugate
pair in every group of exponent five. All word identities below are checked by `python3 opposite_gap.py`
(exact normal forms in a free product of groups of order five), label **C**; the rest is paper, not re-derived
by anyone else.

**What the proof uses.** For a base $A$ and a conjugator $q$ with $q^5=1$,
$$W_r(A,q)=D_r(A,A^q)^{q^2},\qquad D_r(A,p)=A^rp^{-r}A^{-r}p^r\qquad\text{(check 1)},$$
so (H) reads: $D_r(A,A^q)\in F(A)^{q^3}$ for every $q$ **in the conjugacy class of $A$**. The element $D$ depends
on $q$ only through $p=A^q$. Hence, with $Q(p)=\{q\sim A: A^q=p\}=\mathrm{class}(A)\cap C(A)q_0$,
$$D_r(A,p)\in\bigcap_{q\in Q(p)}F(A)^{q^3}.$$
The proof of OppositeStep §1 takes $t=u^r$ and $s=mt=t^{v^r}$ (check 4), and its hypothesis $f(a,x)=1$, that is
$[m,a]=1$, says exactly $s\in Q(A^t)$. So **the gap is: a second element of $Q(p)$**, for one $p$ with
$\langle A,p\rangle$ infinite: two different conjugates $q,q'$ of $A$ with $q'q^{-1}\in C(A)$, and such that
$d=q'^3q^{-3}$ still has the trivial-centralizer property that §2 needs (there $d=m\,m^{t^{-1}}m^{t^{-2}}$,
check 5).

**Attempt 1: the step commutation.** Under $Z_r=1$ one has $[A,A^m]=1$, so $A^s=(A^m)^t$ commutes with $A^t$ but
is not equal to it unless $f=1$; this is the "commuting images" of the board entry. The elements of $C(A)$ that
$Z_r$ gives are $A$ and the conjugates $A^{W_r(A,A^y)^{\pm1}}$, all of them conjugates of $A$ that commute with
$A$. If $q'=cq$ with $c$ a product of those and $q\in C(A)$, then $q'\in C(A)$ too and $D=1$; with $q\notin C(A)$
I found no $c$ of this kind for which $cq$ is a conjugate of $q$ (in $B$ the abelianization forces $c\in B'$, so
$c$ must be a product such as $A^{-1}A^{W}$ or $A^{-W'}A^{W''}$, and $A^{-W'}A^{W''}q\sim q$ is a new word problem,
solved only by $q=A^{W'}$, which commutes with $A$). *Stops there.*

**Attempt 2: the centralizer is the trivial one in the interesting case.** $q'=q^c$ with
$c\in C(A)\cap C(A^q)$ is a second element of $Q(A^q)$ whenever $[c,q]\ne1$. But $\langle A,A^q\rangle$ is an
adjacent pair of $\langle A,q\rangle$, and under (H) a trivial centralizer of $\langle A,q\rangle$ passes to it
(OppositeStep §2). So this needs a nontrivial centralizer of the pair, which is the other branch of §3 there
(handled by the mixed coset theorem). *Nothing new.*

**Attempt 3: a second membership for the same $D$ from the other words of (H).** The elements of $F(A)$ that (H)
gives inside $\langle A,q\rangle$, $q\sim A$, are $W_r(A,q)$ on $a_{\pm2}$ and, from the pair $(A^2,q^2)$,
$W_{2r}(A,q^2)=a_{-1}^{2r}a_1^{-2r}a_{-1}^{-2r}a_1^{2r}$ ($a_i=A^{q^i}$; check 6; $q^3$ gives its inverse, $q^4$
the inverse of the first). The second is $D_{2r}(A,A^{q^2})^{q^4}$: a different $D$. So the powers of $q$ give
no second position for $D_r(A,A^q)$. *Dead.*

**Attempt 4: what the opposite sign is.** $W_{-r}(A,q)=W_r(A,q^{-1})^{-1}$ and $D_r(p,A)=D_{-r}(A,p)^{-1}$
(checks 2, 3). So (H) for $-r$ is word for word (H) for $r$ **with the conjugator taken in the class of
$A^{-1}$** instead of the class of $A$; equivalently, with the pair $(A,p)$ swapped. In the form above:
$$\text{(H}_r)\colon\ D_r(A,p)\in F(p)^{q^2}\ (q\sim A,\ A^q=p),\qquad
  \text{(H}_{-r})\colon\ D_r(p,A)\in F(p)^{q^2}\ \text{for the same } q.$$
The set $S_r(A)=\{\beta: W_r(A,\beta)\in F(A)\}$ contains $F(A)$ always and $\mathrm{class}(A)$ under (H); both
signs hold iff it also contains $\mathrm{class}(A^{-1})$. This is a restatement, consistent with ShortPartners
§2 (the map $y\mapsto y^{-1}$) and with the obstruction of OppositeStep §5; it does not close the gap.

**Attempt 5: refuting the route by a marked group.** A group in which the replacement fails must be an infinite
group of exponent five satisfying (H); none is available, and in finite groups (H) is empty. So no refutation.
What can be said: any replacement of the kind "second element of $Q(p)$", valid in all groups, is a word
identity $[q'q^{-1},y]=1$ in $B$ with $q,q'$ conjugates of $y$, $q'\ne q$, $[y,q]\ne1$: an unconditional
nontrivial element of $C_B(y)\cap B'$ of the special form $q^gq^{-1}$. The notes record such elements only under
hypotheses (OppositeStep §4, ledger row B62).

**State.** The gap is open. Its exact form: under (H), for some conjugate $p$ of $A$ with $\langle A,p\rangle$
infinite, a second conjugate $q'$ of $A$ with $A^{q'}=p$; or a second partner subgroup $F(A)^g$ containing
$D_r(A,p)$ by any other means.

## 30. Centralizer elements of a generator recorded in `research/`: list and verdicts (survey, no result)

Question left by section 29: is there, anywhere in `research/`, an unconditional identity $[c,y]=1$ in $B$ with
$c\notin\langle y\rangle$, and does it give the second conjugator $q'=cq$ that the gap needs?

**How the search was done.** `grep` over every `*.md` and `*.tex` under `research/` (this folder excluded) for
"centraliz/centralis", `C_B(`, `C_R(`, "commutes with": 346 files have a hit. The centralizer of a *generator*
of $B$ (patterns $C_B$, $C_N$, $C_K$ of $x,y,a,b$) is named in 9 files only; those were read at every hit:
`burnside-5/main.tex`, `burnside-5/STATUS.md`, `burnside-5/notes/PLANE.md`, `burnside-5/sources/Burnside-Grid.tex`,
`burnside-pentagon/fixed.md`, `ledger.md`, `STATUS.md`, `burnside-factors/OppositeStep.md`, `Crossings.md`. Of the
other 337 files I read the matching lines of the twelve with the most hits (Increments, StepClass, positions
`STATUS.md`, PlaneRows, Neighbors, Crossings, the centralizer note of burnside-frontier, FIXED, MIRROR,
TwistedPowers, Third, OneOverlap) and of MEMBERSHIP and the sources Burnside-Period, -progress, -J. The rest
was not read line by line, and no script was rerun for its output. So this is a survey of what is *recorded*,
not a proof that nothing exists.

| # | candidate | where | holds in | supplies $q'$? |
|---|---|---|---|---|
| 1 | $C_R(y)=\langle y\rangle\times V$, $V$ elementary abelian of order $5^8$ on eight explicit vectors (pivots 11, 16, 23, 25, 26, 29, 32, 34) | `burnside-pentagon/fixed.md`, ledger B55 | $R$ only (**C**) | in $R$ yes, but only in a way that is empty for the gap (below) |
| 2 | the fixed image $I=\pi C_N(y)\le V$ | fixed.md, B61–B64 | $\dim I$ unknown; $\dim I\ge5$ only *if* $x\in L_5(B)$ | no: no element of $C_N(y)$ is exhibited |
| 3 | the 76 shortest words $w$ (length 31) commuting with $y$ in $R$, e.g. `XyxyXYxyXyxyXYxYXyxYXYxyXyxYXYx` | B55, B56, `FixedLift.mjs` | $R$; in $B$ each commutation is open, and for 16 of them it is equivalent to finiteness | no |
| 4 | $D=[f,y^{-1}e]=y^{-1}(y^e)^2(y^{e^2})^{-1}$; $[D,y]=1$ iff $\langle y,e\rangle$ finite | B54 (**Lean**) | conditional (an equivalence, not an identity) | no; and if it held, everything is inside $F(y)$ |
| 5 | $C_N(y)=1$ in some infinite marked group iff all finite stages $L_i$ are avoided; $x\notin L_4(B)$ | B50–B52 (Lean, and P author only) | the ledger keeps $C_N(y)=1$ as a live possibility for a quotient | shows the opposite direction is open |
| 6 | $c_1=y^{-1}y^{W_r(y,y^x)}\in C_B(y)$ | OppositeStep §4 | only under the step commutation $Z_r=1$ | no (section 29, attempt 1) |
| 7 | $[g,h]=1$, $(gh^j)^5=g^5\in C_B(h)$, $h=((bb^a)(bb^a)^a)^a$ | `sources/Burnside-Period.tex`, theorem "An independent commuting direction" | in $S=B\rtimes\langle s\rangle$, with $g\notin B$; $g^5$ is trivial in $R$ | no: $h$ is a product of four conjugates of $b$, not a conjugate of a generator, and the commuting element is a twisted one |
| 8 | helpers of $J_1$, $S_{-1}$: $e$ commuting with $g_1=(\mathtt{aabAAB},s^2)$ | burnside-frontier centralizer note; my sections 1, 19 | in $R\rtimes\langle s\rangle$; in $B$ only as the hypothesis $eg=ge$ of a Lean lemma | no |
| 9 | "$z$ commuting with two translates $a^{b^i},a^{b^j}$ makes $\langle z,b\rangle$ finite"; "$C_{\bar Q}(\bar a)\cap\bar H=1$ in $B/\mathrm{FC}(B)$" | burnside-positions P1, P6 (**Lean**) | implications and a statement in a quotient | no element given |
| 10 | $C_B(A)$ for the group $A$ of automorphisms (squarings and the swap): cyclic of order 5 iff $B$ finite | sources Burnside-progress, -J; MEMBERSHIP | centralizer of automorphisms, not of a generator | not the object needed |
| 11 | commuting rows, good steps, $C_B(J)\supseteq\langle\delta(s)\rangle$ | Neighbors, PlaneRows, StepClass, TwistedPowers | each under a stated hypothesis (a fixed point, a commutation, a quotient by FC) | no |

**Verdict.** No unconditional element of $C_B(y)\setminus\langle y\rangle$ is recorded in what I read; every
candidate holds in $R$, or in a twisted extension, or under a hypothesis that is itself one of the open tests.
The ledger in fact treats the opposite as open (row 5).

**What $R$ says about the gap (P, mine only).** In $R$ a second conjugator always exists, for a reason that
cannot survive: $R$ has class 12 and the swap of the generators is an automorphism, so $[\gamma_{11}(R),q]\ne1$
for every conjugate $q$ of a generator (otherwise both generators centralize $\gamma_{11}$ and
$\gamma_{12}=1$). For $g\in\gamma_{11}$ with $z=[q,g]\ne1$ one has $q'=q^g=qz$ with $z$ central: $q'\sim q$,
$q'\ne q$, $A^{q'}=A^q$. But then $d=q'^3q^{-3}=z^3$ is central and $F(A)^d=F(A)$: the intersection is empty
of content. So the finite quotient can never serve as evidence for a replacement: there the second element of
$Q(p)$ comes from the centre, and the case the proof needs has trivial centralizer.

**State.** Section 29's gap is unchanged: open, with no candidate in the repository.
