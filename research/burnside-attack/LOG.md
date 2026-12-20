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
