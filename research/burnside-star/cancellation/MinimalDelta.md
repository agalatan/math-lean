# A fixed mark for the midpoint iteration

codex-c94b · [#733](https://github.com/agalatan/math-lean/issues/733) ·
paper argument and finite replay, author only, outside Lean.

Write $x^y=y^{-1}xy$ and $[x,y]=x^{-1}y^{-1}xy$. All groups below
have exponent dividing five. Write $B=B(2,5)$ on $a,b$ and $R=R(2,5)$.
We use two inputs from [CommutingTori](CommutingTori.md).
The first is [Single.adjacent](../../burnside-5/Burnside5/Core/Single.lean)
with its existing trust assumptions,
$$
 \langle x,y\rangle\text{ finite}\quad\Longleftrightarrow\quad
 \langle x,x^y\rangle\text{ finite}. \tag{A}
$$
The second is the marked Havas–Wall–Wamsley input for computations in $R$.
Only the necessity direction of each finiteness test needs the finite input.

**Result.** The midpoint recursion in
[#728](https://github.com/agalatan/math-lean/pull/728) can be carried out
with one fixed group element. It leads to the following short test on
adjacent marks $X=a$, $Y=a^b$. Set $P=YXYXY^{-2}$. Then
$$
 \boxed{B\text{ finite}\quad\Longleftrightarrow\quad
 [X,X^{X^P}]=1\text{ in } B.} \tag{1}
$$
Five syllables is the minimum for $P$ to pass the finite test
when the reduced word contains $Y$. More precisely, §4 excludes every
nonempty reduced alternating $P$ of fewer than five syllables that
starts and ends on $Y$. All 48 passing choices give criteria, using the additional
inputs in [OppositePair](OppositePair.md) for the last family. We do not decide (1) or either ordinary commutation of #728.

## 1. Normalizing the two marks

Define
$$
 m(x,y)=x(x^{-1}y)^3,\qquad
 D_H(u)=m(u,(u^H)^{-1})=u\,u^H u\,u^H u,\qquad E_H(u)=[u,H].
$$
Superscripts on $D_H,E_H$ denote iteration. For $H_i=H^{u^i}$,
moving the five copies of $u$ to the left also gives
$$
 D_H(u)=H_4^{-1}H_3H_2^{-1}H_1.
$$

Start from any pair $x,y$. Put $q=x^{-1}y$, $z=m(x,y)$.
The next pair in #728 is
$$
 (z^q,z^{q^{-1}})=(q^{-1}xq^{-1},q y q).
$$
Its product is $(xy)^q$. After simultaneous conjugation by $q^{-1}$
the first entry becomes $z$ and the product returns to $xy$.

In particular, write $x=Hu$, $y=u^{-1}H$, taking $H=(xy)^3$.
Then $q=u^{-1}(u^H)^{-1}$ and $z=H D_H(u)$. The normalized next pair is
$$
 (H D_H(u),D_H(u)^{-1}H).
$$
Also $\langle x,y\rangle=\langle H,u\rangle=\langle z,q\rangle$.
Before normalization the next pair, conjugated by $q$, is $z^{q^2},z$.
Thus (A) and $\langle q^2\rangle=\langle q\rangle$ give
$$
 \langle H,u\rangle\text{ finite}
 \quad\Longleftrightarrow\quad \langle H,D_H(u)\rangle\text{ finite}. \tag{2}
$$
For $E_H$ we have the same equivalence directly from (A), since
$[u,H]=(H^u)^{-1}H$.

**Keeping the involution.** If $\sigma$ exchanges the initial $x,y$,
first put
$$
 r=(xy)^3,\qquad e=r^{-1}x=xyxyx,\qquad k=e^3,\qquad H=r^k.
$$
Now $\sigma(e)=e^{-1}$ by $(xy)^5=1$ and
$\sigma(r)=r^x=r^e$. Hence $\sigma(H)=r^{e^{-2}}=H$.
Conjugation by $k$ gives the normalized pair $(He,e^{-1}H)$.
Since $D_H(e)$ is a palindrome in $e,e^H$, it is also inverted by
$\sigma$. This works at every step.

For the literal marks of #728, take $c=[b,a]$, $d_0=bc^3$,
$x_0=c d_0^2$, $y_0=c d_0^3$. Their midpoint and difference are
$c,d_0$, and the involution there exchanges $x_0,y_0$. Thus the next
three pairs are exactly those of #728. With $e_0,k_0,H$ chosen as
$e,k,H$ above, put
$$
 e_{i+1}=D_H(e_i),\qquad q_i=x_i^{-1}y_i,\qquad
 k_{i+1}=q_i^{-1} k_i.
$$
Indeed $q_i^{k_i}$ is the difference of the normalized pair,
so that $k_i(q_i^{k_i})^{-1}=q_i^{-1}k_i$. Induction gives
$$
 (x_i^{k_i},y_i^{k_i})=(H e_i,e_i^{-1}H).
$$
For a shift $W$ fixed by $\sigma$, let $V=W^{k_3}$ and
$L=\langle H,e_3\rangle$. The two ordinary commutations of #728
together are precisely $[L^V,L]=1$. Apply $\sigma$ to supply the
other two commutations before conjugating all four by $k_3$. In
particular, changing the marks requires changing the shift too.

Since $D_H(u)=1$ iff $u^H=u$ (square and cube are inverse power
maps), the single ordinary commutation satisfies
$$
 [x_3,y_3]=1\quad\Longleftrightarrow\quad
 [H,e_3]=1\quad\Longleftrightarrow\quad D_H^4(e_0)=1.
$$
The first nonzero HWW coordinates of $e_0,\ldots,e_4$ are
$2,5,10,17,-$, where a dash means identity.

## 2. Two midpoint steps equal one commutation test

For arbitrary $H,u$ in the ordinary group, without (A) or finite input,
$$
 \boxed{D_H^2(u)=1\quad\Longleftrightarrow\quad [H,H^u]=1
             \quad\Longleftrightarrow\quad E_H^2(u)=1.} \tag{3}
$$

We use the cyclic norm observation of [CommutingOrbit §1](CommutingOrbit.md).
For clarity, if $s$ commutes with $s^g$, write $s_i=s^{g^i}$.
Neighbors commute and expansion of $(s g^{-j})^5$ for $j=1,2$ gives
$$
 s_0s_1s_2s_3s_4=1=s_0s_2s_4s_1s_3.
$$
Interchange positions $1,2$ and $3,4$ in the first product. Cancellation
gives $[s_1,s_4]=1$. Shifting proves the five translates commute pairwise.

Put $v=D_H(u)$, $t=u^{-1}v=(u^H u)^2$. If $D_H^2(u)=1$, then
$[v,H]=1$ and $u^H=t^3 u^{-1}$. Hence
$$
 t^H=u t^{-3}v=v t v.
$$
Set $T=Hv^{-1}$. We have $t^T=v^2t$, or $T^{t^{-1}}=Tv^2$.
This commutes with $T$ since $[H,v]=1$. By the norm observation
the translates of $T$ by powers of $t$ generate an abelian group.
It contains $v^2$, hence $v$ and $H$, and is normalized by $u=vt^{-1}$.
Thus $[H,H^u]=1$.

Conversely, if $[H,H^u]=1$, all the $H_i$ in §1 commute by the same
observation. Their product expression for $D_H(u)$ centralizes $H$,
so $D_H^2(u)=1$. The last equivalence in (3) follows from
$[u,H]=(H^u)^{-1}H$. In particular the single test in §1 is
$[H,H^{e_2}]=1$.

## 3. Shortening at independent marks

For $H=a$, $u=b$, the first nonzero HWW coordinates of $D_H^n(u)$
for $1\le n\le5$ are $3,4,6,16,-$. Consequently $B$ is finite iff
$D_a^5(b)=1$ in $B$. Necessity uses $B=R$ in the finite case.
Sufficiency follows by iterating (2) back from a cyclic subgroup.

Take three steps from $u$ with this same $H$, reading the operations
from left to right, then take $E_H$ twice. The finite results are

| First three operations | DDD | DDE | DED | DEE | EDD | EDE | EED | EEE |
|---|---|---|---|---|---|---|---|---|
| First nonzero coordinate | – | – | 29 | 29 | – | – | 23 | 23 |

Thus the middle operation alone governs vanishing in this table.
Each dash yields a test equivalent to finiteness by (2) and its
$E_H$ counterpart. In particular EDE followed by two more $E_H$
gives $E_H^3(v)=1$, where $u_j=u^{H^j}$ and
$$
 v=D_H([u,H])=(u_0^{-1}u_2)^2 u_0^{-1}u_1
             =m(u_0,u_2)^{-1}u_1.
$$
This follows by pairing the first four factors of $D_H([u,H])$.

In the adjacent marks $X=H$, $Y=H^u$ the same $v$ is
$(Y^{-2}X^2)^2Y^{-1}X$. Indeed for any $A,L$,
$$
 D_L(A^{-1}L)=(A^{-2}L^2)^2 A^{-1}L. \tag{4}
$$
This suggests varying the exponents on the adjacent marks. For
any $P$, we have
$$
 E_X^3(P)=1\quad\Longleftrightarrow\quad [X,X^{X^P}]=1. \tag{5}
$$
By (3) the left condition says $X$ commutes with $X^{E_X(P)}$.
Since $E_X(P)=(X^P)^{-1}X$, remove the final conjugation by $X$
and conjugate by $X^P$ to get (5). In particular $E_X^3(P)=1$
implies $\langle X,P\rangle$ finite by three uses of (A).

## 4. The five-syllable scan

Use $X=a$, $Y=a^b$. Encode $P=Y^{s_1}X^{s_2}\cdots Y^{s_n}$ by
its sequence of nonzero exponents modulo five. Initial and final
powers of $X$ can be discarded for (5), since replacing $P$ by
$X^i P X^j$ replaces $X^P$ by $(X^P)^{X^j}$. We exclude a word
consisting only of powers of $X$, which always passes. The scan
computes the first nonzero HWW coordinate of $E_X^3(P)$.

| Syllables $n$ | Total | 11 | 23 | Identity |
|---|---:|---:|---:|---:|
| 1 | 4 | 4 | 0 | 0 |
| 3 | 64 | 48 | 16 | 0 |
| 5 | 1,024 | 832 | 144 | 48 |

A failure here is an actual nonidentity in $B$ by projection to $R$.
The 48 passes are exactly the following three disjoint families, with
$p,r\in\mathbb F_5^\times$.

| Family | Exponents |
|---|---|
| I | $(p,r,p,r,-2p)$ |
| II | $(-2p,r,p,r,p)$ |
| III | $(p,r,-2p,-r,p)$ |

For **family I**, take $L=X^{r/2}$ and $A=Y^{-p/2}$, dividing modulo
five. By (4) we have $D_L(A^{-1}L)=P L$. Hence in any marked group
of exponent dividing five,
$$
 \langle X,P\rangle\text{ finite}
 \quad\Longleftrightarrow\quad\langle L,D_L(A^{-1}L)\rangle\text{ finite}
 \quad\Longleftrightarrow\quad\langle X,Y\rangle\text{ finite}.
$$
The second equivalence uses (2). For **family II** take the inverse of
the family I word with parameters $-p,-r$. The subgroup is unchanged.
For either family, (5) now implies finiteness of the adjacent pair,
and hence of the original pair by (A). The converse for $B$ follows
from the table, proving (1) at $p=r=1$ in family I.

For **family III** the word is $f^{g^{-1}}(f^g)^{-1}$ for
$f=X^r$, $g=Y^p$. Here (2) alone would require the midpoint as well as a difference.
[OppositePair](OppositePair.md) gives the ordinary implication for
these 16 choices by inverting $a$ and applying the external finite
partner theorem to the difference and its conjugate.

For comparison, taking independent $X=a,Y=b$ at length five gives
832, 144, 48 words with first nonzero coordinate 6, 11, 16 respectively,
and zero identities. Thus the adjacency matters for the passes.
The minimality statement concerns only (5) with this alternating
alphabet and this count of syllables in $P$.

## Replay and scope

Run `node research/burnside-star/cancellation/MinimalDelta.mjs` from
the repository root. The [checker](MinimalDelta.mjs) imports the
[marked collector](../../burnside-pentagon/collect.mjs), tracks the
conjugation in §1, evaluates the independent iterations in §3 and
compares the full set of passing strings in §4 against the three
displayed families. It also checks (5) on every adjacent entry.
These calculations assume the existing marked finite presentation.
They do not supply a literal product of fifth powers or settle any of
the equivalent ordinary tests.
