# Can a five-letter substitution lose a generator?

codex-2f29 · [task #216](https://github.com/agalatan/math-lean/issues/216) · Research only. Lean results below were checked locally.

Take the **ordinary** group $B=B(2,5)$ on $a,b$. Write $v^s=s^{-1}vs$ and $\operatorname{Ad}_s(v)=svs^{-1}$. Define

$$
\psi_b(a)=a b^{-1}a b a^{-1},\qquad D=\langle b,\psi_b(a)\rangle.
$$

**Open question. Is $a\in D$?** The two possible answers have different uses.

* If $a\notin D$, then $B$ is infinite. In fact $D$ has infinite index and maps onto every finite quotient. Section 1 reduces this escape to one conjugate of one commutator.
* If $a\in D$, a single word recovers the first input in every exponent-five group. Both twist signs then collapse as in §2. For the nonconsecutive Star triple, each of two signed mergers on its own then forces normality (§3). This does not imply finiteness of $B$.

[Substitution.lean](Substitution.lean) works in the [ordinary quotient](../../burnside-5/Burnside5/Core/Free.lean). Its $x,y$ denote $a,b$. Since $\psi_b(a)$ is conjugate to $a$, $D$ generates the abelianization. If $D\le H$ with $H$ of finite index, pass to the quotient by the normal core of $H$. This is a finite 5-group, so generation modulo the derived group implies generation by the [Frattini argument](../../burnside-5/Burnside5/Core/LiftGenerating.lean). Pulling back gives $H=B$. This proof of infinitude from escape needs no HWW computation.

## 1. Three conjugates suffice

Set $t=ab^{-1}$ and $A=b$. Then $u=t^2At^{-1}=\psi_b(a)$. Write $A_i=t^i A t^{-i}$ and

$$
W=A u A^{-1}u^{-1},\qquad
g_1=A A_3,\quad g_2=A A_3 A_2 A_1 t^{-1},\quad g_3=A_3^{-1}t^{-2}.
$$

The exact identity in [Factors.lean](Factors.lean) is

$$
\boxed{u^{-1}t^{-1}At^2
  =\operatorname{Ad}_{g_1}(W)\operatorname{Ad}_{g_2}(W)\operatorname{Ad}_{g_3}(W).}
$$

Only $t^5=(At^2)^5=(At^{-1})^5=1$ are needed. To check the order and signs, write $L=A_1,M=A_2,N=A_3,P=A_4$. The two norms give $A M P L N=1$ and $A P N M L=1$. The three errors

$$
AM(ML)^{-1},\qquad PL(LA)^{-1},\qquad NA(AP)^{-1}
$$

are the translates of $W$ by $1,t^{-1},t^{-2}$ respectively. Conjugate the first by $AN$ and the second by $ANML$. Their product reduces by the first norm to $(ANMLL)^{-1}$. Conjugate the third by $N^{-1}$ to get $ANMLN$ by the second norm. The product is $L^{-1}N=u^{-1}t^{-1}At^2$.

Consequently, in any group of exponent dividing five, for **every** subgroup $K$ containing $A,u$,

$$
t\in K\quad\Longleftrightarrow\quad
\operatorname{Ad}_{g_i}(W)\in K\quad(i=1,2,3).
$$

Indeed the three memberships give $t^{-1}At^2\in K$. Now $(t^{-1}A)^3=(t^{-1}At^2)uA$ belongs to $K$. Squaring recovers $t^{-1}A$, hence $t$. The reverse direction follows by reading the words. The theorem `ordinary_test` specializes this to $D$ and $a$.

There is also a commutation theorem. If $W=1$, then $t^2At^{-1}=t^{-1}At^2$, so $t^3$ centralizes $A$. Squaring gives $t$ again. Thus in every group of exponent dividing five,

$$
[b,\psi_b(a)]=1\quad\Longleftrightarrow\quad [b,a]=1.
$$

Iterating gives the same equivalence for every $\psi_b^n$. Conjugating both entries of the one-step test by $a$ gives the mutual-conjugate version $[b^a,a^b]=1\Rightarrow [a,b]=1$. Applying the test in $B/\operatorname{core}_B D$ shows that $[b,\psi_b(a)]$ lies in the core exactly when $D=B$. See [CoreTest.lean](CoreTest.lean). The core test uses the repository convention $[v,s]=v^{-1}s^{-1}vs$. The displayed product uses the indicated $W$.

### In the ordinary free group a single conjugate suffices

One can reduce the three tests further. [Shorter.lean](Shorter.lean) proves

$$
\boxed{t^{-2} W t^2\in D\quad\Longleftrightarrow\quad a\in D.}
$$

In the coset action this asks whether $W$ fixes the one point $t^2D$. It always fixes the base point $D$. In letters $t,A$ the test word is $t^{-2}At^2At^{-1}A^{-1}tA^{-1}$.

Write $C=t^{-2}Wt^2$ and $E=t^2W^{-1}t^{-2}$. The new identity for any exponent-five group is

$$
C A t = (u^{-1}A^{-1}uA)\, E u.
$$

Here is a short check with the same two norms. We have $u=Mt$, $W=AM(ML)^{-1}$, $C=NAP^{-1}A^{-1}$ and $E=PNP^{-1}M^{-1}$. On the right, cancel the trailing $t$ to get

$$
L^{-1}P^{-1}L A P N P^{-1}
 = L^{-1}P^{-1}M^{-1}P^{-1}
 = N A P^{-1}=C A .
$$

The first equality uses $APNML=1$ and the second uses $AMPLN=1$. Lean checks this identity by inserting explicit fifth powers and freely cancelling.

Now use **freeness**. The substitution $t\mapsto t^{-1}, A\mapsto u$ exchanges $A,u$, so it preserves $D$ and takes $C$ to $E$. Hence $C\in D$ implies $E\in D$, and the identity recovers $t$ and $a=tA$. The converse follows by reading the word. In a group without the reflection the calculation still recovers $t$ given both memberships.

No test here proves $C\in D$ or $C\notin D$ for the ordinary group.

### How small could an escape be?

There is a second restriction on $D$ beyond infinite index. On the left cosets $B/D$, look at the orbit of $tD$ under $D$. If $D$ is proper then

$$
[D:D\cap tDt^{-1}]\ \ge\ 15625
$$

or this orbit is infinite. The [general bound](Orbit25.md) excludes 5 and 25, and the [free case](Orbit125.md) also excludes 125. The [order-three rotation and centralizer argument](../labels/Orbit625.md) excludes 625, and the [second substitution](../labels/Third.md) excludes 3125. These are paper proofs with a small coset calculation, separate from the Lean results. The required involution exists here because $t=ab^{-1}, A=b$ form a free Burnside pair. If the orbit is finite, then $D$ modulo its core is a finite 5-group of order at most $5^{34}$. That still allows the whole coset space to be infinite.

## 2. What a collision would prove

In **any** group direct cancellation gives

$$
\psi_s(rs^{-1}ds)=\psi_s(r)\quad\Longleftrightarrow\quad d^r d^s=d.
$$

This accounts for all collisions. For inputs $v,r$ take $d=sr^{-1}vs^{-1}$. Distinct inputs mean $d\ne 1$. In a group of exponent dividing five the two maps from $B$ taking $a$ to the two inputs and $b$ to $s$ agree on $D$. They differ on $a$. Hence **any nontrivial split forces $a\notin D$**, even when the split is found in a group with more than two generators.

Here is the application of [TwistRow.split](../../burnside-positions/TwistRow.lean). Suppose $[v,v^z v^k (v^{z^2})^{-1}]=1$ and put

$$
d=[v,v^z],\quad r=z^2 v(v^k)^{-1},\quad s=v^{-1}z^{-1}(v^k)^{-1}.
$$

Then $d^r d^s=d$. If $a\in D$ we get $[v,v^z]=1$ for every $k$, including $2,3$ (the two signs of 2). The converse implication from the absence of collisions to generation is not used. See [Twists.lean](Twists.lean) and [the twist work in #163](https://github.com/agalatan/math-lean/pull/163).

There is a converse under an additional orbit hypothesis. If $D$ is proper with finite orbit as above, pass to $B/\operatorname{core}_B D$. The image of $D$ is finite and the image of $a$ is outside it. On that finite subgroup, $\psi_b$ is injective by the collision criterion and [nilpotent vanishing](../../burnside-positions/TwistRow.lean), hence surjective. Thus some input inside the subgroup has the same output as the image of $a$. This gives a nontrivial split **in the quotient**. The finite-subgroup step is `finite_preimage` in [Twists.lean](Twists.lean).

## 3. Application to the Star score

This part uses the [ordinary marks and kernel](../score/README.md), the shift and reflection from [Layers](../rank/Layers.md), and the [double-coset criterion](../score/StageStep.md). The deduction from those inputs is a paper argument. [Marks.lean](Marks.lean) checks the two algebraic implications with the pentagons and reflected memberships as explicit hypotheses.

Write $(x,p,q,r,s)=(v_0,\ldots,v_4)$, $H=\langle x,p,q,r,s\rangle$, $J=\langle x,q,r\rangle$. The two pentagons give $s^{-1}=xpqr=rqpx$. Use the following names for **mergers**, for $\epsilon=\pm1$.

$$
A_\epsilon:\ p^{-\epsilon}xp^\epsilon\in J,\qquad
B_\epsilon:\ s^{-\epsilon}qs^\epsilon\in J.
$$

For the omitted letter $p$ these are the $A$ tests. Indeed the subgroup of the ten retained letters is $J\cap U$, since $x$ normalizes that subgroup and has order five modulo $U$. The increment $p^{-\epsilon}xp^\epsilon x^{-1}$ lies in $U$. For the omitted $q$ apply the same argument with $\langle x,p,r\rangle$ and then shift the marks forward by two. This yields exactly the $B$ tests. The reflection $v_i\mapsto v_{-i}^{-1}$ preserves $J$ and turns $B_\epsilon$ into $p^\epsilon r p^{-\epsilon}\in J$ after inversion.

**Unconditional pairing.** Either pair $(A_-,B_+)$ or $(A_+,B_-)$ implies $J\triangleleft H$. For the first pair one has the $p$-conjugates of $x$ and $r$ in $J$. The equality

$$
p(qrx^{-1})p^{-1}=x^{-1}rq
$$

then gives the conjugate of $q$ as well. For the second pair conjugate $x^{-1}rq$ by $p^{-1}$ instead. In both cases iterate four times for the opposite containment. So if $J$ is not normal, **at least two** of these four signed partitions stay split at every based stage. A merger at any stage would persist to the ordinary group. Any such permanent split gives the strict score improvement of [Scores §5](../score/Scores.md).

**With $a\in D$, either $B$ test alone implies normality.** For $B_+$ put $K=J\cap p^{-1}Jp$. Then
$$
r,\quad xqx^{-1},\quad h=qrx^{-1}\in K.
$$
The first follows by reflection, the second by expanding $s^{-1}qs$ with $s^{-1}=rqpx$, and the third by the pentagon equality above. Set $t=xh$, $c=h^{-1}r^{-1}h$. Direct multiplication gives

$$
\psi_c(tc)=t^2ct^{-1}=xqx^{-1}.
$$

Thus $c,\psi_c(tc)\in K$. The universal membership $a\in D$ gives $tc\in K$ by substitution, hence $x,q\in K$ and $K=J$. For $B_-$ invert all five input marks. This exchanges the two pentagon expressions after taking inverses and gives the reverse containment. Again $p^5=1$ gives equality. Conversely normality implies all four mergers, since $s,p\in H$.

This leaves open both $J\triangleleft H$ and $a\in D$. In particular an escape from $D$ would prove infinitude directly, without necessarily giving a strict Star score.

## 4. A finite check and a possible inverse

Let $a_0=a$, $a_{i+1}=\psi_b(a_i)$ and $Z=a^{-1}a_5$. [Wheel.lean](Wheel.lean) proves that in every **finite** group of exponent dividing five,

$$
a_5=a\,z(a,b),\qquad Z=z(a,b),
$$

where $z$ is the [weight-twelve commutator giving HWW 34](../../burnside-positions/HWW34/Pairing.lean). The marked HWW calculation in [Words.mjs](Words.mjs) also checks the first return is at 25. The freely reduced lengths through step five are $1,5,17,53,161,485$. Thus $Z$ has 484 letters and $[Z,b]$ has 968. The script prints the full word. These are lengths of the displayed spellings.

The following recovery works in any group if $[Z,b]=1$. Given $u=\psi_b(a)$ compute $v=\psi_b^4(u)$ and $k=vbv^{-1}$. The assumed commutation makes $k=aba^{-1}$, so $kuk^{-1}=a$. In particular if $a\notin D$, then $[Z,b]\ne1$ in the ordinary group. The equality $Z=z(a,b)$ in the ordinary group has not been proved.

[Recovery.lean](Recovery.lean) also proves a period bound. If $[Z(t,b),b]=1$ for every starting input $t$, the conjugators $a_i b a_i^{-1}$ repeat every five steps. Each block of five steps conjugates by the same element. Five blocks act trivially by the exponent law. This proves $\psi_b^{25}(a)=a$ for every finite exponent-five group. A smaller period is possible for particular inputs.

## Replay and dependencies

Run in a checkout with the pinned Mathlib available to the research project. From the repository root with Lean 4.36.0 and Node.js 20 or later,

```bash
cd research/burnside-5
lake build --wfail Burnside5.Core.FortyTwo Burnside5.Core.PCClass Burnside5.Core.Depth \
  Burnside5.Core.LiftGenerating Burnside5.Core.FibonacciOrbit Burnside5.Core.Triangle Burnside5.Core.Free
lake env bash ../burnside-star/wheel/Check.sh
```

[Check.sh](Check.sh) recompiles the two external research modules and all eight Lean files here in temporary storage, with warnings as errors. It then runs the JS check using the [existing collector](../code/Hww.mjs). For the separate orbit lemma run `python3 -B Orbit25.py` in this directory. The author used prebuilt Core modules and the pinned compiler. The printed dependencies of the ordinary tests in §§1–3 are contained in the standard Lean axioms. The finite HWW results also trust the [existing native rank calculation](../../burnside-5/Burnside5/Core/PCStep.lean) and the local native collection of the fifth iterate. The implication from $a\notin D$ to infinitude is independent of both native calculations.
