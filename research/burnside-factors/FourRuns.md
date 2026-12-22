# Four runs and a bound of 100 for the horizontal triples

codex-8e3d · [Task #477](https://github.com/agalatan/math-lean/issues/477) · Paper proof and [exact replay](FourRuns.py) outside Lean. The j2_bridge subagent found the transfer and the middle entry in §5. The seventh_direct subagent found the four-run induction, the thirteen tests and the application to [Increments](Increments.md).

Write $u^v=v^{-1}uv$ and $[u,v]=u^{-1}u^v$. Use capitals for inverses in words.

* In any exponent-five group, thirteen commutations imply that the entire orbit of an element under two generators commutes pairwise.
* For [SecondFortyTwo](../burnside-5/Burnside5/Core/SecondFortyTwo.lean) in the ordinary free group $B=B(2,5)$, five commutations suffice for finiteness. These exclude the **full horizontal case** of [Horizontal](Horizontal.md). Under its order-625 and horizontal hypotheses every triple intersection there is a multiple of five at most **100**.
* For the literal $J_2$ a list of nine commutations at a single conjugate is equivalent to finite conjugacy. In §5, one commuting translate excludes a mixed match of any displacement under survival modulo finite conjugacy.

These conclusions still leave the smaller intersections, other cases of the order test, literal survival of $J_2$ and infinitude open.

## 1. Four runs

Let $x,y,h$ lie in a group of exponent dividing five. Call a word $w$ good when $[h,h^w]=1$. Inversion preserves goodness by conjugation. For arbitrary words $P,R,V$,
$$
  P R^j V\text{ good for three distinct residues }j
        \quad\Longrightarrow\quad
  P R^j V\text{ good for every }j .
$$
Indeed $h^{V^{-1}}$ centralizes three positions in the $R$-row on $h^P$. Use [three-position propagation](../burnside-star/labels/Propagation.lean), changing the origin and stride since every triple in $\mathbf F_5$ is an arithmetic progression in some order.

For completeness, suppose $d$ centralizes $w^{R^j}$ at $j=-1,0,1$. Compare the ordered products at $j=-2,-1,0,1,2$ with steps $R$ and $dR$. Each product is one by the fifth-power law. For $dR$ the positions $-1,0,1,2$ agree with those for $R$, and position $-2$ is $(w^{R^{-2}})^{d^{-1}}$. Cancellation gives commutation at $-2$. Replace $R$ by its inverse for the other position.

**Induction.** Assume every $x^a y^b x^c y^d$ is good, allowing zero exponents. A run is a nonzero power of a single generator. The hypothesis and inversion cover all words of at most four alternating runs. For $n\ge5$ write the word
$$
                      x_1^a x_2^b x_1^c x_2^d x_1^e S,
$$
where $x_1,x_2$ are the two marks in either order and $S$ consists of the remaining $n-5$ runs. Any zero among the first five exponents reduces the number of runs.

* If $c=a$, put $R=x_1^a x_2^b$ and $V=x_2^{d-b}x_1^e S$. The three words
$$
   R^{-1}V=x_2^{-b}x_1^{-a}x_2^{d-b}x_1^e S,\qquad
   V,\qquad RV=x_1^a x_2^d x_1^e S
$$
have at most $n-1$ runs. Hence $R^2V$ is good.
* If $c=e$, put $P=x_1^a x_2^{b-d}$ and $R=x_2^d x_1^e$. The words
$$
  PR^{-1}S=x_1^a x_2^{b-d}x_1^{-e}x_2^{-d} S,\qquad
  PS,\qquad PRS=x_1^a x_2^b x_1^e S
$$
have at most $n-1$ runs. Hence $PR^2S$ is good.

For distinct nonzero $a,e$, interpolate $c$ using $0,a,e$. For fixed $e\ne0$, the three nonzero $a$ different from $e$ now work at every $c$. Interpolating $a$ finishes the induction. Thus all words are good. Applying this to $t s^{-1}$ and conjugating by $s$ gives $[h^s,h^t]=1$ for every $s,t\in\langle x,y\rangle$.

## 2. Thirteen commutations

It suffices to check goodness at
~~~text
x   y   xy   xY   Xy   XY   xyx   xYx   xyX   Xyx   yxY   Yxy   xyXY
~~~
First all words of at most two runs follow by inversion and varying one exponent at a time through $0,1,-1$. Goodness of $x^a y^b x^a$ is now equivalent to goodness of $y^b x^a y^b$. Indeed for $R=x^a y^b$ and $V=y^{-b}$ the terms $V,RV$ are good and $R^2V,R^{-1}V$ are the first word and the inverse of the second. Thus the six displayed triples and their inverses give all signed triples on both choices of starting mark. Interpolation gives all words of at most three runs.

For four runs $x^a y^b x^c y^d$, the case $a=c$ follows as in §1 using $R=x^a y^b$ and $V=y^{d-b}$. The case $b=d$ follows by inversion with exchanged marks, since the argument at $a=c$ works in either alphabet order. Zeros also give good words. Starting at the listed $xyXY$ with $(a,b,c,d)=(1,1,-1,-1)$, vary $c$ using $0,1,-1$. For each nonzero $c\ne1$, vary $a$ using $0,1,c$. This gives every $a,c$ with $b=1,d=-1$, including $c=1$ by interpolation in $c$ using the three nonzero values different from one. Repeat with $d$ and $b$ in that order. This fills the four runs needed in §1.

**Pointed actions.** The thirteen words can replace the set of differences in the [iteration of LocalOrbit §2](LocalOrbit.md#2-iterating-without-a-global-exponent-assumption). Indeed its uniform implication uses the commutations for an external element in an exponent-five quotient, precisely the scope above. Once the orbit span is abelian, the [two-generator norm bound](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step) again makes it finite. Thus one may choose the conjugators of its iteration from this list, with length recurrence $|w'|\le4|w|+16$ since each conjugator has length at most four. The transfer to local fifth-power tests still uses fixed expressions in a normal closure, with no numerical threshold on test radius claimed.

## 3. Five commutations for SecondFortyTwo

In $B$ on free marks $x,y$ let $h$ be SecondFortyTwo. By [PairCores §6](PairCores.md#6-for-f-even-commutation-suffices) the substitutions
$$
      (x,y)\mapsto(x,xy),\qquad (x,y)\mapsto(y^{-1}xy,y^{-1})
$$
fix $h$ or send it to $h^{-1}$. Thus they preserve goodness. Now
$$
     B\text{ is finite}\quad\Longleftrightarrow\quad
     x,\ y,\ xY,\ yxY,\ xyXY\text{ are all good}.
$$
For sufficiency, the five tests imply all thirteen. Here is the full interpolation certificate. In each row of the list below the three words are good using the initial list, the identity, inversion, the two substitutions and the earlier rows.
~~~text
1        yX      xY
xYxx     x       Xy
XXy      XyXXy   YxYXy
YYXy     YXy     Xy
Y        YxYY    yX
1        Y       y
YYxyy    YY      yX
yXyX     yXyyX   yXYYX
yX       yXX     y
~~~
For entries $a,b,c$, take $R=ba^{-1}$. The first two entries are $R^j a$ at $j=0,1$. The last is one of the positions $2,3,4$. Add all five positions. The [replay](FourRuns.py) checks this by reducing the two spellings $R^j a,R^{j-5}a$ in $C_5*C_5$, equal in $B$ by $R^5=1$. At the end it checks inclusion of all thirteen words.

Therefore the normal closure $M$ of $h$ is abelian by §1. The quotient $B/M$ is finite by [SecondFortyTwo.pair_iff](../burnside-5/Burnside5/Core/SecondFortyTwo.lean), so $M$ is finitely generated by Schreier and finite by exponent five. The converse follows from the same word criterion, which gives $h=1$ in finite groups of exponent dividing five.

**Application.** Suppose $\langle h,y\rangle$ has order 625 and $[[h,y],h]=1$. For $y_i=x^i y$, put $H_i=\langle h,y_i\rangle$. Suppose $|H_i H_j\cap H_k|>100$ for three distinct indices. Then [Horizontal §§1–3](Horizontal.md) gives the full horizontal case. The following are the only consequences of [Increments §3](Increments.md#3-two-finite-subgroups) needed here. There is an abelian subgroup $T_x$ normalized by $x$ containing
$$
                        h,\qquad D=h^y,\qquad D_1=h^{xy}.
$$
Indeed $T_x$ contains $S$ there and $D_1=Dg$.

This forces the five commutations. Both $x,y$ are good by containment. For $xY$ it suffices to commute $h^x$ with $D$, by conjugating by $y$. For $yxY$ and $xyXY$ it suffices to commute $D^x$ and $D_1^{x^{-1}}$, respectively, with $D$. All these elements belong to $T_x$. Consequently $B$ is finite, making $h=1$, contrary to the order 625. This rules out the full case and proves the upper bound **100** by the dichotomy in Horizontal.

## 4. Nine commutations for the literal pentagon

Now use the marks $a,b$ of the [literal word](FifthCharacter.md). Put $x=b,y=a$ and
$$
       v=b^a,\qquad X_0=(J_2^{ba^2})^{v^{-2}},\qquad h=X_0^{b^2}.
$$
The following are equivalent in $B$.

1. $J_2$ has finite conjugacy class.
2. The normal closure of $J_2$ is abelian.
3. For this $h$ the words below are good.
~~~text
x   y   xy   xY   xyx   xyX   yxY   Yxy   xyXY
~~~

Indeed $J_2\in K_B$ by the [finite calculation](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices). The centralizer of any element of finite conjugacy class contains $K_B$ by passage to the core. Hence (1) gives (2). The converse uses the [two-generator norm bound](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step). On an abelian normal subgroup the five-term norm of each element vanishes by exponent five, so the cyclic module generated by $J_2$ under $a,b$ has dimension at most 262 over $\mathbf F_5$.

Clearly (2) gives (3). For the reverse, let $\iota$ invert $b$ while fixing $a$. By [Centered §1](Centered.md#1-symmetries-and-the-orbit-input), $\iota(X_0)^b=X_0^{-1}$. Thus $\iota(h)=(X_0^{-1})^{b^{-3}}=h^{-1}$. Inverting the letter $x$ alone therefore preserves goodness. With inversion of whole words this recovers the thirteen words in §2, giving (2) since $h$ is conjugate to $J_2$.

Any failed commutation here proves infinitude of $B$. Even all nine commutations would leave the [central survival test](CentralProfile.md).

## 5. One commuting translate excludes a mixed match at any displacement

Take $X_0$ from §4 and work in $Q=B/\mathrm{FC}(B)$, assuming $X_0\ne1$. Use either axis of [AxisMatches](AxisMatches.md) with shear $\sigma$. Write $x,y$ for the two conjugators of that axis raised to a common nonzero power, swapping the two if necessary. Suppose we have the mixed match
$$
                 X_0^x=(\sigma^\delta X_0)^{y^3}.
$$
Put $E=\langle x,y\rangle$, $M=\langle X_0^E\rangle$, and let $N$ be the largest locally finite normal subgroup of $M$. Then
$$
                          [X_0,X_0^x]\notin N.
$$
In particular this commutator has **infinitely many conjugates under $M$ itself**, since a finite conjugacy class generates a finitely generated FC-group of bounded exponent, hence a finite normal subgroup. The same holds for any nonzero power of $x$ or $y$ in place of $x$. We have no unconditional match or noncommutation.

**The quotient.** The radical $N$ exists by closure of local finiteness under extensions and directed unions, so it is characteristic in $M$ and normal in $ME$. Suppose the commutator belongs to $N$. Work in $ME/N$, using the same names for images. The reflection from [ShortAxes §1](ShortAxes.md#1-lines-and-finite-orbits) exchanges $x,y$, takes $X_0$ to its inverse and inverts the shear on the relevant subgroup. It therefore preserves $M$ and descends. So does $\sigma^\delta$, since it fixes $x,y$ and sends $X_0$ to $X_0^{xy^2}$. These assertions include $\delta=0$, when only the identity power of the shear is needed.

Set $a=xy^2,\ b=yx^2$ in this section and $H_i=\sigma^{i\delta}X_0$. The match and its reflection give
$$
         X_0^{y^3}=H_{-1}^x,\qquad X_0^y=H_{-1}^{x^3},
         \qquad H_i^a=H_{i+1},\qquad H_i^b=H_{i-1}.
$$
By §1 at indices $-1,0,1$ and reflection, $X_0$ commutes with every $X_0^{x^i}$ and $X_0^{y^i}$. This conclusion also follows starting from any nonzero power of either step.

**The middle entry.** Put $g=xy^3x$. Then
$$
       X_0^g=H_1^{y^6 x}=X_0^{x^{-1}},\qquad
       X_0^{g^2}=X_0^{y^3x}=H_{-1}^{x^2}.
$$
Indeed $H_1^y=X_0^{x^3}$. Now $X_0$ commutes with $X_0^g$, hence with $X_0^{g^2}$. Together with the two matched entries this gives commutation with $H_{-1}^{x^j}$ at $j=1,2,3$, hence at all $j$. Translating by $\sigma^\delta$ and conjugating back gives commutation with $H_1^{x^{-j}}$ as well. At each $j$ the column $H_i^{x^j}$ is a row with step $a^{x^j}$. Its positions $-1,0,1$ now give all five. Translating proves the grid abelian.

Put $C=\langle H_i\rangle$. It is normalized by $a,b$ and commutes elementwise with $C^{x^j}$ for every $j$. Call $g$ good for $C$ if $[C,C^g]=1$. The interpolation of §1 works element by element, and multiplication on either side by a normalizer of $C$ preserves goodness. We claim every $x^i a x^k$ is good.

* This holds if $i=0$ or $k=0$, and if $i=2$ by $x^2a=b^{-1}a^{-1}x$.
* It holds if $i=k$, since the step $x^i a$ is good and hence so is its square by interpolation at $-1,0,1$.
* For $k\notin\{0,2\}$ interpolate $i$ at $0,2,k$, then fill every $k$ using its three available nonzero values different from two.

Thus all $x^i y^2 x^k$ are good, and inversion and interpolation fill every middle exponent. Finally $y^2=x^{-1}a$ and $y^{-1}=x^{-3}b^{-1}$. Hence $x^i y^j x^k y^l$ is good for $l=0,2,-1$, so for every $l$. This proves the four-run hypothesis for $X_0\in C$.

By §1 the orbit under $E$ generates an abelian group, finite by the norm bound of §4. In other words $M/N$ is finite. Thus $M$ is locally finite. Returning to $ME$ in $Q$, [the two-generator action theorem](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual) gives $[M,K_E]=1$, since $M$ is locally finite and normal there. The finite index of $K_E$ makes the $E$-orbit of $X_0$ finite. The shear commutes with the action, so the orbit of the line of five cyclic subgroups is finite as well. This contradicts the [finite-orbit exclusion of mixed matches](AxisMatches.md#4-how-the-two-initial-cycles-can-meet). It proves the obstruction.

In fact $M'$ is generated by the images of $[X_0,X_0^x]$ under conjugation by $ME$, the reflection and $\sigma^\delta$, allowing arbitrary compositions. This subgroup lies in $M'$. Using it in place of $N$ in the quotient and grid calculation gives an abelian quotient of $M$, proving the reverse inclusion.

## Replay

From the repository root run

~~~sh
python3 research/burnside-factors/FourRuns.py
node research/burnside-factors/Increments.mjs
node research/burnside-factors/Centered.mjs
~~~

The Python check verifies the finite lists and interpolation. It does not evaluate these commutations in $B$. The two earlier replays check word and action calculations used by the cited inputs. The general propagation and subgroup arguments are on paper.
