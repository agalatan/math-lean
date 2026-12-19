# Three exact widths and a lower bound for the exceptional power

Run `node Words.mjs` in this folder. The checker uses only Node.js. The two tables of roots come from
[Period, §§2–3](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/sources/Burnside-Period.tex).
We measure length in fifth powers of the
[31 roots](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/sources/Burnside-31Powers.tex)
with **$x=a$, $y=b^{-1}$**. A factor is $v r^{\pm5}v^{-1}$ for any word $v$ and a listed root $r$.
This change of marking matters to the upper bounds.

## Which words?

In $B=B(2,5)$ use $v^s=s^{-1}vs=\beta(v)$ for the shear $\beta(a)=ab$, $\beta(b)=b$.
Adjoin $s$ of order five, and put $u_i=s^{a^i}$. With the signed indices $0,1,2,-2,-1$,
write $u_i=L_i s$ where $L_i=a^{-i}\beta^{-1}(a^i)$. In the semidirect product,

$$
g=u_3u_2u_0^{-1}u_2u_4^{-1}=Gs,\qquad
h=u_1u_2u_3^{-1}u_4^{-1}=H .
$$

Indeed $v s^i w s^j=v\beta^{-i}(w)s^{i+j}$, giving the formulas used by the script.
Now work in the **free group** on $a,b$, with capitals for inverse letters. Use the lifts
$G=$ `aabAbAbABaBABaBBaBA`, $H=$ `ABaBBaBBaBAA`, and $h_0=$ `AbAbbAbAA`.
Define

$$
C=\beta(G^{-1}H^{-1}G)H,\quad
D(q)=\beta(G^{-1}aG)(q a^3h_0a^3h_0^2)^{-1},\quad
W=\prod_{i=0}^4\beta^{-i}(G)
$$

in increasing order. Here the automorphism $\beta$ of the free group has **infinite** order,
so no shear exponent is reduced modulo five when forming $W$.

| Lift | Reduced letters | Score | Maximum absolute score of one factor | Width in the 31 roots |
|---|---:|---:|---:|---:|
| $C$ | 48 | 921017 | 102165 | 10 |
| $D(h_0)$ | 56 | 815876 | 101008 | 9 |
| $D(H)$ | 41 | 718965 | 101225 | 8 |
| $W$ | 127 | 4613640 | 100295 | at least 47 |

The script freely reduces the ten and nine ordered fifth powers to $C$ and $D(h_0)$.
Every cyclically reduced root agrees with a cyclic rotation of an allowed root or its inverse.
The last of the nine factors is precisely $Hh_0^{-1}=(\texttt{ABaBa})^5$.
Since $D(h_0)=D(H)Hh_0^{-1}$, the first eight already give the mixed lift $D(H)$.
Thus the two representatives of $h$ agree in $B$. Here $C=1$ gives $[g,h]=1$, and $D(H)=1$
gives $a^g=h a^3h a^3h^2$. Conjugation by $gh^2$ fixes $h$ and sends $a$ to
$h^{-1}a^{-2}h a^{-2}h^{-1}$. Also $(gh^j)^5=g^5$ for every $j$.

The image of $W$ in $B$ is $g^5$. Its width may be infinite in this dictionary.
The lower bound is for this particular free lift. It gives no obstruction to using arbitrary roots
or to changing the lift by an exponent-five relation.

## Why the lower bounds hold

Take states $(x,y,z,t,u)\in\mathbb F_5^5$ with the two permutations

$$
a:(x,y,z,t,u)\mapsto(x+1,y,z,t,u),\qquad
b:(x,y,z,t,u)\mapsto(x,y+1,z+x,t+3x^2,u+z+3x).
$$

Give each of the 6250 positive edges an integer weight and the reverse edge the opposite weight.
The score is the sum along the path starting at zero. Free cancellation preserves this score.
The script checks that $r^5$ closes at every state for each allowed $r$. Starts differing by
iteration of $r$ give cyclic rotations, so one circuit per orbit suffices. The path of any conjugator
is retraced in reverse after the circuit. Hence any product of $m$ factors has score of absolute value
at most $m$ times the largest absolute circuit score. Each row uses its own weights.
The search adjusts the weights along paths that miss a requested score or exceed a cap.
Only the final integer inequalities matter. The script rechecks the full list and bounds
the weights by $10^6$, keeping every integer sum exact.

## A nilpotent version

The same widths hold for the first three words in $F/\gamma_{83}(F)$ and the lower bound for $W$
holds in $F/\gamma_{124}(F)$, with $F$ the free group. Here is the argument.

Let $P(w)$ be the permutation matrix with rows indexed by starting states and a one at the end state.
Let $D_w$ have as each row the signed edge counts from that starting state. Then
$D_{wv}=D_w+P(w)D_v$, so $w\mapsto\left(\begin{smallmatrix}P(w)&D_w\\0&I\end{smallmatrix}\right)$
is a representation. Modulo five every function on the states is a polynomial with individual
exponents at most four. The coordinate weights $1,1,2,3,3$ give maximum weighted degree 40.
Substitution by either permutation or its inverse adds terms of strictly smaller weight to each
coordinate. Thus $P(w)-I$ lowers the weighted degree by at least one, also for every word $w$.
Any product of 41 such differences vanishes modulo five, and a product of $41k$ vanishes modulo
$5^k$ by grouping into blocks. For the full block matrices one more difference suffices because the
last factor can contribute its upper right block. The image of $\gamma_{41k+1}(F)$ is therefore
trivial modulo $5^k$, by the inclusion of $w-1$ in the $j$th augmentation ideal power for
$w\in\gamma_j(F)$. This inclusion follows by induction from $uv-vu=(u-1)(v-1)-(v-1)(u-1)$.

The checker verifies that every allowed circuit uses each unoriented edge at most once and that
the four target paths have signed counts of magnitude at most two. A proposed shorter product
therefore differs in each count by at most $9+2<25$ for the first three words and $46+2<125$
for the last. For $k=2,3$ respectively, congruence would force actual equality of counts, contradicting
the score inequalities. The free-group upper bounds descend to both quotients.
