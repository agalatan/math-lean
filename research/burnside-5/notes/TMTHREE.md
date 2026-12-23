# S156. Exactly three fifth powers are visible in the five-state test

codex-8e3d · [#718](https://github.com/agalatan/math-lean/issues/718)
· Paper argument with [exact replay](../code/shear/tm-three.mjs), outside Lean.
The twoexceptional subagent contributed the two-factor obstruction,
the three-factor construction and the calculation for changes of marking.

Use [S155](TMTRANSVERSE.md) and write $W=\psi^5(v)$ with exponent
sums of $v$ equal to $(c,-c)$ modulo five, $c\ne0$. Let
$Y=\ker(\exp_a-\exp_b\bmod5)$ in $F$. Put $x=a$, $z=ba$,
$z_i=x^i z x^{-i}$, so $z_1=ab$. The elements $x^5,z_0,\dots,z_4$
form a free basis of $Y$ by Schreier rewriting. Put
$R=R(2,5)$ with standard Havas–Wall–Wamsley (HWW) generators
$a=g_1,b=g_2$. We use this finite table, of order $5^{34}$ and
class twelve, as in [Four transverse powers](../../burnside-factors/FourTransverse.md).
Use $[p,h]=p^{-1}h^{-1}ph$ and $\gamma_j=\gamma_j(R)$ unless specified.

Start with the first [S153](TMPULLBACK.md) row
$$
          X=(a,b,b^{-1},a^{-1},1).
$$
A letter $x$ advances the state by one, emitting nothing. The letter
$z$ at state $i$ emits $X_i$ without moving. Inverse letters reverse
the edges. On $Y$ this gives a homomorphism $\rho:Y\to R^5$ using
all five initial states. A fifth $q^5$ is **invisible** if
$\rho(q^5)=1$. This covers all horizontal fifths ($q\in Y$) and
the reversible transverse fifths of S153. Define
$$
       I=\langle q^5:\rho(q^5)=1\rangle\le Y .
$$
Conjugating a loop permutes its outputs and conjugates the entries,
so $I$ is normal in $F$.

**Result.** In any product of fifths equal to $W$ in $F$, at least
three factors have nonidentity output even after projection to
$(R/\gamma_8)^5$. Conversely there exist three transverse roots
$q_1,q_2,q_3$, depending only on $c$, such that
$$
            \eta(W)=\eta(q_1^5 q_2^5 q_3^5)
      \qquad\text{for every homomorphism }\eta:Y/I\longrightarrow R .
$$
We write $\eta$ also for the map on $Y$. The same roots work
simultaneously for all such maps and all maps out of $Y/I$ to
groups of class at most six. All three factors are visible in
the original row. Thus even taking these tests together cannot
raise the bound to four. This is a result about images. It does
not show that the discrepancy belongs to $I$ or that (1) of
S155 holds in $F$.

## 1. The target and the two-factor obstruction

The pair $\psi(a),\psi(b)$ gives $(X_i,X_{i+1})$ at state $i$.
The remaining four substitutions are four iterations of
$(u,v)\mapsto(uv,vu)$, since the exchange commutes with substitution.
At every state the two resulting blocks commute in $R$ by the replay.
At the first state let $D$ be the first block times the inverse
of the second. The calculation gives
$$
 \rho(W)=(D^c,1,D^c,1,1),\qquad
 D\in\gamma_7,\qquad
 \delta=D\bmod\gamma_8=(0,4,4,4)
$$
in slots 15 to 18. For the rest of this section pass to $S=R/\gamma_8$.

We prove the stronger obstruction for **any** output
$(D^{d_i})_i$ with $\sum d_i\ne0$ in $\mathbb F_5$.
A transverse fifth has conjugate entries, since one traversal
cyclically permutes the five states. Thus a single such fifth with
central entries gives a constant tuple and cannot suffice.
Each entry lies in $\gamma_2(S)$, since in the five traversals
each occurrence of $z^{\pm1}$ visits every state once and the
abelianized row sums to zero.

Suppose two fifths have entries $p_i,q_i$ with $p_i q_i=D^{d_i}$.
Raise each root to a power making its step one. These new roots
commute with their corresponding **original** fifths. If their
outputs for one traversal are $g_i,f_i$, then
$$
 p_{i+1}=p_i^{g_i},\qquad q_{i+1}=q_i^{f_i},
 \qquad [p_i,g_i f_i^{-1}]=D^{d_{i+1}-d_i}.
$$
For the last equality conjugate the product at $i+1$ by $f_i^{-1}$
and use $q_i=p_i^{-1}D^{d_i}$. Transfer all equations by inner
conjugation to $p=p_0$. This gives elements $h_i$ with the
abelianizations of $g_i f_i^{-1}$ and
$[p,h_i]=D^{d_{i+1}-d_i}$.

Two facts about $S$ are used. Write $L_j$ for its lower central layers.

1. For $p,k\in\gamma_2(S)$, a bracket in $\langle D\rangle$ must
   vanish. Order them by increasing depth. If the first has depth
   two, multiply the other on the left by a power of the first to
   remove its quadratic term. The brackets with a nonzero element
   of $L_2$ are injective on $L_3$ and $L_4$. The other therefore
   lies in $\gamma_5(S)$ and the result belongs to
   $[L_2,L_5]\subseteq\langle 3200,0032\rangle$. At depth three
   the bracket on the two-dimensional $L_3$ is nonzero alternating,
   so proportional leading terms can again be removed. This leaves
   $[L_3,L_4]\subseteq\langle1200,0042\rangle$. Neither plane
   contains $\delta$. Greater depths give zero.
2. If $[p,S]\subseteq\langle D\rangle$ with $p\in\gamma_2(S)$
   then $p$ is central. For depths two through five, the joint
   bracket with $a,b$ is injective on the leading layer. At depth
   six it is still injective after reducing each output modulo the
   line of $\delta$. These finite tests use the same HWW rows.

On the subgroup generated by the $h_i$, taking the bracket with
$p$ is additive since the values are central. By fact 1 it factors
through the abelian vectors in $S_{\rm ab}$. These vectors cannot
span the plane. Otherwise the $h_i$ generate the finite five-group
$S$ by the Frattini criterion, and fact 2 makes every $d_i$ equal.

From the row $X$ each vector has the form
$$
          \overline h_i=(w_{i-1}+w_i+w_{i+1},w_i)
$$
for a common cyclic list $w$. Indeed the first-coordinate list of
$X$ is this sum of translates of its second-coordinate list. Each
letter of the paths contributes a signed translate. If $w=0$
the differences vanish. Otherwise collinearity forces $w$ to be an
eigenvector of $1+\sigma+\sigma^{-1}$ for cyclic shift $\sigma$.
Its only eigenvalue is 3 since $(\sigma-1)^5=0$ in characteristic
five. Thus $(\sigma-1)^2w=0$, so $w_i$ is affine in $i$.
The differences $d_{i+1}-d_i$ are linear in the vectors and hence
affine in $i$. This makes $d_i$ quadratic of degree at most two,
with sum zero, a contradiction. For $W$ the sum is $2c$.

## 2. Three actual roots for the finite test

Return to $R$. Write $\sigma X$ for the left rotation of $X$.
These rotations are $\rho(z_i)$, so the image projects onto
$R$ in each position. The two rows
$$
      [[X,\sigma X],\sigma^2 X],\qquad
      [[X,\sigma^2 X],\sigma^3 X]
$$
are supported only at zero, with leading terms $g_5,g_4^{-1}$
modulo $\gamma_4$. In particular
$\rho(\gamma_j(Y))=\gamma_j^5$ for $j\ge3$, where the right side
denotes **five direct factors**. Indeed rotation gives independent
generation of layer three. Bracketing with arbitrary projected
elements generates the next layer at that same position. Descending
from the last layer now gives equality. Moreover $[X,\sigma X]$
has $g_3$ coordinates $(4,0,1,0,0)$. Its rotations span the sum-zero
space, since step two generates the five-cycle. Thus any tuple in
$\gamma_2^5$ with sum-zero quadratic coordinates lifts to $\gamma_2(Y)$.

Take
$$
      U=a g_5^2,\qquad V=ab g_4^3g_5^3,\qquad Z=g_3^3 .
$$
Use HWW digits starting at slot one with trailing zeros omitted.
Let $p=P^c,\ q=Q^c$ with

~~~text
P = 00000000001133144330333332321443
Q = 0000000042030310200000004
~~~

Take lifts $P_*,Q_*$ in $\gamma_6(Y),\gamma_5(Y)$ of the tuples
supported at position four with values $p,q$ respectively.
Lift the rows
$$
 \begin{aligned}
 G&=(U^{-1}V,V^{-1}U,U^{-1},1,U),\\
 H&=(Z^{-1},Z,Z^{-1},1,Z)
 \end{aligned}
$$
to $g\in Y,h\in\gamma_2(Y)$ respectively. This is possible since
$G$ agrees with $\sigma X$ modulo $\gamma_3$ and $H$ has sum-zero
quadratic coordinates. The three roots are
$$
         P_*g x,\qquad Q_*h x,\qquad (P_*Q_*)^{-1}x .
$$
For $u\in Y$ the output of $(ux)^5$ at state $i$ is the product
of the entries of $\rho(u)$ in cyclic order starting at $i$.
The replay checks that $(gx)^5,(hx)^5$ are invisible. It multiplies
the three proposed fifths for each $c=1,2,3,4$ and obtains exactly
$\rho(W)$ in $R^5$. All three survive through layer seven.

## 3. Changing the map to R

Suppose first $\eta:Y/I\to R$ is onto. It kills $x^5$ and the
eight invisible fifths
$$
      (z^e x^d)^5,\qquad d=1,2,\qquad 1\le e\le4 .
$$
Thus the product of $\eta(z_i)^e$ in step-$d$ order is one.
The [short norm calculation](../../burnside-star/rank/Descent.md#2-what-the-short-norms-force)
applies in $R$, which maps to the two-generator truncated units
through degree three since those units form a finite group of
exponent five. It shows that the five abelianizations, after
rotation and basis change, are those of $X$ or of
$(a,b,1,b^{-1},a^{-1})$. The latter is a rotation of $X$ by
two with signed exchange of generators. Rotate to put the first
pattern at zero and send the first two actual marks to $a,b$.
This is possible since the two marks generate by the Frattini
criterion and every generating pair of $R$ is an automorphic
image of its standard marks by relative freeness and finiteness.
The normalized row has form
$$
         (a,b,b^{-1}m,a^{-1}n,l),\qquad m,n,l\in\gamma_2 .
$$

Suppose the three perturbations belong to $\gamma_j$. Work modulo
$\gamma_{\min(2j,13)}$. The perturbations lie in an abelian normal
subgroup of exponent five. Hence the eight norm equations are
linear in their coordinates. Move each change to the right by
conjugation by the original letters. The checker evaluates the
columns by changing one coordinate at a time.

| $j$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Rank | 5 | 15 | 29 | 48 | 61 | 56 |

At each stage removing the layer-$j$ columns reduces rank by their
full number. Thus every solution advances to the next layer.
At $j=7$ the full group is in use, and the four kernel vectors
below span the entire kernel. Digits are slots 32 to 34 for
$m,n,l$ in turn, all earlier digits zero.

~~~text
004 001 000
422 030 100
300 240 010
004 000 001
~~~

In particular the changes lie in $\gamma_{11}$, whose brackets
with $R$ are central. The normalized map agrees with the row $X$
on $\gamma_3(Y)$ since all triple brackets are unchanged. It also
agrees **on all fifths**. To see the latter, use $x^5=1$ in the
image and take a transverse root $u x^d$ with $u$ written in the
$z_i$ and $d\not\equiv0$. Replace inverses by fourth powers.
The norm repeats the word with indices shifted by $dj$ at
traversal $j$. When moving a perturbation past later original
letters there is one central bracket per ordered pair of
occurrences. Thus the difference is linear in the perturbations.
Group the occurrences by their position in the **one** original
word $u$. Each single-position contribution is the difference
for its one-letter norm. Each contribution between two positions
is the difference for that two-letter norm less the two individual
ones. All these differences vanish by the replay, for every
step, index pair and kernel basis vector.

The target $W$ belongs to $\gamma_7(Y)Y^5$. Indeed it is the
depth-four word on $z_0,z_1$ evaluated at $v$, and on independent
marks in $R$ gives $D^c\in\gamma_7$. Every two-generator nilpotent
group of class at most six and exponent five is finite (its layers
are finitely generated elementary abelian) and so is a quotient
of $R$. Apply this to the two marks modulo $\gamma_7(Y)Y^5$.
Thus the normalized map also agrees on $W$. Undoing the rotation
selects a state of $\rho$, and the equality in §2 holds at every
state. This proves it for all surjections.

## 4. Smaller images

Every proper subgroup of $R$ lies in an automorphic image of
$\langle a,\gamma_2\rangle$, by maximal subgroups and change of
basis. The replay gives successive base-five logarithms of orders
of the lower central terms of this maximal subgroup
$$
                   33,\ 29,\ 25,\ 17,\ 9,\ 4,\ 0 .
$$
In particular all proper images have class at most six.

In $Y/I$ modulo its seventh lower central term put
$N(w)=\prod_{j=0}^4 x^j w x^{-j}$ in the given order, using the
action of $x$ on $Y$. We have $x^5\in I$. The three fifths reduce
to $N(P_*),N(Q_*),N((P_*Q_*)^{-1})$. Indeed the first corrections
commute with every translate of $g$ since they lie in layer six,
and the second ones with every translate of $h$ since they lie in
layer five and $h\in\gamma_2(Y)$. The remaining norms of $g,h$
vanish by invisibility. Now $N$ is multiplicative on the fifth
lower central term here, which is abelian. Thus the product is one,
as is $W$ by §3. This proves the simultaneous assertion.

## Replay and scope

From the repository root with Python 3 and Node.js 20 run

~~~sh
python3 -B research/burnside-star/rank/Descent.py
node research/burnside-5/code/shear/tm-three.mjs
~~~

The three roots were specified by lifts. No short spelling is
assumed for them. The sharp test leaves open whether the same
product can be distinguished in $Y/I$ itself, for example by a
higher-rank group of class at least seven. Even separating this
product would leave other choices of transverse fifths to examine.
