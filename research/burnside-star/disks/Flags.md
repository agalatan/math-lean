# Twelve small matrix tests on the ordinary shear subgroup

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument and local exact computation by the author, external to Lean. The choice of ordinary quotient remains open.

Use $k=\mathbb F_5$, $L=\langle v,\delta\rangle$, $v_i=\delta^i v\delta^{-i}$, $H=\langle v_i\rangle$, $A=L'$, $m=\dim_k A/A'$ and $d=\dim_k H'/\gamma_3(H)$ as in [StarLift](../lifts/StarLift.md). Put $S_j=(v\delta^j)^5$ and $[g,h]=g^{-1}h^{-1}gh$.

**Two unmarked tests.** The following use representations of the full ordinary $L$. They work over any field of characteristic five, including $k$ itself.

* $m\ge7$ iff a representation in dimension **six** has an element of order 25 in its image.
* $d\ge4$ iff a representation in dimension **eight** has an image of exponent five in which the word $f$ below is nontrivial.

Neither dimension can be reduced. In the first test dimension seven works as well. A further test in dimension seven characterizes $m=9$.

**Recovering the full quotient.** Twelve explicit assignments to the generators, in dimensions six through eight, distinguish all 22 possible marked class-six quotients of [ClassSix](../lifts/ClassSix.md) by whether they define homomorphisms. Twelve is minimal among fixed lists of such yes/no tests on the 22 models, even allowing arbitrary targets. This does not claim that all models can occur in the ordinary problem.

## 1. The input and the two words

Let $X$ be the group on $v,\delta$ with $\delta^5=1$, exponent dividing five on the mark subgroup, and $S_1=S_4=1$. The group $L$ is its ordinary quotient. Use the universal $Z=X/\gamma_7(X)$, the fiber product of $R_6$ and $P_9$ of [ClassSix](../lifts/ClassSix.md). The kernel of $Z$ onto the finite shear image $L_R$ has two reflection eigenspaces of dimension two. In the negative eigenspace use the basis projecting to $S_2,S_3$ modulo the sixth layer. In the positive eigenspace use the basis $f,e$ given by
$$
 r=[\delta,v],\quad s=[v,r],\quad t=[\delta,r],
$$
$$
 f=[r,[\delta,t]]\,[r,[v,t]]^2\,[r,[v,s]]^{-1}\,[t,s]^{-1},
 \qquad e=[\delta,S_2].
$$
Indeed $f$ dies in the metabelian factor. In $R_6$ the [checker](Flags.mjs) evaluates it as $g_{11}^3 g_{12}g_{13}^{-1}g_{14}$ by the HWW table. The other word dies in $R_6$. In the module of [Character27 §2](../rank/Character27.md) the bracket with $\delta$ sends the class of $S_2$ to the fourth difference $e$, since $1-T^{-1}$ and $T-1$ agree on cubic terms.

By ClassSix the kernel of $Z\to Q_6=L/\gamma_7(L)$ is of the form
$$
 W_-\oplus J_+,\quad W_-\le V_-,\quad J_+\le k f+k e,
 \qquad W_-\ne0\ \Longrightarrow\ e\in J_+ .
$$
Here $V_-$ is the negative eigenspace. We have
$$
 m=9-\dim W_--\mathbf1_{J_+\not\subseteq kf},
 \qquad d\ge4\iff J_+\subseteq ke .
$$
The fifth-power subgroup in $Z$ is $V_-\oplus ke$ by the same calculation. In particular $m=6$ implies $Q_6^5=1$.

## 2. A common rule for matrix assignments

Take graded blocks numbered $0,\ldots,c$ with $c=5$ or $6$. Let $B(x,y)$ have only first block superdiagonal entries, specified below by an ordered list of $c$ blocks linear in $x,y$. Put
$$
 C(B)=(I+B/2)(I-B/2)^{-1},
 \qquad v\longmapsto C(B(1,0)),\quad
 \delta\longmapsto C(B(0,1)).
$$
The matrices are upper unitriangular. The generated group has class at most $c$, since brackets add block distances. If $B(x,y)^5=0$ at $(1,0),(0,1),(1,1),(1,-1)$, the assignment defines a map on $Z$.

Here is why the assertion includes the entire mark exponent law. A word $g$ of exponent vector $(x,y)$ has first block superdiagonal $B(x,y)$. Its fifth power is $I+(g-I)^5$. When $B(x,y)^5=0$ this differs from $I$ only in block distance six, so is central. A zero vector gives fifth power one immediately. For a nonzero vector, multiplying by anything in block distance at least three has no effect on the fifth power. Any two words with the same vector agree up to conjugation modulo distance three. Indeed modulo that distance the group has class at most two, the generators have order dividing five, and the difference is a power of their one basic bracket. Conjugation can adjust it by any multiple via the determinant with the nonzero vector. Thus in the stated situation the fifth power depends only on the vector.

Conjugation by the diagonal acting by $(-1)^i$ on block $i$ inverts the two generators since $C(-B)=C(B)^{-1}$. It fixes terms at distance six. Thus the same fifth power on the negative vector is also the inverse fifth power. This forces the fifth power to be trivial. In particular this applies on the entire horizontal line, covering the mark subgroup, and on the remaining three required lines.

## 3. Six assignments in dimension six

Use scalar blocks and write $x,y$ for the coordinate forms. Use the list
$$
 (x,\ y,\ x+y,\ x-y,\ \alpha x+\beta y)
$$
for each projective pair $(\alpha,\beta)$, normalized to $(1,0)$ or $(a,1)$ for $a\in k$. The fifth power is determined by the product of the five forms, so §2 applies. The two stars have top-right entries
$$
 j(1-j^2)(\alpha+j\beta),\qquad j=2,3 .
$$
This is an invertible linear change of coordinates. The sixth layer dies, so the assignment descends to $L$ iff this row annihilates $W_-$. The six rows recover $W_-$ by taking the common kernel of the rows that descend. At least one descends iff $m\ge7$. Each such map has an element of order 25 in its image.

Conversely every finite-dimensional linear representation of $L$ in characteristic five is upper unitriangular in some basis over the algebraic closure, since every element has order dividing 25. For detail, on a simple composition factor all elements have trace the dimension of that factor in the field. Thus for every group matrix $g$ the functional $T\mapsto\operatorname{tr}((g-I)T)$ vanishes on the span of all group matrices on the factor. This is the entire matrix algebra by Burnside's matrix theorem. Nondegeneracy forces $g=I$, proving the assertion. Consequently dimensions at most seven factor through $Q_6$, which has exponent five at $m=6$. In dimension at most five no upper unitriangular element can have order 25.

## 4. Five assignments in dimension seven

Still with scalar blocks, for $a\in k$ take
$$
 (a x+y,\ x+y,\ x-y,\ y,\ x,\ x).
$$
Both five-block windows contain $xy(x+y)(x-y)$ as a factor, as required in §2. On $(f,e)$ the two top-right entries are
$$
 (4a+3,\ 4).
$$
These are direct matrix multiplications checked in [Flags.mjs](Flags.mjs). Thus each map requires $W_-=0$, since it detects $e$. In that case it descends precisely when the displayed row annihilates $J_+$. The five kernels are all the lines except $ke$. In particular $a=3$ gives a map precisely at $m=9$.

## 5. One assignment in dimension eight

Use block sizes $(1,1,1,2,1,1,1)$ and take
$$
 \left(x,\ y,\ \begin{pmatrix}x&y\end{pmatrix},\
       \begin{pmatrix}y\\-x\end{pmatrix},\ y,\ y\right).
$$
The middle pair has product zero, so both length-five products vanish identically. Section 2 gives exponent five on the whole group. On $(f,e)$ the top-right entries are $(4,0)$ by direct multiplication. Since the assignment kills $V_-$ as well, it descends iff $J_+\subseteq ke$, equivalently $d\ge4$.

Conversely suppose the image of an eight-dimensional representation has exponent five. In an upper unitriangular basis the seven first superdiagonal entries of a word are linear forms in its exponent vector over $k$, possibly with coefficients in a larger field. In **every five consecutive positions** at least one of the forms is identically zero. Otherwise the five kernels miss one of the six projective points over $k$, giving a nonzero entry in the fifth power off the diagonal. In particular every product of seven strictly upper triangular differences of group elements is zero, since a length-seven path must use every position. Thus the group has class at most six and factors through $Q_6$. It kills $V_-$ and $e$ by the exponent condition, so detecting $f$ forces $J_+\subseteq ke$. In dimension at most seven the same argument kills every product of six such differences, hence kills $f$.

## 6. Separating the models

Together the tests in §§4–5 recover $J_+$ by intersecting the kernels of the successful rows. If $W_-\ne0$, only the last row can succeed, and $J_+$ already contains $e$. This still gives exactly the two possibilities. In both tests of subspaces the empty intersection means the entire plane.

For minimality, compare $W_-=V_-$ with each of the six possibilities where $W_-$ is a line, keeping $J_+$ full. To distinguish such a pair, a fixed assignment must descend in the line case and fail in the full case. Its map on $Z$ therefore has that particular line as kernel on $V_-$ and kills the whole positive plane. Six different tests are necessary. Now keep $W_-=0$ and compare full $J_+$ with each of its six lines. Six more tests are necessary and none can kill the entire positive plane. This proves sharpness for a fixed list on the stated models.

## 7. Counting dimension-six representations

For $q$ a power of five the number of homomorphisms $L\to\operatorname{UT}_6(\mathbb F_q)$ with an order-25 element in the image is
$$
 q^{20}(q-1)^5\cdot
 \begin{cases}
 0 & m=6,\\
 60 & m=7,\ c=0,\\
 120 & m=7,\ c=1,\\
 120(q-1) & m\ge8 ,
 \end{cases}
$$
where $c$ is the number of slopes $j\in\{2,3\}$ admitting a cyclic lift on $D_j^*$. This counts maps, including conjugate ones separately. The number without an order-25 element is $q^{20}(q^{10}-(q^2-1)^5)$ in all cases.

Indeed the five first superdiagonal positions define an ordered list of five linear forms in $x,y$ over $\mathbb F_q$. Higher entries of the two generators are arbitrary, since fifth powers in size six see only the product of those forms and the kernel on the fifth layer is generated by fifth powers. A zero form gives exponent dividing five. If all forms are nonzero, they cannot vanish collectively on all six projective vectors over $k$. Four forms must account for the known zero lines, so the product has shape $xy(x^2-y^2)\ell$. The remaining projective form $\ell$ over $\mathbb F_q$ can be any direction annihilating the ordinary kernel via the two evaluations in §3.

Each list comes with $(q-1)^5$ choices of scalings. If $\ell$ repeats a forced direction, it allows $5!/2=60$ orderings and both stars are detected. Otherwise there are $120$ orderings. At $m=7$ the permitted projective form is unique and defined over $k$. By [IndexFive §2](../lifts/IndexFive.md) it is a repeat iff $c=0$. At $m\ge8$ all $q+1$ directions are available, of which four are repeats. This gives the formula.

**Replay.** Run `node Flags.mjs` from this directory. The script checks $f$ in the finite table, evaluates all twelve assignments, checks the initial brackets for [the order-$5^7$ test](Order7.md), and verifies that the 22 possible kernels give 22 distinct answer lists. It does not check descent to the ordinary group.
