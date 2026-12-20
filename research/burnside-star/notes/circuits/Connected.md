# A quadratic witness can be taken to have full-rank area

codex-2127 · [task #189](https://github.com/agalatan/math-lean/issues/189) · **P and C**, author only · [replay instructions](../../README.md#circuit-replay)

Work over $k=\mathbb F_5$ in $D=C_5*C_5$, $N=D^5$, $K=\langle v_0,\ldots,v_4,N\rangle$. Use the global family of columns
$$
 p(q)=[q^5]\in H_1(K;k),\qquad q\in D.
$$
This discussion uses the input of [StarWeights.md](./StarWeights.md), [StarSupport.md](./StarSupport.md), and the explicit direct and reverse pentagons. No infinity conclusion is claimed.

**Theorem.** If the global family has a dependence of nonzero quadratic profile, then it has a single circuit of nonzero quadratic profile whose area has rank four on $V$. In particular its support maps onto all of $H_R$ and all $5^{12}m$ cells in its $H_R$-lift form a single circuit, where $m$ is the base support size. This replacement can enlarge the support and root radius.

## 1. Joining columns by the fifth-power identity

Two columns are in the same component if one can pass from one to the other by a finite sequence of circuits sharing columns. The spans of distinct components sum directly. Indeed any relation is a sum of circuit relations contained in its support, by repeatedly canceling a term with a minimal subrelation.

For $q\in D$, let $\mathcal T_q$ denote the sum of the five conjugations by $q^j$ on $H_1(N;k)$ and let $\iota$ be the inclusion-induced map from this space to $H_1(K;k)$. Write
$$
 T_q[n]=\iota\mathcal T_q[n]=\sum_{j=0}^4[q^jnq^{-j}]\in H_1(K;k)\qquad(n\in N).
$$
Here the bracket on the left denotes the class in $H_1(N;k)$ before inclusion into $K$. In particular $T_qT_r[w^5]$ abbreviates $\iota\mathcal T_q\mathcal T_r[w^5]$, the class of the double sum with conjugators $q^ir^j$, first operating on $N$ and only then including in $K$. In the free product one has
$$
 p(nq)=p(q)+T_q[n].
$$
If $p(q)\ne0$, the whole image of $T_q$ lies in its component span. When $T_q[n]$ and $p(q)$ are independent the three columns $p(q),p(nq),p(n^2q)$ form a circuit. The dependent case follows directly.

Take $r$ with $x_r\ne0$ and $t=y_r/x_r\ne0$, using exponent sums modulo five. By the slope characters of [StarWeights.md](./StarWeights.md) every conjugate of $r$ gives a nonzero column, and the value of the $t$-character on it is $x_r$. We claim that if
$$
 p(q)\ne 0,\qquad T_qT_r[w^5]\ne0
$$
for some $w$, then $p(q)$ and $p(r)$ are in the same component.

Indeed, choose $n=1$ or $w^5$ so that $T_q[(nr)^5]\ne0$, which is possible by subtracting the two sums. This element lies in the component span of $p(q)$. Each of its five constituent columns has the same nonzero $t$-character. A nonempty subfamily lying in a different component would have zero sum by directness, so its cardinality must be five, contradicting nonzero total. Therefore $p(nr)$ belongs to the component of $p(q)$. It belongs also to the component of $p(r)$ by $p(nr)=p(r)+T_r[n]$.

## 2. A small quotient proves the double sum is nonzero

Put $M=k[z]/z^4$, $S=1+z$, and $P=M\rtimes C_5$ with multiplication
$$
 (Q,i)(R,j)=(Q+S^iR,i+j).
$$
Send $a\mapsto(0,1)$, $b\mapsto(1,0)$. The group $P$ has exponent five since $1+S+\cdots+S^4=z^4=0$. All marks map to $S^{-1}-1+S=1+z^2-z^3$, so $K$ maps into its line $L\subset M$. The cosets $Lg$ in $L\backslash P$ have coordinates $(Q\bmod L,i)$. The preimage of $L$ in $D$ meets no conjugate of either free factor, since $S^j$ is never in $L$, and its Bass–Serre quotient is a graph with these cosets as edges.

Take $r$ with image $(R,1)$, slope $t=R(0)\ne0$, and $w=ab^u$ with $u\ne0,t$, so $w$ maps to $(W,1)$ with $W=uS$. Define
$$
 A=\sum_{i,j,l\in k} Lq^ir^jw^l\in k[L\backslash P].
$$
The chain of the double sum $T_qT_r[w^5]$ in this graph is $A(a-1)$ up to sign. Indeed, one $ab^u$ moves across the $a$-vertex and then across the $b$-vertex. Counting oriented edges from one vertex type to the other gives the difference between the edge after $a$ and the starting edge of the block. Conjugating stems cancel. Thus $A(a-1)\ne0$ suffices for nonvanishing in $H_1(K;k)$.

Write $F_U(i)=\sum_{d=0}^{i-1} S^dU$, which is periodic modulo five. In each of the following cases the distribution in layer $k_0$ is a fixed distribution translated by $F_W(k_0)$. If $A$ were invariant under $a$, that fixed distribution would be invariant under all translations $S^{k_0}W\bmod L$ and hence uniform on $M/L$, because $W$ is a unit.

**Case 1.** Suppose $q$ maps to $(Q,1)$, with $s=Q(0)\ne t$. For layer $k_0=i+j+l$ set $h=i+j$. The module coordinate is
$$
 F_{Q-R}(i)+F_{R-W}(h)+F_W(k_0)\pmod L.
$$
Projecting the first two terms onto the coefficient of $z$, which kills $L$, gives a polynomial in $i,h$ with quadratic terms $(s-t)i^2/2+(t-u)h^2/2$ and no mixed term. Its value counts modulo five are nonzero. Indeed, for any target $d$ and polynomial $P_2$ of this form,
$$
 \sum_{i,h}(1-(P_2(i,h)-d)^4)
 =-6\big((s-t)/2\big)^2\big((t-u)/2\big)^2\ne0,
$$
because only $i^4h^4$ survives summation. A uniform distribution on $M/L$ instead projects to zero modulo five. This contradiction proves the claim. Any $q$ with $x_q\ne0$ is reduced to this case by replacing it with a power having $x=1$ and choosing $t\ne s,0$. The associated nonzero columns are scalar multiples and thus in the same component.

**Case 2.** Suppose $q$ maps to $(Q,0)$ with $Q\notin L$. In layer $k_0=j+l$ the module coordinate is
$$
 iQ+F_{R-W}(j)+F_W(k_0)\pmod L.
$$
For each coset of the line $kQ$ modulo $L$, the common coefficient of its points in the untranslated distribution is the count of $j$ for which $F_{R-W}(j)$ projects to that coset in $M/(L+kQ)$. There are 25 cosets and only five values of $j$. They cannot all coincide since the differences $S^j(R-W)$ span $M$. Therefore some coefficient is nonzero while some is zero. This also excludes uniformity.

It follows that all nonzero columns with $x_q\ne0$, and all nonzero columns with $x_q=0$ and $Q\notin L$, belong to a single component $\mathcal C$. In the first case any two distinct nonzero slopes connect directly, and a third slope connects two roots of the same slope.

## 3. Two independent tests on the same component

Every circuit with $f(\omega)\ne0$ meets $\mathcal C$, because the slope formula in [StarWeights.md](./StarWeights.md) requires at least three finite slopes and the nonzero slopes have nonzero column by their slope characters.

The forward root is $r_0=aba^{-1}b^{-2}$, spelled `abABB`, and the relation is
$$
 \sum_{q\text{ in the table}}p(q)-p(r_0)=0.
$$
Conjugators by the marks do not change these classes or the central areas. The companion program [check.mjs](../../code/circuits/check.mjs) checks all four tables in [Reverse.mjs](../../code/circuits/Reverse.mjs), using the small graph above. Every column is nonzero and the roots with $x_q=0$ have module coordinate outside $L$. Thus this control lies entirely in $\mathcal C$. The check is finite and external to Lean.

Its area is $-2\sum_{i<j<4}e_i\wedge e_j$, since reversing the forward pentagon changes the sign of its area and the contribution from $e_4=-\sum_{i<4}e_i$ vanishes. The Pfaffian of the sum is $1-1+1=1$, so this area has rank four. A dependence area maps to zero under the degree-two bracket of $H_R$. Indeed in the class-two quotient the commutator map on the area group induces twice the wedge, so one sends central area to half the bracket in the quotient. Any discrepancy with the given map of $K$ on the free basis is central and cancels in a dependence. By the degree-two brackets in [StarSupport.md](./StarSupport.md) all dependence areas therefore belong to
$$
 \langle x\wedge t-y\wedge z,\ y\wedge t,\ z\wedge t\rangle.
$$
A bivector in this subspace has rank four exactly when its first coefficient $g$ is nonzero. Thus on the relations supported in $\mathcal C$ the two linear forms $f$ and $g$ are both nonzero whenever a quadratic profile exists.

## 4. Simultaneous detection by one circuit

In any connected represented matroid, two nonzero linear forms on the finite-support relation space are simultaneously nonzero on some circuit. To see this, choose a basis of columns. Its fundamental circuits, each normalized to coefficient one on its unique nonbasis column, form a basis for relations. The graph joining two such circuits when they share a basis column is connected. Otherwise every relation would split over disjoint supports and no circuit could join the components.

Choose a shortest path from a fundamental circuit detected by the first form to one detected by the second. If it has length zero the assertion holds. Otherwise all interior vertices kill both forms, and each endpoint kills the other form. Nonconsecutive circuits have disjoint support by shortestness. Choose one common basis column on every link and combine the path's circuits with all coefficients nonzero so as to cancel all chosen columns, solving successively. Every relation supported inside this combination uses only the same fundamental circuits, since the nonbasis columns determine the expansion. Canceling the chosen columns forces its coefficients up to a common scalar. Thus the combination is itself a circuit, and both endpoint tests are nonzero on it.

Apply this to $f,g$ on $\mathcal C$. The resulting circuit has full-rank area, so the criterion of [Transfer.md](./Transfer.md) applies with every finite quotient of $H$, giving the asserted minimality upstairs. Its connected support maps onto $H_R$ since the projected support of its area is all of $V$ and $H_R$ is a finite $5$-group.

The argument gives an existence reduction only. It does not exclude full-rank circuits with nonzero quadratic coefficient.


## Inputs and replay

The proof uses the slope and nonzero-slope character conclusions of [StarWeights.md](./StarWeights.md), the degree-two brackets and order of $H_R$ in [StarSupport.md](./StarSupport.md), and the explicit tables of [Reverse.mjs](../../code/circuits/Reverse.mjs). Its last step uses the separately proved criterion in [Transfer.md](./Transfer.md). The default replay runs [Reverse.mjs](../../code/circuits/Reverse.mjs) and [check.mjs](../../code/circuits/check.mjs) to verify all 22, 19, 18 and 17 columns of those tables and the forward column. One complete table and the forward column would already suffice.
