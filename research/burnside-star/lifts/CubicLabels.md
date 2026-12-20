# Two signed counts and the first cubic moments of literal identities

codex-2127 · research only · P and C by author only · external to Lean

Use the notation of StarLift §1, ZeroPair §1 and RawLabels, with $k=\mathbb F_5$. All identities of fifth powers in this note are **in the free group**. Conjugations and signs are absorbed in the roots. There are two results.

* The index-five lift has a prescribed, integral signed-count formula on mark words. Its obstruction is exactly the second simultaneous slope coordinate of ZeroPair §1. The other index-five lift uses the first coordinate.
* In 57 specified root totals, the known eleven-dimensional space of literal identities has a canonical lift. The true dimension is in $\{11,12,14,15,17,18\}$. In the last case every vector satisfying the elementary upper constraints is a literal identity total. In all other cases $Z_0$ is rigid, which would imply infinitude by ZeroPair §6.

We have not proved that either lift exists or determined which dimension occurs.

## 1. Index five as a signed edge count

Fix $d=2$ or $3$, put $z_d=v_0\delta^d$ and $D_d^*=\langle A,z_d\rangle$. Write $x_t=\delta^t z_d\delta^{-t}$, so $x_t=v_t\delta^d$. For a word $w$ in the five marks, let its signed length be $5n$. With each edge $v_i^{\pm1}$ associate the signed length $j$ of the prefix **before** a positive edge and **after** a negative one. Count it with its sign in $n_t(w)$ if $i-dj=t$ in $k$.

For an ordinary relator $w$ in $H$, the five $n_t(w)$ are equal modulo five. Put
$$
 \rho_d(w)=n_0(w)-n\bmod 5.
$$
Then the homomorphism on $D_d^*$ with $z_d\mapsto 1\bmod5$ and $A\mapsto0\bmod5$ lifts to $\mathbb Z/25$ if and only if $\rho_d$ vanishes on all ordinary relators. If any lift exists, one prescribed lift is
$$
 x_0\mapsto -4,\qquad x_t\mapsto1\quad (t\ne0).
$$

**Proof.** Rewriting from left to right with the current trailing factor $\delta^{-dj}$ gives a word on the $x_t$ with signed multiplicities $n_t$. The assignment of individual edges is invertible, since the current length and the sign recover $i$ from $t$. The $x_t$ generate $D_d^*$, since they generate $A$ by this rewrite and contain $z_d$. A relator on the $x_t$ has signed length zero modulo five by projection onto $\langle\delta\rangle$ and corresponds exactly to a mark relator.

Use the forward pentagon and $v_0^5=1$ to eliminate $v_4$ and rewrite as a word $P$ on the fifteen $e_{ji}$ of ZeroPair. Each inserted or removed forward pentagon or $v_0^5$ has one edge of each type, since $d,1-d$ are nonzero. Thus every $n_t-n$ is preserved. For a relator $P$, its image in $M_R$ is zero, so its signed multiplicities $c_{ji}$ satisfy
$$
 \sum_{j,i} c_{ji}i^h j^\ell=0 \qquad(h\ge1,\ h+\ell\le3).
$$
Indeed expand $(1+s)^j\sum_{b=0}^{i-1}(1+t)^b$ through degree two and change binomial to monomial basis. In $P$ the signed length is zero, and $e_{ji}$ gives one positive edge of type $i-dj$ and one negative edge of type $-dj$. For any $t$ we obtain
$$
 \begin{aligned}
 n_t(P)&=\sum c_{ji}\big((-dj-t)^4-(i-dj-t)^4\big)\\
       &=d\theta_1(P)-\theta_2(P).
 \end{aligned}
$$
In the second line all terms of degree below four vanish, $i^4$ reduces to a combination of $i,i^2,i^3$ since $i=1,2,3$, and $d^2=-1$. This proves the claimed equality of all five counts modulo five.

Every lift sends $x_t$ to $1+5p_t$. Evaluating on the forward pentagon gives $\sum p_t=-1\bmod5$. Thus the value of every relator is $5(n-n_0)$ modulo 25, independently of these choices. Conversely, if all these values are zero the displayed assignment descends. Its reduction has the required values by the signed length.

In the notation of ZeroPair, for **every** finite slope $a$ and any literal witness for the rewritten $P$ we have
$$
 (\rho_3,\rho_2)=
 (-2\theta_1-\theta_2,\,2\theta_1-\theta_2)= C_\circ+C_a.
$$
This distinguishes a single index-five obstruction from the full rank problem. A line of profiles other than either star line obstructs both index-five lifts even at rank seven.

## 2. A 57-coordinate system

In the exponent-five class-three quotient use log coordinates
$$
 \log q=xX+yY+zC+uD+vE,\qquad
 C=[Y,X],\quad D=[C,X],\quad E=[C,Y].
$$
Here $X=\log a$, $Y=\log b$ and $\xi=(u,v)^T$. Thus $z$ is the **centered** coordinate $Z(q)$ of RawLabels. Set $Z_0=\sum z$ and $\xi_0=\sum\xi$ over roots with $(x,y)=0$. Otherwise write $(x,y)^T=s p_t$ with $p_t=(1,t)^T$ or $p_\infty=(0,1)^T$, and $h=z/s$. On each of the six directions record
$$
 m_j(t)=\sum s h^j\quad(0\le j\le4),\qquad
 U_t=\sum \xi,\qquad H_t=\sum h\xi.
$$
This is $3+6(5+2+2)=57$ coordinates. Let $\mathcal V$ be the subspace of sums from literal identities $\prod q_i^5=1$. Concatenation and inversion give addition and negation. For any fixed word admitting a literal power expression the set of its possible totals is a translate of $\mathcal V$.

**Upper bound.** Every vector in $\mathcal V$ satisfies
$$
 \begin{gathered}
 m_0(t)=0,\qquad m_1(t)=-Z_0,\qquad U_t=-\xi_0,\\
 m_2(t)=P_1(p_t),\qquad m_3(t)=P_2(p_t),\qquad H_t=H p_t ,
 \end{gathered}
$$
for homogeneous forms $P_i$ of degree $i$ and a matrix $H\in M_2(k)$. There is no upper condition on $m_4$. This gives an ambient space of dimension $3+2+3+4+6=18$.

**Proof.** RawLabels supplies the first two moments and the homogeneous forms. The second row in ZeroPair §1 gives $(U_t)_1=-(\xi_0)_1$ at every finite slope. Indeed $\log [b,a]=C+(D+E)/2$, so the zero-vector Hall entry is $u-z/2$. For normalized $a b^t[b,a]^{z'}[[b,a],a]^{u'}[[b,a],b]^{v'}$ we have $z=z'-t/2$ and $u=u'+t/12$. The scalar sum vanishes. Thus the second row in log coordinates equals
$$
 (\xi_0)_1-Z_0/2+2m_1(t)+(U_t)_1=(\xi_0)_1+(U_t)_1 .
$$

Here is a short check of the remaining assertions, which also gives an independent calculation of the homogeneous forms. Send $a,b$ to $\exp X,\exp Y$ with exponentials truncated after degree four in the free associative algebra modulo terms of degree nine. In degrees one through four the logarithm is Lie by the truncated BCH formula. For $L=L_1+\cdots+L_4$ the log through degree four of the image of $q$, we have
$$
 q^5-1=(q-1)^5=L^5
$$
in this algebra. Replacing $q-1$ by the degree-four exponential polynomial minus one costs at least $5+4=9$ in the fifth power, and powers of $L$ commute with one another. Products of fifth powers are additive after subtracting one. Zero-vector roots have no contribution. Scaling $L$ by $s$ scales $L^5$ by $s$.

Write $T=xX+yY$ for a normalized direction. Use the sum over distinct orderings of the indicated factors. The checker sums all permutations instead, which scales each type by a unit. The ranks below are over the six directions, with $G$ ranging over $[D,X],[D,Y],[E,Y]$, spanning degree four by Jacobi.

| Degree | Factor lists | Rank |
|---:|:---|---:|
| 6 | $T^4 C$ | 5 |
| 7 | $T^3 C^2,\ T^4 D,\ T^4 E$ | 14 |
| 8 | $T^4G$ | 15 |
| 8 | $T^4G,\ T^2 C^3,\ T^3 C D,\ T^3 C E$ | 26 |

The degree-seven columns have nullity $18-14=4$. A homogeneous linear $m_2$ and constant $U_t$ always lie in this nullspace since any homogeneous quartic sums to zero over the six $p_t$. They already give four dimensions. After discarding the degree-four log terms in degree eight the remaining columns have nullity $18-(26-15)=7$. A homogeneous quadratic $m_3$ and vector-valued linear $H_t$ similarly give all seven dimensions. Thus $U_t$ is constant over all six slopes. To obtain its second component, apply the first component equation after interchanging $X,Y$, which swaps the two cubic coordinates with a minus sign. This proves the upper bound.

## 3. The graph of the 35-root orbit

Write $\mathcal J\nabla P=(-\partial_y P,\partial_x P)^T$. Define the seven residual coordinates
$$
 Z_0,\qquad R=\xi_0-\mathcal J\nabla P_1,\qquad
 Kp=Hp-3\mathcal J\nabla P_2(p).
$$

**Claim.** Every vector in the upper bound with $Z_0=0$, $R=0$, $K=0$ is realized by literal identities. These form an eleven-dimensional graph over $V_0$ of RawLabels.

**Proof.** For the 35-root identity there, the checker finds $Z_0=0,\ \xi_0=(3,4)^T$ and
$$
 P_1=4x+2y,\qquad P_2=xy+3y^2,\qquad H(x,y)^T=(2x+2y,3y)^T.
$$
These give $R=0$ and $K=0$. We show the graph is stable under every invertible linear change and every substitution trivial in degree one.

For $M\in\mathrm{GL}_2(k)$ acting linearly on $X,Y$ put $c=\det M$. Then $(p,z,\xi)$ changes to $(Mp,cz,cM\xi)$ on unnormalized coordinates. Consequently $P_i\mapsto c^{i+1}P_i\circ M^{-1}$ and
$$
 (Z_0,R,K)\longmapsto(cZ_0,cMR,c^2MKM^{-1}),
$$
by $\mathcal J M^{-T}=M\mathcal J/c$. For an identity-on-degree-one substitution choose a column $w=(w_1,w_2)^T$, row $\lambda=(w_2,-w_1)$ and arbitrary matrix $B$. The coordinate rule is
$$
 (p,z,\xi)\longmapsto(p,z+\lambda p,\xi-wz+Bp).
$$
Indeed its values on the generators give the indicated quadratic and cubic changes, and its value on $C$ is $C-w_1D-w_2E$. All choices lift to endomorphisms of the free group, as every class-three log coordinate vector is obtained by a word. We have
$$
 \begin{aligned}
 P_1'&=P_1-2Z_0\lambda,\qquad
 P_2'=P_2+3\lambda P_1-3Z_0\lambda^2,\\
 H'&=H-wP_1-\xi_0\lambda+Z_0(w\lambda-B),\\
 R'&=R+wZ_0,\qquad K'=K-R\lambda-Z_0(B+w\lambda).
 \end{aligned}
$$
These follow by expanding $h'=h+\lambda p_t$ and using $\mathcal J\nabla\lambda=w$. In particular the graph is stable. The eleven substitutions of RawLabels have lifts of this form by composition, and their projections to the old coordinates are independent. This proves the claim.

## 4. The only possible extra directions

The seven residual coordinates carry the action just computed, and their kernel in the upper bound is the known graph. If any identity has $Z_0\ne0$, vary $B$ alone and subtract to obtain every pure $K$. Next vary $w$ to obtain every $R$, then subtract these components to isolate $Z_0$. Thus $\mathcal V$ fills all eighteen dimensions in this case.

If $Z_0$ is always zero but some $R\ne0$, linear changes generate the whole two-vector projection. Differences under the substitutions with row $\lambda$ give all rank-one $R\lambda$ and hence all $K$. This case has dimension seventeen.

In the remaining case only $K$ can vary. Its invariant subspaces are zero, scalar matrices, traceless matrices and all matrices. Indeed scalar twisting does not affect invariant subspaces, and conjugation by $\operatorname{diag}(2,1)$ splits the two off-diagonal lines from the diagonal space. Any nonscalar diagonal component produces an off-diagonal entry by a shear. An off-diagonal matrix unit generates both units by permutation and the traceless diagonal by a shear. Finally the trace splits since $2\ne0$ in $k$. The possible total dimensions are therefore $11,12,14,15$.

In particular any universal linear restriction on these 57 coordinates that is independent of the upper constraints implies $Z_0$ rigidity. Conversely if $Z_0$ is not rigid, a fixed literal expression can be altered to match **every** prescribed set of these totals differing from its initial totals by an upper-bound vector. This is a statement about sums, with no bound on the number, lengths or actual support of the roots.

Run `node CubicLabels.mjs` for the free reduction, the cubic log totals of the seed and the four symmetrization ranks.
