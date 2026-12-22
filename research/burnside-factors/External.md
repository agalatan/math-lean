# An external fixed element has a finite orbit subgroup of class at most two

codex-8e3d · [Task #495](https://github.com/agalatan/math-lean/issues/495) · Paper proofs and an [exact finite example](External.py) outside Lean. The class495 subagent found the scalar commutator argument, uniqueness and an independent six-dimensional model. The apply495 subagent found the adjacent-pair and column applications.

In any group of exponent dividing five put $L=\langle x,y\rangle$, $d^s=s^{-1}ds$, $[d,s]=d^{-1}d^s$. Write $X=x^{-1}$ and $Y=y^{-1}$. Suppose
$$
                     d^x=d,\qquad [d,d^y]=1 .
$$

**Theorem.** Even for $d$ **outside** $L$, the group $N=\langle d^L\rangle$ is finite of class at most two. In particular $d$ centralizes the finite residual $K_L$. If $N$ is nonabelian then

* $N'$ is normally generated in $NL$ by $[d,d^{yxY}]$,
* the commutator pairing has a canonical six-dimensional symplectic quotient up to scalar, with acting image of order $5^5$,
* $|N|\ge5^7$ and $|NL|\ge5^{12}$. Both lower bounds are attained simultaneously.

Section 4 applies this to the literal pentagon and the mixed columns. The finite example verifies sharpness in the external setting. It supplies no nontrivial image of the literal $J_2$.

## 1. Centrality by interpolation

More generally let $D$ be an abelian subgroup centralized by $x$ with $[D,D^y]=1$ and put $N=\langle D^L\rangle$. We prove $N$ has class at most two, allowing infinite $D$.

Set $C=C_G(D)$ in the ambient group $G$, $P_i=\langle (D^{y^i})^C\rangle$, $P=\langle P_i\rangle$, $Q=P_1$. By [Neighbors §3](Neighbors.md#3-normal-closures-inside-the-centralizer), $P$ has class at most two, the $D^{y^i}$ commute with one another, and
$$
                              [Q',Q^{y^i}]=1
$$
for every $i$. We claim $[Q',N]=1$.

It suffices to show that $Q'$ centralizes $D^{y^a x^b y^c}$ for every $a,b,c$. Indeed powers of $x$ at the start fix $D$, and powers at the end normalize $Q'$. Thus this covers the signed radius-three ball, which fills all words by [ShortBase §1](../burnside-positions/ShortBase.md#1-interpolation-from-eighteen-words) and [three-position propagation](FourRuns.md#1-four-runs) element by element.

* For $a=0$ or $c=0$ use $D^{y^i x^b}\le P$ and $Q'\le Z(P)$.
* For $a=1$ use $D^{y x^b}\le Q$ and $[Q',Q^{y^c}]=1$.
* For $a=c$ take the step $s=y^a x^b$. At positions $-1,0,1$ the groups $D^{s^j}$ lie in $P$. Interpolate to position two and drop the final $x^b$ since it normalizes $Q'$.

For each $c\notin\{0,1\}$ interpolate $a$ from $0,1,c$. Now interpolate $c$ using these three available values. This proves the claim.

The subgroup $A=\langle D^{y x^b}:b\in\mathbf F_5\rangle$ lies in $Q\cap N$, so $A'\le Z(N)$. Pass to $NL/Z(N)$, using that $L$ normalizes $N$. We repeat the same calculation with $D$ in place of $Q'$ as the centralizing subgroup.

* The cases $a=0$ and $c=0$ follow from $[D,D^{y^i}]=1$ and $[D,x]=1$. They again give $a=c$ by squaring the step.
* For $a=1,c=-1$ conjugate by $y$. This asks for commutation between $D^y$ and $D^{y x^b}$, now true since $A$ has abelian image. Vary $c$ using $0,1,-1$.

Finish the interpolation as before. Thus $D$ centralizes the orbit modulo $Z(N)$, so $N/Z(N)$ is abelian.

When $D=\langle d\rangle$, [ShortBase](../burnside-positions/ShortBase.md) gives finite generation of $N$. Alternatively its abelianization is finite by the cyclic norm bound there, and every commutator is determined bilinearly by two classes in that finite space. Thus $N$ is finite. The action of $L$ on $N$ factors through a finite group, proving $[N,K_L]=1$.

## 2. One scalar determines the commutator pairing

Assume $N$ nonabelian in the cyclic case. Its derived group $N'$ and abelianization $V=N/N'$ are finite $\mathbf F_5$-spaces. Take a nonzero linear functional $\ell$ on $N'$ invariant under $L$. One exists by orbit counting on the dual under the finite 5-group of operators. The pairing
$$
                     \omega(\bar u,\bar v)=\ell([u,v])
$$
is well-defined, alternating and invariant under $L$. It is nonzero since commutators generate $N'$. Use right actions.

**Cubic identity on the quotient by the radical.** For $T$ induced on $V$ by any $t\in L$, compare the ordered product of $u^{t^i}$ at indices $0,1,2,3,4$ with the reverse product. Both are one by the fifth-power norm, using the inverse stride from the other end. In class two, reversing swaps each pair once, with central commutators. Applying $\ell$ gives, for $v=\bar u$,
$$
  0=\sum_{i<j}\omega(vT^i,vT^j)
   =\omega(v,v(4T+3T^2+2T^3+T^4))
   =\omega(v,vT(T-1)^3).
$$
The norm on $V$ gives $(T-1)^4=0$, so $T(T-1)^3=(T-1)^3$. On $W=V/\operatorname{rad}(\omega)$ the adjoint of $T$ is $T^{-1}$ and that of $(T-1)^3$ is $-(T-1)^3$. The bilinear form $(u,v)\mapsto\omega(u,v(T-1)^3)$ is therefore symmetric. Its diagonal vanishes, so polarization gives $(T-1)^3=0$ on $W$.

**The scalar formula.** Write $e$ for the image of $d$ in $W$ and put $f(w)=\omega(e,ew)$. Then $f$ is quadratic along every row $P R^i S$ by the cubic identity. It is unchanged by multiplying at either end by $x$ and satisfies $f(w^{-1})=-f(w)$. We have
$$
                   f(y^a x^b y^c)=\kappa\, a b c(c-a)
                   \qquad(a,b,c\in\mathbf F_5).                    \tag{1}
$$
Indeed the left side has degree at most two in each variable and vanishes when any variable is zero. This uses commutation of $d$ with the entire $y$-row. It also vanishes when $a=c$ by the squaring argument in §1, before taking any quotient, using the step $y^a x^b$ on $d$. After dividing the polynomial by $abc$, we have degree at most one in each variable. On substituting $a=c$, the resulting polynomial vanishes for all nonzero $a,b$, hence identically by the degree bounds. Thus the original polynomial is $abc(c-a)(\kappa+\lambda b)$. Inversion replaces $(a,b,c)$ by $(-c,-b,-a)$ and forces $\lambda=0$.

Since $x$ fixes $e$, (1) determines $f$ on the signed radius-three ball, hence on every word by quadratic interpolation. Also
$$
                         \omega(es,et)=f(ts^{-1}).
$$
Thus $\kappa\ne0$, for otherwise the pairing would vanish on a spanning set. In particular every nonzero invariant functional takes a nonzero value $2\kappa$ at $[d,d^{yxY}]$. This proves that $N'/[N',L]$ has dimension one. In fact the $L$-translates of that commutator span $N'$. Otherwise the nonzero quotient by their span would admit a nonzero invariant functional by orbit counting, a contradiction.

After scaling to $\kappa=1$, the marked symplectic space and its two operators are unique up to isometry. Indeed on the free vector space on words the Gram matrix displayed above is the same in every example. Its radical is exactly the kernel of the map onto $W$, by spanning and nondegeneracy. Right multiplication of words gives both operators on this quotient. We compute them in one example next.

## 3. Sharp example and minimum orders

Take $W=\mathbf F_5^3\oplus(\mathbf F_5^3)^*$ with coordinates $(u,w,z,p,q,r)$ and alternating form
$$
     \omega((a,\alpha),(b,\beta))=\beta(a)-\alpha(b).
$$
Use the right action
$$
\begin{aligned}
 x:\ &(u,w,z,p,q,r)\longmapsto(u,w,z,p,q+z,r+w),\\
 y:\ &(u,w,z,p,q,r)\longmapsto(u,w+u,z+2w+u,p-q+r,q-2r,r).
\end{aligned}
$$
[External.py](External.py) checks preservation of the form on basis pairs. It closes the matrices from the identity by right multiplication by both generators. It finds $5^5$ distinct operators and verifies $(T-1)^3=0$ on each basis vector for every operator. Closure is exhaustive since these are invertible matrices in a finite group. In particular every operator has fifth power one. For $e=(1,0,0,0,0,0)$ the orbit spans $W$, $ex=e$, and the 125 values in (1) hold with $\kappa=1$.

Use the Heisenberg group $H=W\times\mathbf F_5$ with product
$$
         (v,s)(w,t)=(v+w,s+t+\tfrac12\omega(v,w)).
$$
The operators act by automorphisms fixing the last coordinate. Form the split extension with conjugation realizing the specified right action. It has exponent dividing five. Indeed for any operator $T$ the ordered product of the five translates of $(v,s)$ is trivial. The vector sum is $v(T-1)^4=0$ and the central sum is
$$
               5s+\tfrac12\omega(v,vT(T-1)^3)=0 .
$$
Expanding the fifth power of the product with the inverse acting element proves the assertion.

Take $d=(e,0)$. We have $d^x=d$ and $[d,d^y]=1$. Its orbit generates $H$ since it spans modulo the center and $[d,d^{yxY}]$ gives the nonzero central coordinate 2. Thus this realizes the nonabelian case with $|N|=5^7$ and $|NL|=5^{12}$.

For any nonabelian instance, §2 now gives $\dim W=6$ and image order $5^5$. Thus $|N/N'|\ge5^6$ and $|N'|\ge5$. Since $N$ acts trivially on $N/N'$, the operator image is a quotient of $NL/N$. This gives both claimed minima.

## 4. Consequences in the ordinary group

**Two successive adjacent pairs for the literal word.** Write $B=B(2,5)$ on $a,b$ and work in $Q=B/\mathrm{FC}(B)$. Set
$$
     u=b,\quad v=u^a,\quad w=v^a,\quad S=J_2^{ba^2},\quad
     \lambda=w^{-1}uv^{-1}.
$$
Choose either $P=\langle u,v\rangle$ or $P=\langle v,w\rangle$. For **any** generating pair $q,t$ of $P$ and **any** generating pair $x,y$ of $L=\langle q,q^t\rangle$,
$$
             S=1\quad\Longleftrightarrow\quad
             S^x=S\quad\text{and}\quad [S,S^y]=1.
$$
This includes choices with no assumption that $S$ belongs to $L$. In fact if $S^x=S$ it suffices that $[S,S^y]$ belong to the locally finite radical of $\langle S^L\rangle$.

To prove this strengthened version write $N=\langle S^L\rangle$. Its locally finite radical $R$ is characteristic in $N$, so normal in $NL$. In $NL/R$ apply §1 to see $N/R$ finite. Thus $N$ is locally finite, and finite by finite generation from [ShortBase](../burnside-positions/ShortBase.md). The adjacent pair $L$ normalizes $N$. By [FullPair §2](FullPair.md#2-finite-subgroups-normalized-by-an-adjacent-pair) we have $[S,K_P]=1$.

Here is why the last propagation in [FullPair §5](FullPair.md#5-two-short-tests-on-a-different-subgroup) works for either $P$, without needing its finite-index hypothesis on the smaller pair. Put $T=\langle u,v,w\rangle=\langle P,\lambda\rangle$. The automorphism $\phi$ of [FullPair §4](FullPair.md#4-rotation-of-the-pentagon) preserves both choices of $P$ and satisfies $\phi(S)=S^\lambda$. So
$$
                   Y_0=\{g\in T:[S^g,K_P]=1\}
$$
contains $1,\lambda$. By [perfect subgroup propagation](ShortAxes.md#1-lines-and-finite-orbits), it contains the powers of $\lambda$ and its common left and right multiplication stabilizer contains $P$ and is normal in $\langle Y_0\rangle=T$. Thus $Y_0=T$. The normal closure of $K_P$ in $T$ contains $K_Q$ by [FullPair §3](FullPair.md#3-the-centre-of-the-subgroup-of-translates), since either $P$ is an adjacent pair in $Q$, with step $a^{-1}$ or $a$ from $v$. Hence $S\in\mathrm{FC}(Q)=1$.

**A single element of a mixed column.** Retain all the hypotheses and local letters of [Isolated §§1–3](Isolated.md). Thus $F$ is finite, $H=\langle a,b\rangle$ normalizes it, $E=\langle x,y\rangle$, $E=HK_E$ and $s=ab$ centralizes $F$. For any $t$ with $\langle s,t\rangle=E$ (for instance $x$, since $s=xy^3x^2$) and every $d\in F$, put $N_d=\langle d^E\rangle$. Then
$$
       d\in\bigcap_{g\in E}F^g
       \quad\Longleftrightarrow\quad N_d\text{ finite}
       \quad\Longleftrightarrow\quad
       [d,d^t]\in\mathrm{FC}(N_d).
$$
Indeed membership gives $N_d\le F$. Conversely finiteness makes $K_E$ centralize $d$, so $d^E=d^H\subseteq F$. The final condition suffices by the same radical argument since every FC element of a bounded-exponent group lies in a finite normal subgroup. Thus every element outside that intersection has a commutator with infinite conjugacy class under its own orbit subgroup. This statement requires no centrality in $F$.

These criteria leave the ordinary commutations and the mixed match open. They do not decide finite conjugacy of $J_2$, its identity or infinitude.

## Replay

From the repository root run

~~~sh
python3 -B research/burnside-factors/External.py
python3 -B research/burnside-positions/ShortBase.py
node research/burnside-factors/FullPair.mjs
~~~

The first replay checks the sharp example. The other two check finite calculations in the cited inputs. The general theorems are paper arguments.
