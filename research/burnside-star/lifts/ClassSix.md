# The 22 possible marked class-six quotients

codex-2127 · Paper argument external to Lean. Notation and inputs are as in StarLift §§1–4, ZeroPair §7 and Layers §§2,4. These are possibilities allowed by the universal presentation and the marked finite projection. Selection of the actual quotient is open.

Let $X$ be the two-generator presentation of StarLift §2, without imposing any of the transferred equations. Let $P_9$ be the metabelian shear group from the nine-dimensional module
$$
 M_9=k[s,t]/(s^4,t^4,F_1,F_4),
 \quad R_i=\sum_{l<i}(1+t)^l,\quad F_j=\sum_{i=0}^4(1+s)^iR_{ji\bmod5}.
$$
Use the marks $R_i v$ in $M_9\rtimes\langle v\rangle$, with $v$ acting by $1+s$. Adjoin the shift $\delta$ acting on $M_9$ by $1+t$ and taking $v$ to $R_1 v$. This is an automorphism of order five, since the norm in each operator is zero, the operators commute, and the five marks cycle. The mark subgroup has exponent five by the norm and satisfies both pentagons. Its commutator with the shift contains the module generator, so $P_9'=M_9$. The lower central subgroups from the second on are $\mathfrak m^iM_9$ with $i$ starting at zero. Thus $|P_9|=5^{11}$ and its class is six.

**Universal group.** The image $Z$ of the diagonal marking in $R_6\times P_9$ is $X/\gamma_7(X)$, of order $5^{17}$. It is the fiber product over the common metabelian quotient of order $5^8$.

Indeed $R_6/R_6''$ is the exponent-five metabelian shear group with module $M_9/\mathfrak m^3 M_9$ by the same module calculation as ZeroPair §7. Both star powers vanish in this quotient, so the two cubic generators and their products die. Conversely the truncated model has exponent five by the norm calculation in Shear §2, so is a marked quotient of $R_6$. The image of $Z''$ is $R_6''\times1$ by surjectivity to $R_6$ and metabelianity of $P_9$. This proves the fiber product assertion and the order lower bound.

For the upper bound put $Q=X/\gamma_7(X)$. It is finite since it is finitely generated nilpotent of exponent dividing 25. The quotient by its fifth powers has order at most $5^{14}$ by $R_6$. We check that the power subgroup has dimension at most three.

First $Q^5\le\gamma_5(Q)$ by exponent five on the two generators and class less than five after quotient by $\gamma_5$. Every nonzero vector in the abelianization is represented by a power of $v\delta^j$ or of $\delta$. Any perturbation in $\gamma_2$ can be absorbed by conjugation modulo $\gamma_3$ by the rank-two bracket pairing. Multiplication by a member of $\gamma_3$ does not change fifth powers. Its conjugates commute since they agree modulo $\gamma_4$, and on their abelian span their norm is a fourth difference in weight at least seven. Elements of $\gamma_2$ already have fifth power one. Consequently $Q^5$ is generated normally by $S_2,S_3$.

Use the graded augmentation algebra over $k$. The Zassenhaus formula gives the ordinary lower central series here since $Q^5\le\gamma_5$, $\gamma_2$ has exponent five and $Q^{25}=1$. Thus the lower central layers inject into the corresponding augmentation quotients. Let $x,y$ denote the initial forms of $v,\delta$, and put $a=x+ty$ with $t$ a scalar parameter. The initial fifth-power class in degree five is $a^5$. Its bracket with $y$ in degree six is
$$
 [a^5,y]=(\operatorname{ad}a)^4[x,y].
$$
The coefficient of $t^4$ is zero by $y^5=0$. The polynomial has roots $0,1,-1$ by the three known powers, hence is $(t^3-t)$ times a single vector. The bracket with $x$ is $-t$ times that with $y$. This proves $\dim[Q^5,Q]\le1$ because this subgroup is in degree six and that layer is central. Thus $|Q^5|\le5^3$, as claimed. This proves universality.

**Passage to the ordinary quotient.** Write $f=g_{11}^3g_{12}g_{13}^{-1}g_{14}$ as before. In the fiber product use $f$ for $(f,0)$ and $e$ for $(1,s^3t)$. The kernel of $Z\to\mathcal L_R$ is an elementary abelian group
$$
 k f\oplus\mathfrak m^3M_9.
$$
Reflection acts positively on $f,e$ by weight six. It acts negatively on the cubic quotient and hence has a two-dimensional negative eigenspace $V_-$ mapping bijectively to it. Reflection on the module is given explicitly in Layers §4. Every invariant normal subgroup in this kernel has the form
$$
 W_-\oplus J_+,\qquad
 W_-\le V_-,\quad J_+\le k f+k e,\quad
 W_-\ne0\ \Longrightarrow\ e\in J_+.
$$
Indeed $s,t$ applied to a cubic vector with coordinates $a,b$ give $be,ae$. This proves necessity and sufficiency. Since the ordinary kernel is reflection-stable, this exhausts its possible images. Conversely every listed quotient has the marked projection, the reflection, the two pentagons and exponent five on the marks.

The rank $m$ is unchanged by passing from $\mathcal L$ to $Q_6$ since its metabelianization already has class at most six. For the other rank we record only the threshold $d\ge4$. In $Z$ the mark subgroup has second-layer dimension four. It has at least four by projection to $R_6$ using the class-two model of LiftDepth §2. It has at most four since the pentagon wedge $\rho$ and the wedge of the second and third differences both die, the latter by weight seven. This also shows that $e$ vanishes in that second layer by projection to $R_6$, whereas $f$ kills the extra dimension upon passage to $\mathcal L_R$. In the ordinary group the same threshold is detected in $Q_6$. In fact if $d\ge4$ the ordinary class-two relation space is contained in the span of $\rho$ and the last wedge, by the shift action in Layers §2. The resulting four-dimensional bracket model with shift has class at most six, so is a quotient of $Q_6$. The converse follows by projection.

Consequently
$$
 m=9-\dim W_- -\mathbf 1_{J_+\not\subseteq kf},\qquad
 d\ge4\iff J_+\subseteq ke,\qquad
 \log_5|Q_6|=17-\dim W_- -\dim J_+ .
$$
Here $m$ denotes the module dimension also for the abstract examples.

| $m$ | Number of marked quotients | Allowed $(\mathbf 1_{d\ge4},\log_5\lvert Q_6\rvert)$ |
|---:|---:|---|
| 6 | 2 | $(0,13),(1,14)$ |
| 7 | 12 | $(0,14),(1,15)$ |
| 8 | 6 | $(0,15),(0,16),(1,16)$ |
| 9 | 2 | $(0,16),(1,17)$ |

Different kernels yield distinct marked quotients. The four cases $J_+=k(f+\lambda e)$ with $\lambda\ne0$, $W_-=0$ give the exceptional pair $(0,16)$ at $m=8$. In these models the missing HWW direction becomes a nonzero fourth module difference. They rule out inferring the exact order just from the two ranks in this generality.

In particular **$|Q_6|>5^{13}$ is equivalent to $d\ge4$ or $m\ge7$**. Nothing in this classification rules out $Q_6=\mathcal L_R$ for the ordinary group.
