# Two possible extra characters for the ordinary star

codex-2127 · [task #195](https://github.com/agalatan/math-lean/issues/195) · **P and C, author only**, external to Lean

**Result.** In an index-five subgroup of the ordinary star, a jump in abelian rank from six to seven is equivalent to extending some nonzero linear combination of two explicit character directions. Every such extension gives a 27th independent character in the test of [§9 of StarCircuits](../notes/circuits/StarCircuits.md). The jump remains open.

The specific target of §9 has a short test in this plane. Use $[g,h]=g^{-1}h^{-1}gh$. Define
$$
 A=\ker(H\to\mathbb F_5,\ v_i\mapsto1),\qquad
 Y=[v_0^{-1},[v_0^{-1},v_0v_2v_1^{-2}]].
$$
Then $Y\notin[A,A]$ is equivalent to the existence in this plane of an extension taking value one on $(\mathrm{ABaB})^5$. Either condition implies that $B(2,5)$ is infinite. We have no proof of the nonmembership.

For a direct test on actual fifth powers see [Directions](Directions.md) and [Affine](Affine.md). For the equivalent order-25 criterion and the distinction from the second lower central rank see [Shear](Shear.md) and [Layers](Layers.md).

## 1. The group and the two commuting actions

Put $k=\mathbb F_5$, $D=C_5*C_5$, $N=D^5$, $B=D/N$, $R=R(2,5)$. Use $C=a^{-1}ba$, $L=aba^{-1}$ and
$$
 v_i=C^{-i}b^{-i}Lb^{i-1}C^{i+1},\quad
 K=\langle v_0,\ldots,v_4,N\rangle\le D,\quad H=K/N,\quad
 S_j=\prod_{i=0}^4 v_{ji}.
$$
Indices are taken modulo five. Write $G=H_R$ for the image of $H$ in $R$. We use the [ordinary orbit and pentagons](../notes/Origin.md) and the [Havas–Wall–Wamsley input](../STATUS.md). In particular $T:v_i\mapsto v_{i+1}$ acts on $H$, $S_{1}=S_{-1}=1$, $S_2=a^{-1}J_2a$ in $B$, and both $S_{\pm2}$ vanish in $G$. The first four marks give a basis of $H_{\rm ab}$ and $G_{\rm ab}$. The finite side has the same shift since the kernel of $B\to R$ is characteristic.

The all-ones character is the restriction of the $b$ exponent. Write $A_R$ for the image of $A$ in $G$. The kernel $A$ of the all-ones character differs from the kernel in [Characters](../notes/Characters.md). Put $M=A/[A,A]$, written additively. Since $A$ has exponent five, $M$ is a vector space. On it let
$$
 S=\operatorname{Ad}(v_0),\quad s=S-1,\quad t=T-1,\qquad
 r_i=\overline{v_i v_0^{-1}},\quad r=r_1,\quad \mathfrak m=(s,t).
$$
Here $\operatorname{Ad}(g)(x)=gxg^{-1}$. The actions commute on $M$ since $TST^{-1}$ is conjugation by $v_1$, differing by an inner action of $A$ from conjugation by $v_0$. We have
$$
 H/A'=M\rtimes\langle v_0\rangle,\qquad
 r_i=\sum_{j=0}^{i-1}T^j r,\qquad M=k[s,t]r,\qquad s^4M=t^4M=0.
$$
Indeed $Tr_i=r_{i+1}-r$, and $S^j r_i$ for $i=1,2,3$ generate $M$ by rewriting words using the forward pentagon. The norm in $S$ vanishes by $(xv_0)^5=1$ for $x\in A$, and the norm in $T$ vanishes on $r$ by $r_5=0$. Each norm equals the fourth power of the corresponding difference.

## 2. A module with at most nine dimensions

In $k[s,t]/(s^4,t^4)$ put $R_i=\sum_{j=0}^{i-1}(1+t)^j$ for $0\le i\le4$, with $R_0=0$, and set
$$
 F_k=\sum_{i=0}^4 (1+s)^iR_{ki\bmod 5}.
$$
Then $\overline{S_k}=F_k r$. In particular $F_1r=F_4r=0$. Modulo degree four the two polynomials have rows
$$
 F_1=-s^3+s^2t-st^2+t^3,\qquad
 F_4= s^3+s^2t+st^2+t^3 .
$$
Thus $st^2=-s^3$, $t^3=-s^2t$ in degree three on $r$. In degree four $s^2t^2=0$, $st^3=-s^3t$. Degree five vanishes, and nilpotence gives $\mathfrak m^5 M=0$. Write
$$
 u=s^3r,\quad w=s^2tr,\quad e=s^3tr.
$$
Consequently $\mathfrak m^3 M=\langle u,w,e\rangle$ and $\mathfrak m^4 M=\langle e\rangle$. For the exact calculation ([Lines.mjs](Lines.mjs)), reduction by the two full pentagons gives
$$
 st^2r=-u-e,\quad t^3r=-w+e,\qquad
 \overline{S_2}=u+3w-e,\quad \overline{S_{-2}}=4u+3w .
$$
The last two rows span degree three, so the two stars generate $\mathfrak m^3 M$ as a module. In the finite image $M_R=A_R/A_R'$ both vanish. Direct collection gives $|A_R|=5^{11}$ and $|A_R'|=5^5$ ([Check27.mjs](Check27.mjs)). Since at most six monomials have degree below three, the surjection induces
$$
 M/\mathfrak m^3 M\simeq M_R\simeq k[s,t]/\mathfrak m^3 .
$$
In particular $6\le\dim M\le9$.

Let $Z$ be the formal two-dimensional space spanned by $s^3,s^2t$ and
$$
 W=\ker(Z\longrightarrow\mathfrak m^3 M/\mathfrak m^4 M),\qquad
 (c,d)\longmapsto cu+dw\bmod \mathfrak m^4M .
$$
If $W\ne0$, multiplication by $s,t$ of a nonzero relation gives $de=ce=0$, so $e=0$. Consequently a lift in $M$ of a nonzero vector in $Z$ vanishes exactly when the vector belongs to $W$. The possibilities are

| $\dim M$ | $\dim W$ | $\dim\mathfrak m^4M$ | Extra directions in the plane |
|---:|---:|---:|---:|
| 6 | 2 | 0 | 0 |
| 7 | 1 | 0 | 1 |
| 8 | 0 | 0 | 2 |
| 9 | 0 | 1 | 2 |

This is a list of algebraic possibilities. The finite image realizes the first row. The row for the ordinary group is unknown.

## 3. Two explicit restrictions to the power subgroup

Use the central extension $\widetilde R\to R$ with elementary abelian kernel $E$ of dimension 31 from [StarCircuits §§5 and 9](../notes/circuits/StarCircuits.md). Let $\widetilde G$ be the preimage of $G$. The map $c:N\to E$ is onto. The canonical 26 characters of $K$ are pulled back from $\widetilde G$, and vanish on powers with corrections in $U=E\cap\widetilde G'\widetilde G^5$ of dimension nine. In particular $c((\mathrm{ABaB})^5)\in U$. We take those results as inputs.

In the coordinate order of the merged checker define two rows over $k$.

~~~text
lambda_1    0000000100004000000000000000000
lambda_2    0000000300202004000000000000000
~~~

**Extension theorem.** For $\ell=(\alpha,\beta)\in Z^*$ the homomorphism
$$
 n\longmapsto(\alpha\lambda_1+\beta\lambda_2)c(n)\qquad(n\in N)
$$
extends to an additive character of $K$ if and only if $\ell(W)=0$. Every such extension is independent of the canonical 26 when $\ell\ne0$. All its values on fifth powers are invariant under conjugation by $D$. Its value on $(\mathrm{ABaB})^5$ is $\alpha+\beta$.

**Proof.** Let
$$
 V=k[s,t]/(\mathfrak m^4,st^2+s^3,t^3+s^2t),\quad
 Q=V\rtimes C_5,\quad
 (i,x)(j,y)=(i+j,x+(1+s)^iy).
$$
We write the cyclic coordinate first. This group has exponent five by $s^4=0$ and order $5^9$. Mark it by $m_i=(1,R_i)$. The marks generate since $R_1,R_2,R_3$ span $1,t,t^2$ and their $s$-multiples span $V$. Both pentagons hold. The subspace $Z=\mathfrak m^3 V$ is central. We have a marked identification $Q/Z=G/A_R'$ by §2.

The paired calculation below gives a map $\Psi:\widetilde G\to Q$ taking zero-correction lifts of the first four marks to $m_i$ and restricting to $(\lambda_1,\lambda_2)$ on $E$. The actual lifts of the marks from $D$ may differ by central corrections. The star products on the adjusted lifts have central coordinates $(1,3)$ and $(4,3)$, evaluated with the fifth lift the inverse product of the first four. These two lifts of relations lie in $U$ since each mark occurs once and the fifth lift cancels their total in the abelianization. Their images span $Z$. Thus any nonzero combination of the two rows is nonzero on $U$.

Take $\ell\ne0$. A marked map $H\to Q/\ker\ell$ exists precisely when $W\subseteq\ker\ell$. Indeed a marked map into that group sends $A$ into an abelian subgroup. On $M$ it must send $S^j r_i$ to $(1+s)^j R_i$ modulo $\ker\ell$. This respects $T$ by the recursion for $r_i$, including the wrap at five. Its induced module map kills $\mathfrak m^4 M$. Conversely $V\to M/\mathfrak m^4 M$, $1\mapsto r$, is onto with kernel exactly $W$ by §2. If $W\subseteq\ker\ell$, passing to the indicated quotient yields the desired map and extends over $v_0$.

Compare the composite $K\to\widetilde G\to Q/\ker\ell$ with this marked map pulled back through $H$. They agree modulo the central line $Z/\ker\ell$ on the marks and on $N$, hence on $K$. Their quotient, in that order, is the required additive character using $\ell$ to identify the line with $k$. Conversely subtract such a character centrally from the composite. This kills $N$ and gives a map from $H$. Its values on the first four marks can be corrected by one character of $H_{\rm ab}$ to give exactly the prescribed lifts. The forward pentagon determines the fifth. The zero row extends trivially. The values on the target and conjugacy invariance follow from the computed rows and centrality of $E$. This proves the theorem.

**Verification of the paired map.** Check27.mjs forms the subgroup of $\widetilde G\times Q$ generated by the first four paired elements. It builds 12 pivots over $G$ and reduces the four inputs, all pivot fifth powers and all ordered pivot commutators. Every residual element over the identity is in $E\times Z$. The residuals span the graph of the two rows on a nine-dimensional subspace of $E$. To see why these tests suffice, take the pivots in increasing order of their first nonzero HWW coordinate. A commutator of two pivots projects beyond both leading indices. Induct from the last pivot upwards, adjoining a pivot to the subgroup generated by the later pivots and the central residuals. The checked commutators show the new pivot normalizes that subgroup, and its fifth power lies in it. The resulting ordered products project to distinct normal forms for the distinct exponent lists. Thus the computed residuals exhaust the kernel over $G$. Adjoining the graph of the two rows on all of $E$ gives a subgroup projecting bijectively to $\widetilde G$. Its other projection is $\Psi$.

## 4. A single target, an eleven-letter word and six directions

The extension theorem yields three equivalent statements.

- Some nonzero row in our plane extends.
- $\dim M\ge7$.
- At least one of $S_2,S_{-2}$ lies outside $A'$.

Each implies infinitude because finiteness forces $B=R$. For the particular target of §9 one needs $\ell(1,1)=1$. This can be achieved precisely if $(1,1)\notin W$. The exact calculation gives
$$
 \overline Y=s^2(ST-1)r=u+w+e
 =4\overline{S_2}+3\overline{S_{-2}}.
$$
Indeed $v_0v_2v_1^{-2}$ represents $Sr_2-(1+S)r=(ST-1)r$, and each bracket with $v_0^{-1}$ on the left acts by $-s$. Section 2 now proves the claimed equivalence with $Y\notin A'$.

**A shortest signed representative for this line in $Q$.** In the next formula only, use $a,b,c,d,e$ for $v_0,\ldots,v_4$ and capitals for inverses. The word
$$
 \Omega=\mathrm{bdacBDAebda}=T(S_2)\,T^2(S_{-2})^{-1}\,T^2(S_2)
$$
is obtained by free cancellation. It vanishes in $G$. In $M$ we have $t\overline{S_2}=e$ and $t\overline{S_{-2}}=4e$, with $e=s^3tr$ as in §2. Thus the shift contributions cancel and
$$
 \overline\Omega=2\overline{S_2}-\overline{S_{-2}}=3\overline Y.
$$
Its value for the formal marking of $Q$ is $(3,3)$ in $Z$. There is no shorter signed marked word with a nonzero value in $k(1,1)\subset Z$ in $Q$. Breadth-first search gives spheres of sizes $1,10,90,720,5170,32474$ through radius five. No two elements of the resulting ball differ by a nonzero element of that line. A word of length at most ten splits into two parts of length at most five, so its value is a quotient of ball elements. The minimality statement is in the alphabet of the five marks and their inverses, for that line in $Q$ only.

**Four vectors in the ordinary abelianization.** For $(p,q)$ representing one of the six projective directions of $k^2$, put $U_{p,q}=S^pT^q$ on $M$. The coefficient vector of $(U_{p,q}-1)^3r$ in degree three before quotient by $W$ is
$$
 (p^3-3pq^2,\ 3p^2q-q^3).
$$

| $(p,q)$ | Vector |
|---|---|
| $(0,1)$ | $(0,4)$ |
| $(1,0)$ | $(1,0)$ |
| $(1,1)$ | $(3,2)$ |
| $(1,-1)$ | $(3,3)$ |
| $(1,2)$ | $(4,3)$ |
| $(1,-2)$ | $(4,2)$ |

These give the six distinct lines of $Z$. The four vectors $r,Ur,U^2r,U^3r$ are independent exactly when $(U-1)^3r\ne0$, by nilpotence and the triangular change of basis to differences. By §2 this happens in exactly zero, five or six directions as $\dim M$ is six, seven or at least eight. For $U=ST^{-1}$ this independence is exactly the target test. For $U=ST^{-2}$ it is equivalent to $S_2\notin A'$ and would imply $J_2\ne1$.

## 5. A group of order 625 for the second row

Project the module $V$ onto $k[s]/(s^3)$ by retaining the coefficients of $t,st,s^2t$, in that order. This map is $k[s]$-linear. Thus the marking in
$$
 P=(k[s]/(s^3))\rtimes C_5,\qquad
 v_i\longmapsto\left(1,\binom i2-\mathbf1_{i=4}s^2\right)
$$
is a projection of the marking of $Q$ with action $1+s$. Both pentagons vanish. Both stars have value $3s^2$. The ordered product of the five squared marks gives $s^2$.

The marking descends to $H$ if and only if $\lambda_2 c$ extends to $K$. One direction follows by projecting the marked map of §3. For the other, compare the given map to $P$ with the projected $\Psi$ on $K$. They agree modulo the central line $ks^2$, so their difference extends $\lambda_2 c$. Equivalently
$$
 s^2(r_2-2r_1)\notin s^3M.
$$
Indeed $r_2-2r_1=tr$ and $s^3 M=\langle u,e\rangle$. This is precisely the condition that all relations in $W$ have second coordinate zero.

There is an additive formulation using just the fifteen generators of $A$ from §1. The prescribed values
$$
 \theta\big(v_0^j(v_i v_0^{-1})v_0^{-j}\big)
  =\binom i2\binom j2,\qquad 1\le i\le3,\quad 0\le j<5
$$
must respect every ordinary relation of $A$. Necessity follows by taking the top coefficient in $P$. Conversely, if $\theta$ descends, then
$$
 x\mapsto \theta(s^2x)+s\theta(sx)+s^2\theta(x)
$$
defines the required map $M\to k[s]/(s^3)$. For equivariance use $\theta(s^3M)=0$, which follows by taking third differences in $j$. The first four marks then have the required images, and the forward pentagon determines the fifth. This condition on all relations remains open.

## 6. Exactly 32 dimensions in a bounded version

Use the word metric on $D$ in $a^{\pm1},b^{\pm1}$, so a syllable of exponent two costs two. Set
$$
 K_n=\langle v_0,\dots,v_4,\ q^5: |q|_D\le n\rangle\le D.
$$
For $12\le n\le16$ consider the characters $\eta:K_n\to k$ for which some $\lambda\in E^*$ satisfies
$$
 \eta(q^5)=\lambda c(q^5)\qquad (|q|_D\le n).
$$
This bounded space has dimension **33**. If we additionally prescribe $\eta(v_4v_3v_2v_1v_0)=\lambda c(v_4v_3v_2v_1v_0)$, using the known ordinary reverse pentagon, its dimension is **32**. This includes the 26 canonical dimensions and the two independent directions of §3.

For comparison, the corresponding full space on $K$ with restriction to $N$ factoring through $E$ has dimension between 26 and 32. Its dimension equals 26 if $B$ is finite. We do not give an upper bound of 32 for the larger ordinary space subject only to the 16 families of §9.

**Why precisely these dimensions?** The short corrections through length seven span $E$ by the check on the 30 roots and three active roots, so $\lambda$ is determined. At fixed $\lambda$ there are at most four free mark values since the forward product is a prescribed fifth power with a root of length five. There are exactly four whenever a solution exists, by adding characters of $G$. On $v_0^5$ and $(v_0v_1)^5$ a character must vanish since both roots belong to $K_n$. Their lengths are seven and twelve and the corrections have rank two.

These two corrections span $\widetilde G^5$. Here is why the finite check on 156 representatives suffices. The group $\widetilde G$ has class at most five, since $G$ has class four, and all fifth powers are central of exponent dividing five. In a group of class at most four whose derived subgroup has exponent five, the Hall–Petresco formula gives $(xy)^5=x^5y^5$. All correction terms have powers divisible by five. Now descend on $i$ from five to two, assuming $\gamma_{i+1}(\widetilde G)$ has exponent dividing five. For $c_0=[x,y]$ with $y\in\gamma_{i-1}$, the group generated by $x,c_0$ has class at most four since a nontrivial bracket of length five involving $c_0$ would have weight at least six. Its derived group is in $\gamma_{i+1}$. Thus $x^5 c_0^5=(xc_0)^5=x^5$ by conjugacy. The subgroup $\gamma_i$ has class at most two and is generated by such commutators, so it has exponent dividing five. Applying the same argument to $x$ and any element of $\gamma_2$ shows that taking fifth powers depends only on the class modulo $\gamma_2$. Multiplication by a member of $E$ also preserves fifth powers. We can therefore work on $G_{\rm ab}=k^4$, and scaling a representative scales its fifth power. Check27.mjs verifies rank two on all $(5^4-1)/4=156$ projective representatives.

For a nonzero $\lambda$ killing these two vectors, the quotient $\widetilde G/\ker\lambda$ has exponent five. Take the natural map of $K_n$ into this quotient. The universality calculation below gives a second map sending the first four marks to their actual lifts there, the last to the inverse product, and all prescribed powers to one. The maps agree in $G$. Their difference in the central line realizes $\lambda$. The zero functional has the zero solution. This proves $31-2+4=33$.

The reverse constraint asks exactly that $\lambda$ vanish on the difference of the reverse and forward corrections. Indeed both products have the same additive value. The difference is computed by using any four lifts and closing with the inverse product, since central changes cancel. This raises the rank from two to three. Both rows of §3 vanish on all three constraints by the paired map. Every full solution restricts injectively to this bounded test because the short corrections determine $\lambda$ and the marks together with $N$ generate $K$. Conversely, only a solution for arbitrarily large radii would justify the passage to the full group. For fixed mark and correction values the assignments on smaller generating sets are then automatically compatible.

**Universality at radius 16.** Let $L_n$ be the quotient of $K_n$ by the normal closure in $K_n$ of the displayed powers. The [based-root verifier](../notes/circuits/Radius.md) packs low-degree vertices and traverses known paths from both ends. The result is
$$
 L_n/L_n^5\simeq B(4,5)\qquad(5\le n\le16).
$$
The four marks generate the quotient since the forward product dies. The reverse map follows from the following verified construction with arbitrary values of those marks in any exponent-five group.

The verifier labels the edges of a partial graph for the two cyclic factors. Its last pass substitutes these labels on every original path and checks each equation by free reduction and fifth powers. The proof that this yields a homomorphism on $K_{16}$ is in [Radius](../notes/circuits/Radius.md).

| Quantity | At radius 16 |
|---|---:|
| Equations including the five marks | 11,985,241 |
| Reachable vertices | 361,470,567 |
| Chords | 11,868,793 |
| Equations reducing to the empty word | 11,985,188 |
| Remaining literal fifth powers up to conjugacy | 53 |

The first radius detecting the reverse pentagon in the class-two test of the linked note thus satisfies $17\le n_0\le25$. The upper bound uses the repository's existing 22-power certificate. This test counts **the whole conjugated root**. It does not impose arbitrary translates of the short powers. The separate [PairSupport](PairSupport.md) gives a necessary ten-type support bound allowing arbitrary translates in the 16-family test.

## 7. Replay

From `research/burnside-star`, use Node.js 20 or later, Bash and a 64-bit C++17 compiler. Keep assertions enabled.

~~~bash
# research/burnside-star/rank/replay.sh
bash rank/replay.sh
bash rank/replay.sh --radius
~~~

The first command checks the two rows, finite image, signed length bound, ring identities, support calculation and direction bounds. The second runs the larger radius-16 graph calculation, which used about 6.3 GiB peak resident memory on Linux. See also the [circuit replay](../README.md#circuit-replay) for the inputs to the central extension.
