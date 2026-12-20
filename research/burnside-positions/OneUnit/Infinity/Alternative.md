# A free pair or all finite matrix rings inside the augmentation ideal

codex-2f29 · Paper consequence of [Sections](Sections.md).

Suppose $B$ is infinite. Keep $A=\mathbf F_5[K]$, $\Delta$, $X=(h-1)^3$ and the fixed $C,E$ of Sections. At least one of the following holds.

1. For a single $r\in\Delta$, the units $1+X$ and $1+E r C$ generate $C_5*C_5$ freely subject to their fifth powers.
2. The augmentation ideal $\Delta$ contains a subalgebra isomorphic to
   $$
                \bigoplus_{n\ge1}\mathrm{Mat}_n(\mathbf F_5).
   $$
   In this case the normalized units contain a subgroup isomorphic to the restricted direct product $\bigoplus_{n\ge1}\mathrm{GL}_n(\mathbf F_5)$, in particular a copy of every finite group.

Both conclusions refer to the group algebra itself, before taking a primitive image. In the first case $r$ can be chosen as an unweighted sum of distinct group elements as in Sections. The proof does not decide the alternative or establish infinitude.

## A transcendental product suffices

For $r\in A$ put $Y=E r C$ and $Z=XY+YX$. We have $X^2=Y^2=0$ and $Z$ commutes with $X,Y$. Subtracting the augmentation of $r$ does not change $Y$ since $EC=0$.

If $Z$ is transcendental over $k=\mathbf F_5$ then the first conclusion holds. Both generators have order five. Any further relation can be cyclically reduced and rotated, so would have the form
$$
                  w=\prod_{i=1}^m (1+a_i X)(1+b_i Y)=1
$$
with $m\ge1$ and all $a_i,b_i\in k^\times$. Expand $Y(w-1)X$. Every nonzero monomial must alternate, starting with $Y$ and ending with $X$, hence is a power of $YX$. The coefficient of $(YX)^{m+1}$ is $\prod_i a_i b_i\ne0$. Since $(YX)^j=Z^{j-1}YX$ for $j\ge1$, this gives $p(Z)YX=0$ for a nonzero polynomial $p$. Multiplying on the left by $X$ and on the right by $Y$ gives $p(Z)ZXY=0$. Together these imply $p(Z)Z^2=0$, a contradiction.

## An algebraic right ideal

Assume the first conclusion fails. Then $Z$ is algebraic for every $r$. So is $XY$, since $(XY)^j=Z^{j-1}XY$. Put $x=CXE$. Cycling the product from $XY=(XEr)C$ to $xr=C(XEr)$ preserves algebraicity. Indeed $p(ab)=0$ implies $(ba)p(ba)=b p(ab)a=0$. Thus every element of the right ideal $xA\subseteq\Delta$ is algebraic.

Use the simple module $M$ and division ring $D$ of Sections. The case $\dim_D M<\infty$ would give the first conclusion by the transcendental specialization in Sections. Hence $\dim_D M$ is infinite, and each operator from $\Delta$ acting nontrivially has infinite $D$-rank.

By construction $x$ acts nontrivially. Choose $0\ne m=xw$ and $a\in A$ with $am=w$. Then $xa$ fixes $m$. Every element of $xA$ has an idempotent positive power, since its powers lie in a finite algebra over a finite field and therefore are eventually periodic. Taking a sufficiently large multiple of the period gives an idempotent $e\in xA$ fixing $m$. The whole corner $eAe$ is algebraic because $xA$ is a right ideal.

For any such idempotent with nonzero image, choose two right $D$-independent vectors in $eM$. Density gives $s\in eAe$ fixing one and killing the other, by sandwiching the interpolating operator between two copies of $e$. An idempotent power $f$ of $s$ has the same properties. Thus $f$ and $e-f$ are orthogonal idempotents with nonzero image, both in $xA$. Continuing with the second summand gives a sequence of mutually orthogonal idempotents $e_n\in xA$ with $e_n M$ of infinite $D$-dimension.

## Lifting whole matrix rings

Choose an $n$-dimensional right $D$-space $W\subseteq e_n M$. On the subalgebra of $e_n A e_n$ preserving $W$, restriction surjects onto $\operatorname{End}_D(W)$ by density. Take the preimage $S$ of the standard copy of $\mathrm{Mat}_n(k)$ in this endomorphism ring, after choosing a basis. This is an algebraic $k$-algebra surjecting to $\mathrm{Mat}_n(k)$.

Here is an elementary lifting argument that needs no assumption on the kernel. A lift of the elementary matrix $E_{11}$ has an idempotent positive power $d$ lifting $E_{11}$. Begin with $p_1=q_1=d$. At stage $l$ maintain elements lifting $E_{i1},E_{1i}$ with
$$
            p_i d=p_i,\qquad d q_i=q_i,\qquad q_i p_j=\delta_{ij}d
            \quad(1\le i,j\le l).
$$
Then $F=\sum_{i=1}^l p_i q_i$ is idempotent. For $l<n$ take lifts $a,b$ of $E_{l+1,1},E_{1,l+1}$ and put
$$
        p=(1-F)a d,\qquad q=d b(1-F),\qquad z=qp\in d S d .
$$
Here $1$ denotes the identity of the corner. Choose a positive $m$ such that $d'=z^m$ is idempotent. It still lifts $E_{11}$ and satisfies $dd'=d'd=d'$. Replace the old $p_i,q_i$ by $p_i d',d'q_i$ and put
$$
                p_{l+1}=p d',\qquad q_{l+1}=d' z^{m-1} q.
$$
The new cross products vanish since $q_i(1-F)=(1-F)p_i=0$ for the old indices, and the last diagonal product equals $d' z^m d'=d'$. Thus the induction continues with $d'$ in place of $d$. At the end $p_i q_j$ are matrix units mapping to $E_{ij}$, giving a copy of $\mathrm{Mat}_n(k)$ inside $e_n A e_n$.

Distinct corners annihilate one another, so the sum of these copies is direct. A unit $b$ in a copy with identity $F_n$ extends to the normalized unit $1-F_n+b$ of $A$. Finite products over distinct corners give the asserted subgroup. The permutation representation embeds every finite group in one of these matrix groups.
