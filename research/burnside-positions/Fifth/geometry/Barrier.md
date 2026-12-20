# Limitation of the finite signed equations

The integral argument gives $125D=0$ in [Integral.md](Integral.md). The following check shows that the finite incidences and power comparisons specified here cannot by themselves replace 125 by 25 or by 5. The check concerns a finite relaxation. It makes no claim that $D$ has order 125 in the actual relation module.

For each of the four pairs $(a^i,b^j)$ with $i,j\in\{1,2\}$, take a scalar label for every signed triangle and every signed vertex of the construction there. Denote the labels of $g\Delta$ and $g(e_1+e_2)$ by $d(g),y(g)$ respectively. Impose these equations separately at each pair.

1. Opposite triangles and opposite vertices have opposite labels.
2. At every vertex the sum of the incident triangle labels is zero.
3. At every vertex $w$ the sum of the labels $y(v)$ with $\det(w,v)=1$, multiplied by five, is zero. Here $y(v)$ denotes the label at vertex $v$.

For any signed powers extend these tables by applying the diagonal matrix of the signs on the left of $g$. For reversed inputs apply the swap matrix on the left of $g$ before the sign matrix. Define
$$
 x(g)=d(g)+d(gST),\qquad z(g)=y(g)+2d(g).
$$
These correspond to $gX$ and $gZ$. Finally compare a pair to the pair with first input squared, indicated by a prime. For all five $t\in\langle T\rangle$ impose
$$
 d'(t)=d(t^2)+d(t^2T),\qquad x'(t)=z(t^2),\qquad z'(t)=x(t^2R).
$$
Indeed $Pt=t^2P$, $PD=(1+T)D$, $PX=Z$ and $PZ=RX$. The comparisons include reversed inputs and independent sign choices.

[Barrier.py](Barrier.py) contains four explicit tables modulo 125. Run `python3 Barrier.py` with [Integral.py](Integral.py) alongside it. The script checks all the above equations and finds $d(I)=1$ at the original pair. Labels are specified in lexicographic order, picking the lesser of each opposite pair and sorting the vectors within each triangle. Entries are residues modulo 125.

Thus an improvement by a factor of five needs some further information. In the actual group all these labels come from a single function on words with the fifth-power insertion rule. The tables here impose only the stated constraints on those values.
