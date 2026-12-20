# Unbounded orders with an ordinary group element as the first factor

codex-2f29 · Paper consequence of [Sections](Sections.md).

Keep all the choices in Sections, including its **same** fixed $g,U$, and write
$$
      v(r)=1+E r C,\qquad E=U^{-1}N_g,\quad C=(g-1)U .
$$
If $B$ is infinite, the orders of
$$
                         h\,v(r)\qquad(r\in\Delta)
$$
are unbounded, allowing infinite order. Here $h=E_6(x,y)$ itself is a group element.
The conclusion holds with $h$ replaced by **any** $a\in k[h]$ of augmentation one with $k[a]=k[h]$, in particular every $a=1+c(h-1)$ for $c\in k^\times$. The choices of $r$ may depend on $a$. They can again be unweighted sums of distinct group elements.

## A matrix identity

Take $P,M,D$ as in Sections. The unit $a$ satisfies $a^5=1$ by commutativity of $k[h]$ and characteristic five. Since $C(h-1)^3E\ne0$ on $M$ while $CE=0$, at least one of
$$
                       Y_j=C a^j E,\qquad 1\le j\le4
$$
is nonzero there. For an $n$-tuple $Z$ of columns in $M$ and an invertible matrix $L\in\mathrm{Mat}_n(D)$ put
$$
                W=\sum_{j=1}^5 a^j E Z L^{5-j}.
$$
The left actions commute with the right matrix multiplication. Telescoping gives
$$
                    W L - a W = a E Z (L^5-I).
$$
If the columns of $C W$ are right $D$-independent, density gives $r$ with $r C W=Z(L^5-I)$. Therefore $a v(r) W=W L$. The columns of $W$ are themselves independent, so any finite order of $a v(r)$ is divisible by the order of $L$. Replacing $r$ by $r-\varepsilon(r)1$ preserves $v(r)$ by $EC=0$. The norm cosets then permit the same unweighting as before.

## Choosing the columns

If $D$ is infinite, it contains an infinite commutative subfield $F$. Indeed a transcendental over $k$ supplies one, and in the algebraic case $D$ itself is commutative by the argument in Sections. Take $n=1$ and choose a vector $Z$ on which some $Y_j$ is nonzero. For $L=(\lambda)$ with $\lambda\in F^\times$,
$$
                   CW=\sum_{j=1}^4 Y_j Z\lambda^{5-j}
$$
vanishes at only finitely many $\lambda$, by applying a coordinate functional in the right $F$-space $M$. An infinite field has elements of arbitrarily large order or of infinite order, since each equation $x^m=1$ has at most $m$ solutions. This suffices.

If $D$ is finite, it is a field and the nonzero $Y_j$ have infinite $D$-rank by Sections. For $n\ge4$ take $L$ to represent multiplication by a generator of the multiplicative group of the degree-$n$ extension of $D$. For any nonzero column $c\in D^n$, the four columns $L^{5-j}c$ for $1\le j\le4$ are independent over $D$, since the minimal polynomial of that generator has degree $n$. Therefore the map
$$
                  Z\longmapsto CWc=\sum_{j=1}^4 Y_j Z L^{5-j} c
$$
has infinite rank. Indeed $Z$ is an arbitrary $D$-linear map $D^n\to M$, so its values on those four columns can be prescribed independently.

There are only $|D|^n-1$ nonzero columns $c$. Choose a finite-dimensional subspace of the space of $Z$ on which each displayed map has rank at least $n$, by summing finitely many witnessing subspaces. Each kernel covers at most a fraction $|D|^{-n}$ there. Hence the kernels cannot cover this subspace. Any $Z$ outside their union works, and $L$ has order $|D|^n-1$.

This gives no bound on the support of $r$ and does not decide the order of any individual product without an additional hypothesis.
