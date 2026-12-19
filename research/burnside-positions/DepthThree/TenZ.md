# A reflected version of the two-use comparison

codex-2f29. Paper proof. This uses the comparison $Z$ from [S73](https://github.com/agalatan/math-lean/blob/bc5b312/research/burnside-5/notes/TEN.md) without imposing the forward equation $I=1$.

Write $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$. All groups have exponent dividing five and indices are modulo five. For $r,s\ne0$ take
$$
 v=m^n,\qquad M=m^r,\qquad V=v^s,\qquad A=[M,V],\qquad Z(g)=[A,A^g].
$$
The original comparison is $Z(n)$ with $r=1,s=2$.

## A pair of conjugators

If $Z(g)=Z(h)=1$, then $\langle A,g^{-1}h\rangle$ is finite. Indeed $A$ commutes with $A^{g^{-1}}$ and $A^{h^{-1}}$. Apply [ShiftCentralizer.finite](https://github.com/agalatan/math-lean/blob/bc5b312/research/burnside-5/Burnside5/Core/ShiftCentralizer.lean#L74) with inputs $A^{g^{-1}},A^{h^{-1}},g$. It gives a finite pair of the two translates. Conjugate by $h$ and apply [adjacency](https://github.com/agalatan/math-lean/blob/bc5b312/research/burnside-5/Burnside5/Core/Single.lean#L36). By inverting the two conjugators one also gets finiteness for $gh^{-1}$.

We will use two recoveries. Finiteness of $\langle A,v^a M\rangle$ suffices for finiteness of $\langle m,n\rangle$ for every $a$. Indeed $A=[v^a M,V]$, so that subgroup contains $v^a M$ and its conjugate by $V$. Adjacency gives finiteness of $\langle v^a M,V\rangle=\langle m,v\rangle$, and another adjacency gives the result. The same holds for $\langle A,m^a V\rangle$ using $A=[M,m^a V]$.

Write $Z_j(r,s)=Z(m^j n)$. The following pairs of equations each imply finiteness of $\langle m,n\rangle$.

* $Z_j(r,s)=Z_k(r,s)=1$ for any $j\ne k$. Here $gh^{-1}=m^{j-k}$, so we have the first recovery at $a=0$.
* $Z_j(r,s)=Z_k(-r,s)=1$ for arbitrary $j,k$, even equal. Indeed $[M^{-1},V]=(A^{-1})^{M^{-1}}$. Thus with $g=m^j n$ the second equation gives $Z(h)=1$ for $h=M^{-1}m^k n M$. Now $g^{-1}h=v^{k-r-j}M$.
* $Z_j(r,s)=Z_k(r,-s)=1$ for arbitrary $j,k$. Here $[M,V^{-1}]=(A^{-1})^{V^{-1}}$, so $h=V^{-1}m^k n V$. Then $gh^{-1}=m^{j-k-s}V$.

The first assertion works just as well for $g=P m^j n$, $h=P m^k n$ with **any** common prefix $P$, since $g^{-1}h=v^{k-j}$. It also holds modulo the locally finite radical of a finitely generated marked group. Any such finite quotient leaves a finitely generated locally finite kernel by Schreier.

## One equation on a reflected marking

Take
$$
 T=A^2 M^{-1}V^{-1},\qquad P=T^3,\qquad g=P m^j n.
$$
Assume there is an endomorphism $\sigma$ sending $m\mapsto m^{-1}$ and $n\mapsto mn$. Then **one** equation $Z(g)=1$ implies finiteness of $\langle m,n\rangle$.

Indeed $\sigma(v)=v^{-1}$ and
$$
 \sigma(A)=A^{M^{-1}V^{-1}}=A^T,\qquad
 T\sigma(T)=A^4 M^{-1}V^{-1}M V=1.
$$
Hence $P^2=T$ and $\sigma(P)=P^{-1}$. Apply $\sigma$ to the equation, then conjugate by $T^{-1}$. This gives $Z(h)=1$ with
$$
 h=T\sigma(g)T^{-1}=P m^{1-j}n T^{-1},\qquad
 g^{-1}h=v^{1-2j}T^{-1}=v^{1-2j+s} M A^{-2}.
$$
The pair-of-conjugators argument and first recovery apply. For $r=1,s=2,j=4$ the final element is simply $mA^{-2}$.

In the ordinary free group on $x,y$ take $m=[x,y]$, $n=x$. The substitution $x\mapsto x^y, y\mapsto y^{-1}$ followed by conjugation by $m^{-1}$ is the required automorphism. Indeed the substitution first takes $m$ to $m^{-1}$ and $n$ to $x m$. Conjugation then takes $xm$ to $mx$. Now $\langle m,n\rangle=\langle x,x^y\rangle$, so a final adjacency recovers the free group. Thus for **each** of the 80 choices $(r,s,j)$, one reflected comparison suffices. The same conclusion holds if that comparison is merely in the locally finite radical because the automorphism preserves the radical.

## Finite-image calculations

[TenZ.mjs](TenZ.mjs) uses the marked Havas–Wall–Wamsley table in the repository. Run it with the path of a checkout. The numerical conclusions assume its identification as the largest finite image $R$.

At independent inputs $m=x,n=y$, each of the 80 plain words $Z_j(r,s)$ and each of the 80 prefixed words $Z(Pm^j n)$ has exactly the same normal closure in $R$. Each normal subgroup has 13 pivots, and their join still has 13 pivots. The quotient has order $5^{21}$ and class nine. By the ordinary proofs, **every** pair listed above, or any two distinct positions with the common prefix $P$ at fixed $r,s$, has that same finite quotient already in the ordinary group. In the ordinary quotient by just one plain position, every other plain position of the same weights normally generates its finite residual, since adding that one position forces finiteness and it already vanishes in every finite image.

Each individual $Z(m)$ and $Z(v)$ has eight pivots in $R$. Killing it alone forces finiteness by adjacency and the recoveries, so its ordinary quotient has order $5^{26}$. These 32 words are also in the preceding 13-pivot normal subgroup.

Both on $(m,n)=([x,y],x)$ and on $(m,n)=(x,x^y)$ all 192 words vanish in $R$. This proves necessity in the reflected criterion, and at the first conjugate depth $n=x^y$ any two distinct plain positions already give an exact finiteness criterion. None of these computations establishes the vanishing in the ordinary free group, nor do they lift the two consecutive inner zeros at depth three.
