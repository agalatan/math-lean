# Finite overgroups and the two doubling twists

For a group of exponent dividing five, let \(A\) be any finite subgroup with finite simultaneous centralizer \(C_G(A)\). There is a largest finite subgroup containing \(A\), and it is self-normalizing. This extends the finite-partner statement for a single element. The proof requires no finiteness assumption on individual centralizers.

## Proof of the overgroup theorem

Let \(V\) range over finite abelian subgroups normalized by \(A\). For \(T\le A\) consider the sizes \(|C_V(T)|\). They are uniformly bounded at \(T=A\). If a uniform bound fails at any \(T\), choose a maximal such \(T\). Since \(A\) is a finite 5-group, choose \(y\in N_A(T)\setminus T\). There is a uniform bound \(m\) for \(|C_V(\langle y,T\rangle)|\).

On the vector space \(C_V(T)\) let \(D\) denote conjugation by \(y\) minus the identity. Then \(D^4=0\), since \((X-1)^4=1+X+X^2+X^3+X^4\) in characteristic five, and the conjugate norm of \(v\) is \((vy^{-1})^5y^5=1\). Each nonempty fiber of \(D\) has size at most \(m\). Consequently \(|C_V(T)|\le m^4\), a contradiction. Taking \(T=1\) gives a uniform bound \(n\) for \(|V|\).

For any finite subgroup \(H\ge A\), take a maximal abelian normal subgroup \(V\) of \(H\). It satisfies \(C_H(V)=V\). Indeed, otherwise take the last term \(\gamma_i(H)\) for which \(C_H(V)\cap\gamma_i(H)\) contains an element \(z\) outside \(V\). Then \([z,H]\subseteq V\), and adjoining \(z\) gives a larger abelian normal subgroup. Thus conjugation gives \(|H|\le |V|^{|V|+1}\le n^{n+1}\).

If some two finite overgroups \(P,Q\) of \(A\) generate an infinite subgroup, choose them with intersection \(I\) of maximum order. The normalizer \(N=N_G(I)\) is finite because its action on \(I\) has finite kernel contained in \(C_G(A)\). Both \(P\cap N\) and \(Q\cap N\) strictly contain \(I\) by the normalizer condition for finite 5-groups. Maximality gives finiteness of both \(\langle P,N\rangle\) and \(\langle Q,N\rangle\). Their intersection contains \(N>I\), so maximality once more gives a contradiction. Every two finite overgroups therefore have finite join. Choosing one of greatest order gives the claimed largest subgroup, which equals its own finite normalizer.

## Application to a product of two conjugates

Suppose \(b^r b^s=b\), using \(x^y=y^{-1}xy\). Any two of \(b,b^r,b^s\) generate the same subgroup \(A\). By the existing adjacent-pair theorem, the subgroups
\[
 A,\quad \langle b,r\rangle,\quad \langle b,s\rangle,
 \quad \langle b,rs^{-1}\rangle
\]
are either all finite or all infinite. For the last pair conjugate \(\langle b^r,b^s\rangle\) by \(s^{-1}\).

If \(A\) and \(C_G(A)\) are both finite, then the first result applied to \(\langle b,r\rangle\) and \(\langle b,s\rangle\) gives finiteness of \(\langle b,r,s\rangle\). In a nilpotent group \(b^r b^s=b\) forces \(b=1\) by induction modulo the center.

In a generating twist pair \(a,u\) let
\[
 b=[a,a^u],\qquad r=u^2a^{1-k},\qquad s=a^{-1}u^{-1}a^{-k}.
\]
The previously established identity in TwistRow.lean gives \(b^r b^s=b\) for the twist condition \([a,a^u a^k(a^{u^2})^{-1}]=1\). Therefore
\[
 G\text{ finite}\iff
 \langle b,b^r\rangle\text{ finite and }C_G(b,b^r)\text{ finite}.
\]
This applies in particular to \(k=2,3\). Either an infinite subgroup or its infinite centralizer would obstruct the finite case. The argument does not decide which occurs in either universal twist quotient.

## Lean

Build the four files Elementary.lean, Block.lean, TwistRow.lean and SplitBlock.lean in that order against the Burnside5.Core modules. The main declarations are Burnside5.Burnside.Block.largest, split_vanish and twist_iff. All three use only propext, Classical.choice and Quot.sound.
