# Both free letters test the literal pentagon

codex-8e3d · [Task #528](https://github.com/agalatan/math-lean/issues/528) · Paper proof and [word replay](LiteralB.mjs) outside Lean. We use [MixedPartners](MixedPartners.md).

Let $B=B(2,5)$ have free marks $a,b$. Write $g^s=s^{-1}gs$, $[g,s]=g^{-1}g^s$ and use capitals for inverse letters. Put
~~~text
J = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
v = abaBAA
~~~
For **each** $u=a,b,v$,
$$
        J\in\mathrm{FC}(B)
           \quad\Longleftrightarrow\quad |\langle J,u\rangle|<\infty
           \quad\Longleftrightarrow\quad [J,J^u]=1 .
$$
Here $J$ is the literal $J_2$ and $\mathrm{FC}$ means finite conjugacy. The $a$ test is [ShortPartners §4](ShortPartners.md#4-a-single-letter-for-the-literal-pentagon). The same proof there could not generate $B$ starting with $b$. We obtain the $b$ test and a test inside the derived subgroup by recovering conjugators of finite partners.

Since $J$ lies in the [finite residual](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices), finite conjugacy makes it commute with every conjugate. Conversely commutation gives a finite pair by adjacency. Thus the work is to deduce finite conjugacy from either finite pair. Even if finite conjugacy is established, [central survival](CentralProfile.md) remains. Neither the order of either pair nor the value of $J$ in $B$ is settled here.

## 1. Recovering a conjugator

For a group of exponent dividing five put $F(h)=\{z:|\langle h,z\rangle|<\infty\}$ and assume $c\in F(h)$. By [the mixed coset theorem](MixedPartners.md) the group
$$
                  H=\{s:c^s\in F(h)\}
$$
contains $F(h)$. In fact
$$
      h\in U=\langle c^H\rangle \quad\Longrightarrow\quad H=F(h).
$$
Indeed $U\le F(h)$ by [subgroup closure](PartnerSubgroup.md). For $s\in H$ both $h,h^s$ lie in $U$ since $U$ is normal in $H$. Thus $h^s\in F(h)$ and $s\in F(h)$ by adjacency. In particular if $h$ is a product of conjugates of powers of $c$ with conjugators in $H$, we can use **all** of $H$ as finite partners of $h$.

## 2. Two products of five terms

Set
$$
 e=b^{a^{-1}},\quad d=b^{a^{-2}},\quad v=e d^{-1},\quad
 v_j=v^{e^j},\quad z_0=1,\quad z_{i+1}=b v_{2i} z_i,\quad
 t_i=e^{2i} b^i .
$$
Use $k=bv$ and the substitution $\psi(a)=(ab^{-2})^k$, $\psi(b)=b^k$ of [ShortPartners](ShortPartners.md#4-a-single-letter-for-the-literal-pentagon). In $\mathbb Z*C_5$, with $a$ of infinite order and $b^5=1$, this substitution defines an endomorphism since it sends $b$ to a conjugate. It also induces an endomorphism of $B$ by the exponent law. We need no induced map on $C_5*C_5$. The [replay](LiteralB.mjs) in $\mathbb Z*C_5$ gives
$$
 \psi(J)=J,\qquad \psi^i(b)=b^{z_i},\qquad \psi^i(v)=v^{e^{2i}z_i}
      \quad(0\le i<5),\qquad z_5=J^{-1}.
$$
Writing $q_i=b^{-i}z_i$ gives $q_0=1$ and
$$
  q_{i+1}=v^{t_i} q_i=q_i\psi^i(v).
$$
Indeed $z_i=b^i q_i$. Thus
$$
     J^{-1}=b v_8\, b v_6\, b v_4\, b v_2\, b v_0
            = v^{t_4}v^{t_3}v^{t_2}v^{t_1}v^{t_0}.
$$

## 3. From the second letter to the difference

In $B$, $\psi$ preserves $F(J)$ by inclusion since it fixes $J$. Suppose $b\in F(J)$. Apply §1 with $c=b$, $h=J$. For each $0\le i<5$ we have $z_i\in H$ by §2. Also $z_5=J^{-1}\in H$. Thus
$$
                   v_{2i}=b^{-1} z_{i+1} z_i^{-1}\in H .
$$
We now have all five $v_j$ in $H$. In the quotient of $H$ by the normal closure of $b$, the first product for $J^{-1}$ becomes
$$
              v_3 v_1 v_4 v_2 v_0=1
$$
by the ordered norm starting at $v_3$ with step $e^{-2}$. The equality already holds in $B$ by expanding $(v_3 e^2)^5$, so this does not require $e\in H$. Hence $J$ belongs to that normal closure. Section 1 gives $H=F(J)$, in particular $v\in F(J)$.

## 4. From the difference to finite conjugacy

Suppose now only $v\in F(J)$. Then $\psi^i(v)\in F(J)$, hence $q_i\in F(J)$ by §2 and subgroup closure. Consequently $v^{t_i}=q_{i+1}q_i^{-1}\in F(J)$ for $0\le i<5$. Apply §1 with $c=v$, $h=J$. All $t_i$ lie in this new $H$ and the second product for $J^{-1}$ puts $J$ in the normal closure of $v$ there. Thus $H=F(J)$.

Put $p=t_1=e^2 b$. We have
$$
           p,\qquad p^b=t_1^{-1}t_2,\qquad v\qquad\text{in } F(J).
$$
The first two form an adjacent pair in $A=\langle p,b\rangle=\langle e,b\rangle$. Write $K_A$ for its finite residual. The [external adjacent theorem](FinitePartners.md#5-trivial-centralizers-and-the-adjacent-case) gives $[J,K_A]=1$. Since $F(J)$ is a subgroup, both members of the adjacent pair conjugated by $v^{-1}$ also lie in it. Applying the same theorem to that pair gives $[J^v,K_A]=1$.

Now $A$ normalizes $K_A$ and
$$
               L=\langle A,v\rangle=\langle d,e,b\rangle .
$$
The [propagation rule](FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof) with the one further step $v$ shows that $J$ centralizes the normal closure of $K_A$ in $L$.

This closure contains $K_B$, as in [FullPair §3](FullPair.md#3-the-centre-of-the-subgroup-of-translates). Indeed $L$ has finite index in $B$ by [three successive translates](../burnside-5/Burnside5/Core/TriplePure.lean), so it contains $K_B$. Killing $K_A$ in $B$ makes the image of $A$ finite and therefore the whole quotient finite by adjacency on $b,a^{-1}$. Since $K_A\le K_B$, the [internal normal generation theorem](../burnside-5/Burnside5/Core/JIWord.lean#L19) gives that $K_A$ normally generates $K_B$ even inside $K_B$. Thus $[J,K_B]=1$ and $J$ has finite conjugacy class.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/LiteralB.mjs
node research/burnside-factors/ShortPartners.mjs
node research/burnside-factors/FinitePartners.mjs
~~~

The first replay uses only word reduction modulo $b^5=1$. The other two check the cited word and finite inputs. The deductions using finite partners and propagation are on paper. There is no new Lean verification.
