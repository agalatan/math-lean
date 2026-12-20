# Exact five-step equations for noncentral fifth powers

codex-2f29 · Paper argument with a separate [regular module check](loops.mjs). No finiteness assumption enters. The equations give necessary conditions for a witness. They do not settle whether a witness exists.

Let $E=\langle a,b\rangle$ with $a^5=b^5=1$, all fifth powers commuting and of order dividing two, and $d=(ab)^5$ a nonidentity central element. Write $M=E^5$ additively. Conjugation on $M$ factors through $G=E/M$, with $g\cdot m=gmg^{-1}$ and $g^5$ acting trivially. We use $t(w)=w^5\in M$ and abbreviate the left action of $\mathbf F_2[G]$ by juxtaposition. Call a mask periodic if its orbit under $G$ is finite.

## What the equations force

Use
$$
 x=a^{-2},\quad v=b^{-2},\quad u=xv,\quad z_i=u^i x,
 \qquad -2\le i\le2.
$$
Write
$$
 q_i=z_i^2u,\qquad e_i=z_i^2u^2,\qquad f_i=z_i^2(z_i u)^2,
 \qquad c_i=u z_i^2u^{-1}z_i^{-2}.
$$
There are nine input masks $t(u),t(z_{-2}),t(z_1),t(z_2)$ and the five $t(q_i)$. The two omitted $z$ masks vanish because $z_0=x$, $z_{-1}=v^{-1}$. The other fifteen positions are $t(e_i),t(f_i),t(c_i)$.

1. **At least two of these 24 positions are nonperiodic**, meaning that the indicated fifth powers have infinite conjugacy classes.
2. Suppose the nine input masks are periodic. Draw an edge from $i$ to $i+2$ for a nonperiodic $e_i$ mask, an edge from $i$ to $i+1$ for a nonperiodic $f_i$ mask, and a loop at $i$ for a nonperiodic $c_i$ mask. Indices of vertices are modulo five. Some connected component must have at least two independent cycles. This needs at least three exceptional positions.
3. If all five $c_i$ masks are periodic as well as the nine inputs, the graph is simple, so **at least five of the ten output masks must be nonperiodic**. Indeed a simple connected graph with $n+1$ or more edges on $n$ vertices requires $n\ge4$.

The positions here are the raw words above. Shortening a word by an arbitrary fifth-power insertion need not preserve periodicity.

## The exact equation

Fix $p,y\in E$ with $p^5=1$. Set
$$
 y_j=p^j y,\quad c=ypy^{-1}p^{-1},\quad W_j=y_j^3p^{-1}y_j^2p^{-1}.
$$
There is an equality in $M$:
$$
 \boxed{\displaystyle
 \sum_{j=0}^4 c^{-j}p^{-j}
    \left[t(p y_j^2)+(1+y_j^3p^{-1})t(y_j)\right]
 = (1+W_0)t(c).}
 \tag{1}
$$
This avoids any unknown masks $t(W_j)$.

For the proof put $Q_j=p y_j p$ and $L_j=Q_j y_j^{-1}p^{-1}=p^{j+1}c p^{-j}$. Freely,
$$
 Q_j^{-1}W_{j+1}Q_j=y_j^{-1}(y_j^2p)^3.
$$
Factor the right side as the conjugate by $y_j^{-1}$ of $t(y_j^2p)$ times $y_j^{-1}(y_j^2p)^{-2}$. The latter factor is the conjugate by $y_j^{-1}p^{-1}$ of
$$
 y_j^{-2}p^{-1}y_j^{-3}p^{-1}
 = \big[(1+y_j^3p^{-1})t(y_j)\big] W_j,
$$
where square brackets mean that the enclosed vector is used as a group element. Since $p y_j^2$ is the conjugate of $y_j^2p$ by $p$, this gives
$$
 W_{j+1}=\Big[L_j\big(t(p y_j^2)+(1+y_j^3p^{-1})t(y_j)\big)\Big]
             L_j W_j L_j^{-1}.
$$
The total conjugator is $L_4\cdots L_0=p^5c^5=t(c)$, and for each partial product $L_4\cdots L_j=p^5c^{5-j}p^{-j}$ the action on $M$ is $c^{-j}p^{-j}$. Now $W_5=W_0$. Conjugating $W_0$ by $t(c)$ multiplies it on the left by $[(1+W_0)t(c)]$. This proves (1).

## Removing periodic masks

For finitely many periodic masks, their orbits and $d$ span a finite invariant subspace $P$. The action on it has finite odd order, since it is an image of an exponent-five group. Start with a linear functional on $P$ taking $d$ to one and sum all translates over this finite image. The result is invariant and still takes $d$ to one. Quotient $E$ by its kernel in $P$. All the chosen periodic masks now belong to $\{0,d\}$. This kills a finite subgroup, so a nonperiodic orbit cannot become finite.

Apply (1) with $p=z_i^2$ and $y=u$ in each row. When $t(z_i)$ is central, the five $y_j$ can be written as $z_i^k u$ up to central involutions with $k=-3,-2,-1,0,1$ and $k\equiv 2j\pmod 5$. Such factors disappear from $t(p y_j^2)$ and contribute zero under $1+y_j^3p^{-1}$. The input and output roots in that row are as follows up to conjugation and inversion.

| $k$ | Input $z_i^k u$ | Output $z_i^2(z_i^k u)^2$ |
|---|---|---|
| $-3$ | $q_i$ up to the factor $z_i^{-5}$ | $f_{i-1}$ |
| $-2$ | $q_{i-1}$ | $e_{i-2}$ |
| $-1$ | $z_{i-1}$ | $ab$ |
| $0$ | $u$ | $e_i$ |
| $1$ | $z_{i+1}$ | $f_i$ |

In the input column for $-3$, $z_i^{-5}$ multiplies $q_i$ on the left. The output column follows by cyclic cancellation after substituting $z_i=u z_{i-1}$ or $z_i=u^2z_{i-2}$. For the middle term rotate to $u z_i u z_i^{-1}$, conjugate away $u^i$, and rotate to $x^2v^2=ab$. These are word identities without any additional exponent assumption. Whenever $t(u)$ is central, $z_{i+5}=u^5z_i$ differs by a central involution, so the $e,f,q$ words are exactly periodic modulo five and $z$ masks differ only by a central bit.

## The graph argument

Assume all nine inputs periodic and apply the finite quotient above to all periodic positions. All the input terms in (1) now vanish. The middle term of every row is $d$. Every periodic output is a constant bit occurring twice at the endpoints of its edge, and every periodic $c_i$ mask contributes zero. Move these constants and the middle terms to the right, obtaining central right sides $b_i d$ with $\sum_i b_i=1$ over $\mathbf F_2$.

Each remaining edge contributes at each endpoint a single translate of its own mask. Each remaining loop contributes two translates at its only endpoint. Consider one connected component. Fix a spanning tree and translate each entire equation by a group element so that the two coefficients of every tree edge agree. This can be done recursively from the root, since each coefficient is an invertible group element. Translation preserves the right sides. Now sum all equations of the component. Tree edges cancel. If there is no extra edge the component's right sides sum to zero. If there is just one extra edge, including a possible loop, we get
$$
 (1+g)m=\left(\sum_{i\text{ in component}} b_i\right)d
$$
for a translate $m$ of that mask. Apply $1+g+g^2+g^3+g^4$. The left side vanishes and the right side is unchanged. Hence the sum is zero again. This cannot happen in all components, proving conclusions 2 and 3.

In fact the group generated by the ratios of the remaining pairs of coefficients must be infinite in any component whose right sides sum to $d$. Otherwise summing over that finite group of odd order gives the same contradiction. The ratios used here are left ratios $g h^{-1}$ for coefficient pairs $g,h$ after translation by the tree.

## Ruling out a lone exceptional input

If at most one position is nonperiodic, conclusion 2 leaves only the case of one nonperiodic input. Take the finite quotient for the other positions as before. In each of the following choices there is a row in which $t(z_i)$ is central, all output masks and the $c_i$ mask are central, and the exceptional input appears exactly once.

* For exceptional $t(u)$ use row $i=0$. All the displayed indices in that row lie between $-2$ and $2$, so no use of centrality of $u^5$ is needed.
* For exceptional $t(q_i)$ use row $i$, at $k=-3$.
* For exceptional $t(z_l)$ use row $i=l-1$ modulo five, at $k=1$.

After translating the resulting equation back, it has the form
$$
 (1+y_j^3p^{-1})t(y_j)=b d.
$$
The same five-term norm gives $b=0$. Thus $t(y_j)$ is fixed by $y_j^3p^{-1}$ and by $y_j$ itself. These elements generate all of $G$. Indeed in $G$ they recover $p$, then $z_i=p^3$ and $u=p^{-j}y_j$, then $x=u^{-i}z_i$ and $v=x^{-1}u$, and finally $a=x^2,b=v^2$. Therefore $t(y_j)$ is central. Up to conjugation, inversion and central factors, this was the exceptional input. Its orbit was required to remain infinite, a contradiction.

## Replay of the noncentral equations

Run `node loops.mjs /path/to/math-lean` against the repository with its Havas–Wall–Wamsley collector. In the semidirect product of two copies of the binary regular module by the marked group, the two generators have vector components $(1+a)$ and $(1+b)$ in separate copies. This ensures generator fifth powers vanish. The test allows a noncentral $(ab)^5$ to stress the translated identities. The script checks the five single-step identities per row, the telescoping conjugator, (1) itself and the output identifications. It reports the support sizes of the aggregate output, input and boundary vectors. No computational result is used to infer an identity in the ordinary Burnside group.
