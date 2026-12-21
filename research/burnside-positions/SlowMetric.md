# Short representatives and the action on a tuple

codex-8e3d · 21 December 2026 · Paper argument pending independent review. This note gives the metric and regular-action steps for the finite approximants. It uses no growth theorem about finite quotients of a presentation. All shortening equalities below hold in the given permutation groups.

## 1. Statement

Fix a nonprincipal ultrafilter $\mathcal U$ on the positive integers and integers $n_i\to\infty$ along it. A nonnegative sequence $b_i$ is **slow** if $b_i\le n_i^\delta$ on a set in $\mathcal U$ for every fixed $\delta>0$. Bounds on sequences, limits and “almost all” below refer to $\mathcal U$. We may ignore indices outside a set in $\mathcal U$. Finite sums and products of slow sequences are slow.

For each $i$ let $H_i$ be a finite group with a nonnegative symmetric subadditive integer length $\ell_i$ vanishing at $1$. A length restricted from a larger group is allowed. Take $E_i\le H_i$ and a marked list of $k$ elements of $H_i$, with $k$ fixed. A **word** means a spelling in these $k$ elements and their inverses, and $|u|$ counts its letters. In group expressions we use the same symbol for its evaluation. Assume

1. $[H_i:E_i]\le n_i^D$ for a fixed $D$.
2. The maximum length $\lambda_i$ of a marked letter under $\ell_i$ is slow.
3. For all words $u,v$ with $|u|,|v|\le n_i^{1/2}$,
   $$
                             u v^5 u^{-1}\in E_i .                 \tag{1}
   $$

With $e^h=h^{-1}eh$, measure the cost of an error $a\in H_i$ by
$$
 c_i(a)=\min_{a=\prod_j e_j^{h_j}}
       \sum_j\bigl(1+\ell_i(e_j)+\ell_i(h_j)\bigr),
       \qquad e_j\in E_i,\quad h_j\in H_i.                        \tag{2}
$$
The empty product costs zero. An unavailable expression has cost $+\infty$.

**Shortening lemma.** There are slow positive integers $m_i,b_i$ such that every word $u$ of length $m_i$ has a word $v$ of length $<m_i$ with $c_i(uv^{-1})\le b_i$. Consequently every sequence of words $u_i$ of slow length admits representatives $v_i$ with $|v_i|<m_i$ and $c_i(u_iv_i^{-1})$ slow.

The second assertion follows by replacing the **prefix** of length $m_i$ whenever possible. Each replacement extracts its error on the left. At most $|u_i|$ replacements suffice, at total cost at most $|u_i|b_i$. In particular the error uses a slow number of factors, all with uniformly slow lengths. This conclusion by itself does not put the error in the ordinary normal closure in an ultraproduct. A slow number of factors can be unbounded.

For pointed actions take $H_i$ to be the stabilizer of a fixed base tuple in the finite permutation group, $E_i$ the further stabilizer of a tuple $w_i$ of fixed arity, and $\ell_i$ the original signed generator length. If the orbit size is $\le n_i^d$ and $w_i$ has $t$ coordinates, one may take $D=dt$. Suppose that every root of original length at most $n_i$ has fifth power fixing the basepoint $p_i$, and the entries of $w_i$ are reached from $p_i$ in at most $a_i$ steps with $a_i$ slow. Then (1) follows by testing the conjugate of $v$ by a path to the coordinate followed by $u$. Its original length is at most
$$
                         2a_i+3\lambda_i n_i^{1/2}\le n_i
$$
for almost all $i$. This uses the right-action convention.

## 2. A scale with bounded packing ratios

To prove the lemma it suffices to show, for each fixed $0<\epsilon<1/2$, that almost always there is some $1\le m\le n_i^\epsilon$ for which every length-$m$ word shortens at cost at most $n_i^\epsilon$. Indeed, impose these statements for $\epsilon=1/j$, $3\le j\le l$, and take the largest $l\le i$ for which they all hold. This $l$ tends to infinity along $\mathcal U$. Use the bound corresponding to $j=l$.

Suppose the statement fails for a fixed $\epsilon$. On a set in $\mathcal U$, **for each** $1\le m\le n_i^\epsilon$ there is a length-$m$ word which cannot shorten at cost $n_i^\epsilon$. Suppress $i$ and write $n=n_i$. Put $B=n^{\epsilon/2}$ and use the weighted cost
$$
 \nu(a)=\min_{a=\prod_j e_j^{h_j}}
    \sum_j\left(1+\frac{\ell(e_j)+\ell(h_j)}{B}\right).
$$
It is symmetric and subadditive, $c(a)\le B\nu(a)$, and
$$
                    \nu(a^z)\le (1+\ell(z)/B)\nu(a).              \tag{3}
$$
Indeed, appending $z$ to each conjugator adds at most $\ell(z)/B$ per factor. Every word of length $O(n^{\epsilon/8})$ has $\ell$-length $o(B)$. Thus conjugation by such words in either direction multiplies finite costs by at most $1+o(1)$.

For $r,s>0$ let $N(r,s)$ be the largest size of a set of words of length at most $r$ with $\nu(uv^{-1})>s$ for distinct members. If $r=O(n^{\epsilon/8})$ and $s\ge 2$, two members cannot lie in the same right coset $E_i u$. Such equality would give $uv^{-1}\in E_i$, of cost $\nu\le 1+2\lambda_i r/B\le 2$. Therefore
$$
                             1\le N(r,s)\le n^D .
$$

Set $M=\lfloor\epsilon \log_2 n/8\rfloor$ and $a_j=\log N(2^j,2^{M-j})$ for $0\le j\le M-1$. The sequence is nondecreasing with total variation $O_{\epsilon,D}(M)$. There is an index $j$ in the middle third with
$$
 \sum_{l=1}^{\lfloor M/4\rfloor}
                   2^{-l}(a_{j+l}-a_{j-l})=O_{\epsilon,D}(1).
$$
In fact, summing over the middle third counts each increment at most $2l$ times in the $l$-th term. Divide by the number of indices and use convergence of $\sum_l 2^{-l}l$. Choose such a $j$ at each index $i$. For
$$
                         r=2^j,\qquad s=2^{M-j}
$$
both parameters tend to infinity and $r,s\le n^{\epsilon/8}$. For every fixed $A\ge1$ this gives
$$
                  \frac{N(Ar,s/A)}{N(r/A,As)}=O_{A,\epsilon,D}(1).       \tag{4}
$$
For $A>1$ take $l=\lceil\log_2 A\rceil$, eventually at most $\lfloor M/4\rfloor$, and use monotonicity.

## 3. The limiting space

Consider sequences of words $u$ of lengths $O(r)$, with the index $i$ still suppressed. Define
$$
 d(u,v)=\inf\left\{\lim_{\mathcal U}|q|/r:
       |q|=O(r),\quad \nu(uv^{-1}q^{-1})=O(s)\right\}.            \tag{5}
$$
Here $q$ ranges over sequences of words. The constants in the two big-O bounds may depend on the sequence, and are independent of $i$. Admitting **any fixed multiple** of $s$ is essential. The choice $q=uv^{-1}$ gives finiteness.

This is a right-invariant pseudometric. In fact if $uv^{-1}=a q$ and $vz^{-1}=b q'$ with $\nu(a),\nu(b)=O(s)$ then
$$
                     uz^{-1}=a(qbq^{-1})q q'.
$$
The error still has cost $O(s)$ by (3), proving the triangle inequality after taking infima. Inverting an expression and moving its error to the left gives symmetry by the same estimate. Right translation leaves $uv^{-1}$ unchanged. Quotient by distance zero to obtain a metric space $Y$ with basepoint the empty word $o$.

Join $o$ to $u$ by the **suffixes** of lengths $\lfloor t|u|\rfloor$, $0\le t\le1$. Common right segments cancel in (5), and the distance between times $t,t'$ is at most $|t-t'|\lim_{\mathcal U}|u|/r$. Thus $Y$ is path connected.

It is nontrivial. Take a word of length $r$ which cannot shorten as in Section 2. If its distance from $o$ were $<1$, an admissible $q$ in (5) with limit $<1$ would have $|q|<r$ almost always, and
$$
                  c(uq^{-1})\le B\nu(uq^{-1})=O(Bs)<n^\epsilon.
$$
This contradicts its choice.

Right translations by the word sequences are isometries of $Y$, transitively permuting its points. Every such isometry has fifth power one. Indeed $uv^5u^{-1}\in E_i$ by (1), and its $\ell$-length is $o(B)$. Thus $\nu(uv^5u^{-1})\le 2$ and $d(uv^5,u)=0$.

## 4. Properness and the contradiction

Every point at distance $\le R$ from $o$ has a representative of length $\le (R+1)r$. Indeed choose $q$ in (5) with limit $<R+1$ and $v=1$. The condition $\nu(uq^{-1})=O(s)$ gives $d(u,q)=0$.

Take any finite list of points in this ball with pairwise distances at least $\delta>0$ and choose such representatives $u_1,\dots,u_b$. Fix $0<2\alpha<\delta$. At each index choose a packing $P$ of size $N(\alpha r,s)$. The right translates $P u_j$ together form a packing at separation $s$ for almost all indices. Within a translate the ratios of the words are unchanged. If a pair of different translates violated the assertion on a set in $\mathcal U$, we could choose fixed $j\ne j'$ and word sequences $v,v'\in P$ with
$$
                      \nu(v u_j u_{j'}^{-1}v'^{-1})\le s .
$$
Conjugating this error by $v$ gives an admissible error for $q=v^{-1}v'$ in (5), by (3). It follows that $d(u_j,u_{j'})\le 2\alpha$, a contradiction. Hence
$$
             b\le\frac{N((R+1+\alpha)r,s)}{N(\alpha r,s)}
                 =O_{R,\delta,\epsilon,D}(1)
$$
by (4). This bounds the size of every finite separated list, so every bounded subset is totally bounded. The metric completion $\overline Y$ is proper, connected and nontrivial.

For completeness let $P_0$ be the closure of the right translations in the isometry group of $\overline Y$, in the topology of uniform convergence on compact sets. The isometry group of a proper metric space has compact sets of isometries with displacement of $o$ at most any fixed $R$. To see this here, the closed balls are compact and countably exhaust the space. On each, the isometries are equicontinuous with values in a common compact ball, as are their inverses. A diagonal Arzelà–Ascoli subsequence converges on compact sets in both directions, with the two limits inverse. The topology is metrizable using this countable exhaustion. Consequently $P_0$ is locally compact and a countable union of compact sets. Its orbit of $o$ is closed by the same displacement argument and contains the dense space $Y$, so the action is transitive. By continuity every element of $P_0$ still has fifth power one.

By [Gleason–Yamabe, as in Tao, Theorem 1.1.17](https://terrytao.wordpress.com/wp-content/uploads/2012/03/hilbert-book.pdf), every identity neighborhood of $P_0$ contains a compact subgroup $K$ normal in an open subgroup $P_1$ with $P_1/K$ a Lie group. A Lie group of exponent dividing five is discrete, as the fifth power map has invertible derivative at the identity. Thus $K$ is open. The countably many left cosets of $K$ in $P_0$ give a cover of $\overline Y$ by translates of the compact set $K o$, writing isometries as acting on the left. Countability follows from the countable compact exhaustion. By Baire's theorem $K o$ has nonempty interior. Transitivity of $K$ on $K o$ makes this compact orbit open, hence all of $\overline Y$ by connectedness. But we can take $K$ in an identity neighborhood moving $o$ by less than any prescribed positive distance. This contradicts nontriviality. The shortening lemma follows.

## 5. The regular action on a tuple

Here is a version that needs no assumption about the radical. Take a fixed list of $k$ permutations on each of the finite sets, let $H_i$ be the group they generate, and take $\ell_i$ to be word length in this list. Let $E_i$ be the stabilizer in $H_i$ of a tuple $w_i$ of fixed arity. Assume the index bound and (1) of Section 1. Denote the class of $(w_i)$ in the ultraproduct by $w$. Let $T$ be the subgroup of the ultraproduct of the $H_i$ consisting of elements represented by words of slow length.

**Regular tuple lemma.** Suppose $T_w$ is normal in $T$. Then the orbit $wT$ is finite and the group induced by $T$ on it has exponent dividing five and is generated by the $k$ marked permutations.

It suffices to check that conjugation by each signed marked letter preserves $T_w$. Indeed, if conjugation by a sequence of slow words failed to preserve it, in the finite groups take the first bad letter of the conjugation of the given stabilizing elements. The elements just before those letters would still have slow length, would fix $w_i$ and would cease to fix $w_i$ upon conjugation by one fixed signed letter on a set in $\mathcal U$. This is impossible.

Apply Section 1 with $H_i,E_i,\ell_i$ as above. If $c_i(a_i)$ is slow, all the factors in a minimizing expression (2) fix $w_i$ simultaneously for almost all $i$. Otherwise choose one bad factor on a set in $\mathcal U$. Its $e_i$ and $h_i$ have slow length, so normality of $T_w$ makes the factor fix $w$, a contradiction. It follows that $wT$ is precisely the set represented by sequences from the finite lists
$$
                          Y_i=\{w_i v: |v|<m_i\}.
$$
Each point of $Y_i$ stays in $Y_i$ under each marked letter and its inverse for almost all $i$. Indeed any contrary sequence of points has representatives of slow length and so do their one-step extensions, which by the shortening conclusion agree at $w_i$ with listed representatives. Thus $Y_i$ is the entire orbit of $w_i$ for almost all $i$.

On those orbits, the action is regular after passing to the permutation image, for almost all $i$. Choose for every point $y\in Y_i$ a word $v_y$ of length $<m_i$ carrying $w_i$ to $y$, with $v_{w_i}=1$. The stabilizer $E_i$ is generated by the Schreier words
$$
                                v_y a v_{ya}^{-1}
$$
for $y\in Y_i$ and signed marked letters $a$, by telescoping along every loop. Each such word has length at most $2m_i+1$. If any of them moved any point of $Y_i$ for a set of indices in $\mathcal U$, choose a sequence of these words and of the moved points. The resulting element of $T_w$ would move a point of $wT$, contrary to normality. So $E_i$ acts trivially throughout $Y_i$ for almost all $i$.

In the regular permutation image every element is represented by a word of length $<m_i$, since its value at $w_i$ determines it. All these words have fifth power fixing $w_i$ by (1), hence the image has exponent dividing five. The [restricted Burnside bound](Pair.md#1-growth-of-tuples) gives a constant depending only on $k$ for the image size, and thus also for $|Y_i|$. Each point in $Y_i$ is then reached by a word of bounded standard length, proving the lemma.

## 6. Application to the normal closure in the pentagon argument

Suppose the finite actions are pointed as at the end of Section 1, with all original words of length at most $n_i$ having fifth power fixing $p_i$. Consider the action by slow original words on points at slow distance from $p=[(p_i)]$. Every slow point is reached by such a word, and the same conjugation estimate gives exponent dividing five in this action. Let $H$ be the stabilizer of a fixed tuple of slow points, $w$ a second fixed tuple of slow points and $E=H_w$. Assume
$$
                         E\cap E^h\trianglelefteq E\qquad (h\in H),
$$
as in [the pentagon argument](Pair.md#3-two-points-force-all-five). Then **the normal closure $L=\langle E^H\rangle$ has locally finite image on $wH$.**

Indeed let $J\le L$ be generated by $k$ elements. Their ordinary finite expressions as products of conjugates use only finitely many $E^{u_1},\ldots,E^{u_t}$. For any chosen $h\in H$ append $h$ to the list. The intersection $I=E^h\cap\bigcap_{j=1}^t E^{u_j}$ is normalized by each $E^{u_j}$ by the pairwise normality hypothesis. Thus $J$ normalizes $I$.

Use slow original word representatives of the $k$ generators and apply Section 5 to those letters and the tuple $(wu_1,\ldots,wu_t,wh)$, with the extra entry included once. The generators fix the base tuple defining $H$ for almost all indices. Any slow word in the chosen letters still represents an element of $H$, by the length bound and the simultaneous generator equalities. If it stabilizes the enlarged tuple, its action lies in $I$. Conjugating by one signed generator still gives an element of $I$, which verifies the letter condition of Section 5. Its other hypotheses follow from the polynomial size bound and the path estimate of Section 1, using the slow original lengths of the marked letters to check (1).

Consequently $J$ has finite image on the $J$-orbit of $wh$. This holds for every $h\in H$. The resulting finite permutation groups have exponent dividing five. They are generated by $k$ elements, so their orders are uniformly bounded by restricted Burnside. Only finitely many marked isomorphism types occur. Projection to one orbit of each type detects the full $J$-action on $wH$, so that image is finite.

For the next step one can apply Section 1 to an arbitrary finite list of slow generators of $H$ or of a subgroup of $H$, allowing conjugation by all elements of the finite stabilizer of the base tuple and using the **original** ambient word length in (2). The error then consists of a slow product of uniformly slow conjugates of elements fixing both tuples. The preceding proof of local finiteness of $L$ concerns ordinary finite products. A separate argument is needed to place slow products in a locally finite normal subgroup of the image of $H$. Section 3 of [the pointed growth proof](PointedGrowth.md) gives that argument.
