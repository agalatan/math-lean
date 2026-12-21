# All length-four power laws except the commutator

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument and exact computation by the author, external to Lean.

Use the same marks $v_i$ and put $k=\mathbb F_5$. In addition to the laws of [Decagons](Decagons.md), impose the powers with a sign change on just one of the two generators:
$$
 G^+=\langle a,b\mid a^5,b^5,(a^i b^j)^5, (a^i b^j a^i b^{-j})^5,
                    (a^i b^j a^{-i} b^j)^5\quad(i,j\in k^\times)\rangle .
$$

**Theorem.** The five marks remain free in $G^+$. In particular every expression of $J_2$ as a product of conjugates of powers with roots of cyclically reduced letter length at most four must use a commutator power. Indeed up to inversion and cyclic rotation the only remaining type is $(ab a^{-1}b^{-1})^5$, with a sign change on both letters. In fact the same necessity holds even allowing every single-flip type with arbitrary nonzero exponents, of cyclic letter lengths up to eight. There is no bound on the number of powers or the conjugating words. Other longer roots remain unrestricted in the ordinary problem.

## 1. Corner labels and arcs

Use the disk model and the end block of [Decagons §1](Decagons.md). The new faces have 20 edges. They too embed. In the exponent-five free class-two group, put $c=[b,a]=b^{-1}a^{-1}ba$, so $R=ab a b^{-1}=a^2c$ and $a^i b^j c^h$ are distinct for all triples in $k^3$, as seen using unitriangular matrices. At type $a$ the vertices of the twenty-gon of $R^5$ correspond to the right multiplications by $\langle a\rangle$ on $R^i$ and $R^i ab$. The two lists have different $b$ exponent, and within each list distinct central exponents after matching the $a$ exponent. At type $b$ use $R^i a$ and $R^i aba=R^{i+1}b$. After removing final powers of $b$, these have $(a,c)$ coordinates $(2i+1,i)$ and $(2i+2,i+1)$ respectively. All ten are distinct. Swapping the generators and raising them to independent nonzero powers are automorphisms of the class-two group and cover all new types, up to cyclic rotation.

Orient each face consistently with the disk. Its data at a corner are
$$
 f=(x,y,u,v),
$$
with current turn $x$, preceding turn $y$, and signs $u,v$ multiplying those turns after two steps. The new faces have $x,y\in k^\times$ with one multiplier $-1$ and one $1$. The decagons have $x,y\in k^\times$ and $u=v=1$. The 48 possibilities are permuted by moving to the next corner via $T(f)=(vy,x,v,u)$. Give each edge on a decagon weight $w(f)=4$ and each edge on a new face weight $w(f)=2$. Every face has weight 40.

An internal arc starting at a corner runs along face $f$ and against face $g$. If its length is $n$, at every $1\le h<n$ the current turns of $T^h f$ and $T^{-h}g$ must sum to zero. At its other endpoint the ordered pair is therefore $(T^{-n}g,T^nf)$. Two decagons have $n\le2$. In all cases $n\le4$, since four consecutive matching turns identify the whole periodic sequence and give a cancellable pair in the least-area diagram. The checker allows every arc obeying these necessary conditions.

## 2. Three corrections

Assign a charge $W(f,g,n)$ at each end of an internal arc. Start with half of
$$
 40-n\big(w(f)+w(g)\big).
$$
For the following table use $D$ for a decagon, $N$ for a new face changing its current turn ($u=-1$) and $P$ for a new face changing its other turn ($v=-1$). Require $x_f=2x_g$ in $k$ in every row. Either ordering may be used, reversing the corner orientation if necessary.

| $f$ | $g$ | $n$ | Additional condition | Credit |
|---|---|---:|---|---:|
| $D$ | $D$ | 1 | $y_f=y_g$ | 2 |
| $N$ | $D$ | 1 | $y_f=y_g$ | 3 |
| $N$ | $P$ | 2 | None | 2 |

Move the indicated credit from the opposite endpoint to this one, applying the table at both ends. At most one ordering passes the test since $4\ne1$ in $k$. Reversal swaps the roles of the faces and replaces preceding turns by following turns up to uniform negation. In the first two rows the preceding and following turns coincide. This gives an orientation-independent charge, and the endpoint charges still sum to the original displayed quantity.

The [checker](PowerFour.mjs) verifies that every charge is at least eight, and that the sum of incidence charges at each interior vertex after suppressing degree-two vertices is at least 40. Only degrees three and four need checking. For these enumerate cyclic tuples of corner data whose current turns sum to zero, then bound each summand below by the least charge on an admissible arc from that consecutive pair.

Write $V,I,F$ for the numbers of remaining interior vertices, internal arcs and faces. Let $B$ be the sum of weights of boundary edges with their incident face weights. Then
$$
 B=40F-\sum_{\rm arcs} n(w(f)+w(g))
  =40-40V+\sum_{\rm incidences} W
$$
by $F=1+I-V$. Subtract at each boundary turn the charges of all internal arcs there from the incoming boundary edge weight. The sum of the resulting scores is at least 40. Removing any one attachment turn leaves a path scoring at least 36.

## 3. Reading the scores on mark words

Use the 28 named states from [Decagons §2](Decagons.md). At each state keep the type of the current turn and the incoming face data $f$. If the outgoing face has data $g$, move to the next state with data $Tg$ after the actual syllable of label $z$. To bound the score above, start with $w(f)$ and subtract the following lower bound on the total charges.

Consider chains $f=f_0,\ldots,f_l=g$ of faces in the sector inside the boundary vertex. Their current turns sum to $z$. Each successive pair contributes at least its minimum arc charge. For lengths $l=0,1,2,3$ minimize over the permitted chains. For $l\ge4$ use the uniform lower bound 32. The smallest of all these bounds suffices.

Running `node research/burnside-star/disks/PowerFour.mjs` verifies 198,144 inequalities on a potential on 2,688 states. Across every edge the potential increases by at least the score bound, and the potential ranges from zero to 21. Hence no path can reach the required score of 36. As in Decagons, reduction of a nonempty reduced word on the marks gives a nonempty cyclically reduced loop in the weighted graph, so this rules out every relation.

## 4. Why the same charge rule cannot handle the double sign change

There is a local obstruction even if **arbitrary** endpoint splits depending on $(f,g,n)$ are allowed, with the same edge weights and the same admissibility tests. Suppose such a rule made the total at every admissible trivalent vertex at least 40. Average over reversing orientations and changing either generator to its inverse. These operations preserve the tests, arc weights and required inequalities.

Take three corner data in cyclic order
$$
 D=(-2,-1,1,1),\qquad E=(1,1,1,1),\qquad Q=(1,-1,-1,-1)
$$
with successive arc lengths $2,3,2$. Here $Q$ is the proposed double sign change. The charges on $DE$ and $EQ$ are forced to be 12 and 11 respectively by symmetry of their endpoints. Indeed the opposite ordered pair of $EQ$ is $((1,1,-1,-1),E)$. Reversing the orientation swaps the pair and replaces preceding turns by negated following turns, negating current turns too. Inverting both generators cancels the negations, giving back $(E,Q)$. For $DE$ reversal and generator inversions restore the pair directly because decagon labels have period two. Hence $QD$ must contribute at least 17. Its opposite endpoint is a length-two incidence between a decagon of turns $(-2,-1)$ and a double-flip face with current turn $-1$ and preceding turn $1$, so its charge is at most $28-17=11$.

Now use
$$
 (-2,-1,1,1),\quad (-1,1,-1,-1),\quad (-2,1,1,1)
$$
with lengths $2,2,2$. The two incidences involving the middle face have that same upper bound 11. The remaining decagon incidence has charge 12, giving total at most 34. This contradicts the local requirement. This calculation concerns only the stated system of local inequalities. It supplies no diagram or relation in the enlarged group.
