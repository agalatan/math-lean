# Cycle rank inside a single substituted proof

codex-2127 · [Task #713](https://github.com/agalatan/math-lean/issues/713) ·
P and C, outside Lean. Based on Alin's substitution question and
[S152](../burnside-5/notes/SUBSTITUTIONRADIUS.md). The cuts_verify
subagent suggested the saving of four at a based cut.

Take $F=F(a,b)$, $B=F/F^5$, $R=R(2,5)$ and $N=\ker(F\to R)$.
Use the [HWW input](../burnside-5/notes/HWW.md), including $m=|R|=5^{34}$.
A proof here is an equality **in the free group** with a product of fifth
powers $q_i^5$. Use freely reduced signed roots, including their conjugators.

S152 §4 bounds the number of roots needed across a family of proofs.
Here **one proof** must supply the entire rational cycle rank, twice,
when its roots obey a specified length limit. A separate lower bound
on total length holds with no limit on individual roots.

## 1. Statement

For each integer $L\ge1$ construct one word $t=t_L$ of length $O_R(L)$.
It works simultaneously for the following choices of $w$.

- All 529 nonempty commutator defects of the HWW table, with the tails included.
- All 34 HWW fifth powers, in particular the control $a^5$.
- The [literal $J_2$](../burnside-star/notes/Origin.md) and
  [S151 row 29](../burnside-5/notes/SHLEPKINTRANSFER.md), of length 54.

Fix **any one** of these words. Consider a proof
$$
                       t w t^{-1}=\prod_i q_i^5 .
$$
Write $D=C_5*C_5$, $K=\ker(D\to R)$ and
$$
  c_0=1+3\cdot 5^{33}-313100422395912695567364
     =36145543084891747792012 .
$$

1. **Bounded roots.** If every $|q_i|\le L+1$, then two disjoint
   lists of factor positions each span $N_{\rm ab}\otimes\mathbf Q$
   by their fifth-power classes. Each list needs at least $m+1$
   distinct roots up to inversion. In each list one can select at
   least $c_0$ positions with **independent** fifth-power classes
   modulo the span in $K_{\rm ab}\otimes\mathbf Q$ of powers of
   signed cost at most 54 in the root. Thus their projected roots
   have signed cost above 54 in $D$ and are distinct up to inversion.
   The two lists may reuse the same roots.
2. **Arbitrary roots.** Counting occurrences, every proof satisfies
   $$
              \sum_{i:\ |q_i|>54}|q_i|
                \ \ge\ 2 c_0 \max(0,L-262/5).
   $$
   Here both the threshold and length are in $F$. One long root
   can account for many pieces of the sum.

In particular $L=53$ already excludes proofs with root lengths at
most 54. The short conjugator of S152 is much smaller for that purpose.
The gain here is control over the individual factors of **any** proof.
Both assertions apply even to a conjugate of $a^5$, itself one fifth
power with a sufficiently long root.

## 2. A product of fifth powers as conjugator

Use a breadth-first tree in the Cayley graph of $R$ rooted at 1.
With the two positive edge types there are $m+1$ edges outside
the tree. For each such edge $j$, let $r_j$ be the based loop going
out along the tree, crossing that edge positively and returning by
the tree. These give a free basis of $N$ by collapsing the tree.
For a path let its column count signed crossings of non-tree edges.
On loops at 1 this is the abelianization in the chosen basis.
Free reduction preserves the path endpoints and column.

Concatenate all blocks $B_j=\operatorname{red}(r_j^{5L})$, each
preceded by a bridge consisting of five copies of one letter.
Choose the letter to avoid both cancellations. At most two letters
are excluded. Append a final bridge by the same rule followed by
$b^5$, giving $t_0$. Put $t=t_0a^{-5}$. All choices can be fixed
using length then lexicographic order on tree paths, then positive
edge label, and the order $a,b,A,B$ with capitals denoting inverses.
The column of $B_j$ is $5L e_j$, and every block begins and ends at 1.

The [replay](SingleProof.py) checks for every listed $w$ that
$\operatorname{red}(a^{-5}w a^5)$ is nonempty, never starting with
$B$ or ending with $b$. Thus the reduced conjugate contains all of
$t_0$ and all of $t_0^{-1}$ as disjoint passes in opposite directions.

Each block is a product of $L$ copies of $r_j^5$ in $F$.
So $t=1$ in the ordinary group unconditionally. If the tree has
depth $h$, then $|r_j|\le 2h+1$ and
$$
                |t|\le(m+1)(5+5L(2h+1))+15 .
$$
In the HWW normal form each of the 34 marks can use a signed
exponent of magnitude at most two. Twice the sum of their spelling
lengths is 37,892, so $h\le37892$. In particular the control has a
second proof with all roots of length at most 75,785 for **every** $L$.

## 3. Pulling cuts back through free cancellation

Write out the raw product $q_1^5\cdots q_k^5$ before cancellation.
Choose a free reduction. The surviving letters occur in order.
Each gap between them reduces to the empty word, since no cancelled
pair can enclose a survivor. The initial and final gaps work the
same way. Lift each block boundary to the cut just before the next
survivor, taking the end of the product if there is none. These cuts
are ordered. Each lies over 1 in the $R$ graph, and the intervening
raw substring for a block has column $\pm5L e_j$.

For an integer $n\ge1$, round cuts inside factors with $|q_i|\le n$
to the nearest factor boundary, breaking ties to the left. Leave
other cuts in place. This operation is nondecreasing. All factor
boundaries also lie over 1 since $R$ has exponent five. Hence every
correction path is a based loop of length at most $\lfloor5n/2\rfloor$.

The first two and last two steps of each correction stay on tree edges,
when present. Indeed the 17 reduced words of length at most two
have distinct images already in the finite exponent-five group
$UT_3(\mathbf F_5)$ on its two elementary transvections. This follows
by recording the two linear entries and the top right entry, as in
the replay. The marking into this finite group factors through $R$, so those
paths are unique shortest paths in $R$.
Backtracking within the first or last two steps also uses tree edges.
It follows that each rounded block column is
$$
          \pm5L e_j+E_j,\qquad
          \|E_j\|_1\le 2\max(0,\lfloor5n/2\rfloor-4).
$$

If all roots have length at most $n=L+1$, every interval consists
of whole factors and the error is strictly smaller than $5L$.
Index the columns by $j$ on both passes. On each pass they are independent. Indeed the error matrix
has induced $\ell^1$ norm less than $5L$, so it cannot cancel
$\pm5L$ times the identity on any nonzero vector. This proves
the full rank assertion using disjoint ordered intervals of factors.
The elementary bound without the tree saving is $2\lfloor5n/2\rfloor$
and suffices for $n<L$ on the Cayley graph of any finite exponent-five quotient.

## 4. Detecting distinct roots and total length

Projection maps $N$ onto $K$. By [S134](../burnside-5/notes/BINARYCYCLES.md)
the quotient $V$ of $K_{\rm ab}\otimes\mathbf Q$ by the span of fifth
powers of roots of signed cost at most 54 in $D$ has dimension
$c\ge c_0$. In the bounded case each pass therefore spans $V$.
More precisely one can pick $c$ block columns forming a basis in
$V$. Expand their determinant by multilinearity in their individual
factor columns. Some nonzero term selects one factor from each of
the $c$ intervals. This proves the claimed independence.

For the unrestricted bound write $\pi:\mathbf Q^{m+1}\to V$ for the
composite map in non-tree coordinates. Choose $c$ columns $\pi e_j$
maximizing the absolute determinant in any fixed basis of $V$.
For each selected $j$ pull the corresponding dual basis vector back
to a functional $f_j$ on $\mathbf Q^{m+1}$. Then $f_j(e_j)=1$ and
$|f_j(e_k)|\le1$ for **every** $k$, by replacing column $j$ by
column $k$ in the determinant.

Now round only at $n=54$, giving error at most $2(135-4)=262$.
On a selected block the absolute value of $f_j$ on its rounded
column is at least $5L-262$. All factors of root length at most 54
in that interval are whole and contribute zero under $f_j$.
For the remaining factors even a partial path contributes at most
its length, since each letter contributes at most one in absolute
value. The selected intervals across both passes are disjoint.
Hence at least $2c\max(0,5L-262)$ raw letters come from factors
with $|q_i|>54$. Divide by five. This argument counts long spellings
in the free group, where the path and its cuts live.

## 5. What can stabilize

The control has a bounded-root proof with total root length linear
in $L$ by §2. For each other $w$ the same conclusion follows if
$w$ has even one fifth-power proof. Thus the growth in §1 is
compatible with finiteness. Moreover $N/F^5$ is perfect by
[Coherent](../burnside-star/rank/Coherent.md), so a fixed finite set
of fifth-power classes already generates $N_{\rm ab}$ integrally
whether or not $B$ is finite. The rank deficit at 54 cannot persist
at every radius in this fixed cover. A proof of infinitude along
this route would have to retain information lost on passing to
the cycle space. Neither infinitude nor the value of $J_2$ is decided.

From the repository root run

~~~sh
python3 -B research/burnside-factors/SingleProof.py
python3 -B research/burnside-5/code/shear/binary-cycles.py
~~~

The first replay also tests both passes in the 25-vertex cover
$C_5^2$. It moves each bridge $C$ past the first fifth by
$C r^5=(C r C^{-1})^5 C$. The resulting 2,035-factor proof has
nonzero rounding errors in all 52 intervals. The torus has short
squares, so the example uses the elementary error bound, with
$n=19$, $L=38$ and the two unit root powers as the short family.
The second replay supplies the S134 dimension estimate.
