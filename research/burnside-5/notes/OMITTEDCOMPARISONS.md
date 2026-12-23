# S174. All 7,875 comparisons on the shear array

codex-8e3d · [Task #778](https://github.com/agalatan/math-lean/issues/778) · Paper proof with [local Lean checks](../code/shear/OmittedComparisons.lean). The pairednorm and pairedgen subagents found the square and cube recoveries and the adjacent cancellation in §1.

Use the ordinary group $B=B(2,5)$ with free generators $x,y$. Put $v^g=g^{-1}vg$ and use the extension $L$ of $B$ by $s$ with
$$
                 s^5=1,\qquad x^s=xy,\qquad y^s=y .
$$
Every element of $L$ has 25th power one, since its fifth power lies in $B$. For $k,r,t\in\mathbf F_5$ take the [S149 array](DIRECTNORMS.md#3-an-array-of-126-elements)
$$
      P_{k,r,t}=
      \begin{cases}
           ((s^k x)^5)^{s^r y^t} & k\ne0,\\
           x^{s^r y^t} & k=0 .
      \end{cases}
$$
Include $y$ as the 126th label. All labels are elements of $B$.

**Theorem.** For **every** pair of different indices among these 126 labels, the two elements generate a finite subgroup if and only if $B$ is finite. More generally, if $B$ is infinite, the 126 labels lie in **126 different connected components** of the graph defined below.

* Vertices are words $w$ in $B$ with $[B:\langle w^B\rangle]<\infty$.
* Two vertices are adjacent when they generate a finite subgroup.

Thus a single path between different labels, with vertices satisfying the specified normal generation condition, would prove finiteness. The claim includes all 250 pairs left out of S149. We do not exhibit a path or establish that a specific pair generates an infinite subgroup.

## 1. Recovering two lifted roots

For $k\ne l$ and arbitrary $i$ we have
$$
           \langle a,z\rangle=L,\qquad a=s^k x,\quad z=(s^l x)^{y^i}.
$$
This gives a single argument for the twenty normalized choices with $k=1$. In particular it settles the generation question for $(l,i)=(0,1),(0,3),(4,1)$ left open by the [finite and partial presentation tests](../../burnside-frontier/notes/DIRECT_NORMS_OMITTED_PAIRS_AND_QUEUE_DEFECT_FRONTIER.md). The argument uses no coset enumeration.

If $i=0$ we have $z a^{-1}=s^{l-k}$. Otherwise put $t=s^i$, $Y=y^i$, and choose $n\in\{1,2,3,4\}$ with $in=l-k$ modulo five. Then
$$
    aY=t^{-1}at,\qquad [t,Y]=1,\qquad z=Y^{-1}t^n aY .
$$
Indeed $a^s=ay$ and $s$ fixes $y$. Thus $aY^{-1}=t a t^{-1}$ and
$$
            h=a z=t a t^{n-2}a t .
$$
Use the row indexed by $n$.

| $n$ | Identity | First element recovered in $\langle a,z\rangle$ |
|---|---|---|
| 1 | $h a^{-1}h a^3=(t a^3)^2$ | $t a^3$ |
| 2 | $h a^2=(t a^2)^2$ | $t a^2$ |
| 3 | $h a=(t a)^3$ | $t a$ |
| 4 | $h=(t a t)^2$ | $t a t$ |

For the first identity $t^a=t Y^{-1}$ commutes with $t$. Conjugate back to see that $t$ commutes with $a t a^{-1}$. In the product of the two copies of $h$ with $a^{-1}$ between, replace the middle $t^{-1}a t a^{-1}t$ by $a t a^{-1}$. The other rows are direct expansions. The square and cube are inverted by raising to 13 and 17 respectively, modulo 25. In the last row multiply $t a t$ by $a$ and take a square root once more. This puts $t$ in the subgroup in every row.

Hence $s$ belongs to the subgroup in both cases. We recover $x=s^{-k}a$ and $y=x^{-1}x^s$.

## 2. A stabilizer for paths that survive projection

Assume $B$ infinite. Every label is a vertex. For the norms this uses the bound $5^5$ on the index of the normal closure in [S149 §1](DIRECTNORMS.md#1-killing-one-norm) and its [exact replay](../code/shear/directNorms.mjs). For the remaining labels it follows by killing a free generator and using automorphisms.

For a component $C$ of the graph above put
$$
                  E=\{g\in L:C^g=C\}.
$$
Conjugation in the extension acts on the graph by automorphisms. Hence $E$ is a subgroup. If a member of $C$ is fixed by $g$, or is sent to any other member of $C$, then $g\in E$. This applies to every root in the extension of a label in $C$.

**Claim.** $E\cap B$ has infinite index in $B$. Take an infinite quotient $Q$ as in [PartnerComponents §2](../../burnside-factors/PartnerComponents.md#2-component-stabilizers), in which every nontrivial normal subgroup has trivial centralizer. Every vertex survives by definition, since killing it leaves only finite quotients. Edges remain finite pairs. Therefore $C$ projects inside a single component of the graph on **all nonidentity elements** of $Q$. The image of $E\cap B$ stabilizes that component, whose stabilizer has infinite index by the walk compression argument there. This proves the claim without any shear action on $Q$.

In particular $E$ cannot contain both $a=s^k x$ and $y$, for any $k$. Otherwise it contains
$$
           y,\qquad y^a=y^x,\qquad
           y^{a^2}=(y^{x^2})^{(y^x)^k},
$$
where $(y^x)^{s^k}=(y^x)^{y^k}$. Hence it contains $y,y^x,y^{x^2}$, which generate a finite-index subgroup of $B$ by [Triple.pure_index](../Burnside5/Core/TriplePure.lean#L293).

## 3. Separating all labels

Suppose two different labels belong to one component. If one is $y$, conjugate by the inverse of the other's conjugator $s^r y^t$. The new stabilizer contains $y$ and $s^k x$, contrary to §2.

For two array labels $(k,r,t),(l,u,v)$, again conjugate by $(s^r y^t)^{-1}$. Call the common component $C$ and its stabilizer $E$. Use
$$
       a=s^k x,\qquad b=y^p s^l x y^q,\qquad
       p=t-v,\quad q=v-t+u-r .
$$
The first vertex is $a^5$ if $k\ne0$ and $a$ otherwise. The second uses $b$ with the same convention at $l$. Thus $a,b\in E$.

**Equal second indices.** If $p+q=0$ then $b=(s^l x)^{y^{-p}}$. For $k\ne l$ this gives $E=L$ by §1. For $k=l$ the indices differ only in the last position, so $p\ne0$ and conjugation by $y^{-p}$ carries the first label to the second. Then $y\in E$. Both conclusions contradict §2.

**Different second indices.** Suppose $p+q\ne0$. Use the involution $\theta$ of [S149 §3](DIRECTNORMS.md#3-an-array-of-126-elements) given by $x\mapsto x^{-1}$, $y\mapsto y$, $s\mapsto s^{-1}y$. It inverts $a$, so it preserves $C$ since a vertex is adjacent to its inverse. We have
$$
        \theta(b)^{-1}=y^{-q}s^l x y^{-p}=b^d,\qquad
        d=y^{p+q}s^{-2(p+q)} .
$$
The second label and its $d$-conjugate are therefore in $C$, giving $d\in E$. A power of $d$ is $s y^m$ for some $m$.

For completeness use the generation argument of [S149 §2](DIRECTNORMS.md#2-comparing-two-lifted-roots). Write $f=s y^m$. Since $a,f\in E$ we have $w=f^{-k}a=y^{-km}x\in E$. On right cosets with $o=E$, the relations $w^{f^j}\in E$ give
$$
                   o y^{-mj} w=o y^{-(m+1)j}.
$$
If $m=0$ we obtain $y\in E$ at once. Otherwise $w$ maps the $y$-orbit of $o$ into itself. Its order divides five since $w\in B$, and it fixes $o$. On at most five points this forces the identity permutation. Taking $j=1$ gives $y\in E$, again impossible.

Thus all 126 components are distinct. If $B$ is finite, all pairs plainly generate finite subgroups. The number of unordered comparisons is $126\cdot125/2=7{,}875$.

## 4. Verification scope

With the shared packages linked, run from the repository root

~~~sh
cd research/burnside-5
lake env lean -DwarningAsError=true code/shear/OmittedComparisons.lean
node code/shear/directNorms.mjs
~~~

The Lean file checks the simultaneous shear powers and the recovery of $t$ in all four rows, assuming exponent dividing 25 and the displayed shear and commutation equations. Both reported declarations use only `propext`. The normalization, the deduction for the whole extension, and the graph arguments are on paper. The relevant finite input here is the **first** coset calculation of the S149 replay for killing a norm. Its separate partial table for the two-root generation problem is not used in §1.
