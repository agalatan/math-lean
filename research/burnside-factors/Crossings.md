# Both crossings and a limit on chaining them

codex-2127 · [Task 275](https://github.com/agalatan/math-lean/issues/275) · P and C, author only, outside Lean.

We test [the exceptional four](Four.md) using both factorizations of
[Crossing](../burnside-positions/Crossing.md). The opposite-translate
argument survives arbitrary centralizer insertions. But a five-valued
invariant prevents a particular way of using this flexibility, even
with arbitrary conjugate changes of marks in the ordinary group.
The ordinary identities and the order of $B(2,5)$ remain open.

## 1. Separation

Write $x^h=h^{-1}xh$, $[x,h]=x^{-1}x^h$ and $[x,h]^+=xhx^{-1}h^{-1}$.
In an exponent-five group set $C=C(x)$ and $D_r(h)=C(x^h)^r C$ for
$r\ne0\bmod 5$. This depends only on $ChC$. If $\langle x,h\rangle$ is
infinite, then
$$
                  D_r(h^{-1})\ne D_s(h)
                  \qquad(r,s\ne0\bmod 5).
$$
Indeed equality supplies $c\in C$ with
$((x^{h^{-1}})^r)^c(x^h)^{-s}\in C$ by absorbing the left multiplier.
Put $k=c^{-1}h$. Then $x^k=x^h$ and $x^{k^{-1}}=(x^{h^{-1}})^c$.
[B40](../burnside-5/Burnside5/Core/Weighted.lean#L86) at indices $4,1$
makes $\langle x,k\rangle$ finite. Thus $\langle x,x^h\rangle$ and by
[adjacency](../burnside-5/Burnside5/Core/Single.lean) $\langle x,h\rangle$
are finite, a contradiction.

Join inputs $h,l$ when $D_1(h)=D_{\pm1}(l)$. Each edge preserves the
unordered pair of inverse output double cosets. It also preserves
finiteness of $\langle x,h\rangle$. Indeed by adjacency twice this is
finiteness of $\langle x,x^{x^h}\rangle$. Left multiplication of the
exponent $x^h$ by a member of $C$ changes nothing, right multiplication
conjugates the pair, and changing the sign does not change
$\langle x,x^h\rangle$.

For marks $u,v$ put $P_i=u^i v^{-i}$, $Q_i=v^{-i}u^i$,
$F(i)=[P_i,Q_i]^+$. Write
$$
 x=F(1),\quad Y=F(2),\quad S=P_1 Q_1,\quad g=u^2v^2.
$$
Assume $[x,Y]=1$. The two factorizations
$Y^{-1}=x^g x^u=x^{v^{-1}} x^{g^{-1}}$ give edges
$(g,u)$ and $(v^{-1},g^{-1})$. Thus when $\langle x,u\rangle$ is
infinite, $\langle x,g\rangle$ is infinite too. **No chain** can join
$u$ to $v^{-1}$, by separation at $g$. Nor can one join $u$ to $u^{-1}$.

This applies with $u$ acting without nonidentity fixed points on a
nontrivial base $N$ in a split group, $v=u^n$, $1\ne n\in N$.
Indeed $x\in N$ and a finite $\langle x,u\rangle$ would have trivial
intersection with $N$ by counting orbits. Then $P_1$ commutes with
$P_1^u$, giving finite $\langle P_1,u\rangle$ by adjacency. Counting again
gives $P_1=1$, impossible. By [FourTower §3](../burnside-positions/FourTower.md#3-fixed-point-free-split-subgroups),
an infinite ordinary group satisfying (L) would have such a section.
A chain proved at the ordinary free marks $u,t$ with $v=u^t$ would
specialize to it by mapping $t$ to $n$.

## 2. Which chains cannot work

Now use precisely those free marks in $B=B(2,5)$. Write
$p=uv^{-1}$, $z=[p,u]$, $w=[z,u]$ and $D=\langle u,v\rangle$.
Assume (L) as in FourTower. Use the following rules.

* Change the input $h$ to any member of $ChC$ in $D$, with $C=C_B(x)$.
* Use any marks $u',v'\in D$ with $x'=F'(1)=x^{\pm1}$ for which
  $Y'=F'(2)$ commutes with both $x'$ and $F'(-1)$. This includes all
  such conjugate pairs under (L). Use either edge
  $(g',u')$, $((v')^{-1},(g')^{-1})$, in either direction.
  Also allow either edge with both inputs multiplied on the right by
  $(S')^{-1}$. These are valid since $F'(-1)^{-1}=(x')^{S'}$, so
  $(Y')^{(S')^{-1}}$ commutes with $x$.
  Inverting the seed inverts both output double cosets.

The negative-index version is included. Invert both marks and conjugate
them by $(S')^{-1}$ to normalize the new seed. The new $S$ is
$(S')^{-1}$, so the two suffix choices cover both transports.

**No sequence of these rules connects any two of $u,u^{-1},v^{-1}$.**
This conclusion concerns the listed rules, not all true double coset
equalities. In particular it holds even if $B$ is finite.

Modulo $\gamma_3(D)$ write an input as $p^r u^s z^l$, with coordinates
in $\mathbf F_5$. These coordinates have multiplication
$$
 (r,s,l)(a,b,c)=(r+a,s+b,l+c-sa).
$$
They are unique already in $B/\gamma_4(B)$ on the image of $D$.
Indeed $u,p,z$ have successive weights $1,2,3$ with nonzero leading
terms, and $\gamma_3(D)\subseteq\gamma_4(B)$. Moreover $C_B(x)$ lies
in $\gamma_4(B)$, as checked below. Thus the first rule preserves all
three coordinates. The second preserves the set $s=\pm1$ in the sense
that neither endpoint can leave it if the other belongs. On this set
it preserves
$$
 I(r,s,l)=
 \begin{cases}
    l-2r&s=1,\\
    l+r-3&s=-1 .
 \end{cases}
$$
The values at $u,u^{-1},v^{-1}$ are $0,2,4$.

## 3. Checking every substitution

Run **python3 Crossings.py** in this directory. The [checker](Crossings.py)
uses the associative algebra of binary words through degree eight over
$\mathbf F_5$, with augmentation ideal $J$. Start with $u,t$ represented
by $1+$ the two letters. Quotient their group by all fifth powers.
The following verifies the finite list used to do this.

Fifths lie in $1+J^5$, with multiplication by addition of increments.
A root of zero linear part has trivial fifth. Otherwise take a power
prime to five to normalize its linear part to that of $t$ or $ut^i$.
The fifth of this power determines the original fifth. Conjugate to
match that representative through degree two, since the discrepancy
is a multiple of the basic bracket and bracketing the nonzero linear
part with the two letters spans that line. Here through degree four
one can collect in the free group modulo $\gamma_5$, reducing all
exponents modulo five since fifths start in degree five.
The remaining correction through degree four is generated by the
two brackets of weight three and three of weight four in the code,
by the usual lower central generators and Jacobi. In $(1+a)^5=1+a^5$
only degrees up to four of $a$ matter and at most one correction of
degree at least three can occur. Thus testing no correction and each
generator separately suffices. Closing the rows under conjugation by
$u,t$ gives 51 pivots. The quotient has exponent dividing five and so
is an image of the ordinary group. Reducing the increment of an element
of weight at least five modulo the rows is exact since $J^{10}=0$.

The surviving weights of $p,z,w,x,[x,u],[x,p],[x,z]$ are respectively
$2,3,4,5,6,7,8$. In weight six the leading pivot positions of $[x,u]$
and $[x,t]$ differ, and in weight eight so do those of $[x,z]$ and
$[x,[p,t]]$. Thus an element commuting with $x$ has zero linear part,
then zero coefficient on $p$ in weight two, then zero coefficients
on $z,[p,t]$ in weight three. These span the successive factors
of $B$ through weight three by commutator collection. This proves
the centralizer assertion.

Put $P'=u'(v')^{-1}$. Its linear part must vanish. Indeed modulo
$\gamma_3(D)$ write $P',u'$ in the three coordinates above. If $P'$
has nonzero $u$ coefficient and the two abelian vectors in $D$ are
independent, $[P',u']$ leads on $z$, making $x'$ lead on $w$ in degree
four. If dependent, $[P',u']\in\gamma_3(D)$ has degree-four part
a multiple of $w$ since the other triple bracket starts in degree
five. Then $x'$ vanishes through degree five since $[w,u]$ does, as
checked in the code. Both contradict $x'=x^{\pm1}$.

Consequently, in the algebra through the indicated degrees we may write
$$
 P'=p^i z^l w^m \pmod{1+J^5},\qquad
 u'=p^j u^k z^n \pmod{1+J^4}.
$$
Indeed $\gamma_4(D)$ starts in degree five. The degree-five term of
$x'$ is $i^2k$ times that of $x$ by trilinearity. Hence $i\ne0$ and
$k=\pm1$. The displayed precisions suffice through degree seven, since
$x'$ uses $P'$ twice and $u'$ once at minimum. Through degree six one
can drop $m,n$ as well. The code compares first through six, then
through seven with $x^{i^2 k}$, reducing by the same fifth-power rows.
Both comparisons are necessary, with no converse required. It retains
40 projected markings $((i,0,l),(j,k,n))$ and checks the invariant on
all 80 distinct projected edges. No bound on word length or chain length
enters. Section 4 extends the calculation to conjugate substitutions
outside $D$.

## 4. Conjugate substitutions in the whole ordinary group

The same obstruction holds if inputs range over $B$ and we also
allow **every conjugate pair in $B$** with $x'=x^{\pm1}$, even outside
$D$. In fact all these pairs project modulo $\gamma_4(B)$ to markings
already checked in Section 3. Thus starting in $D\gamma_4(B)$, every
step stays there, and the same invariant applies. We use conjugacy
here only to give $P'\in\gamma_2(B)$.

Here are the details of the extra checks in Crossings.py.
In the binary algebra of Section 3 the first possible term of the
crossing on augmentation parts $A$ of degree at least two and $H$ of
degree at least one is
$$
                 [A,[A,H]]
$$
in degree five, with associative algebra brackets. This follows by
expanding $q-p=u^{-1}(pu-up)$ and $x-1=(pq-qp)p^{-1}q^{-1}$.
Every remaining term uses at least one extra degree. Consequently
a change of $A$ in degree $2+d$ and of $H$ in degree $1+d$, $d>0$,
first affects degree $5+d$, by the linear variation of this bracket
in those changes. The same statement holds after reducing by the
fifth-power rows, since reduction preserves the filtration.

Write $e=[p,t]$. The degree-two part of $P'$ is $i$ times that of
$p$. Testing $u,t$ in the second slot with first slot $p$ gives
distinct leading positions $37,43$ in degree five. So the linear
part of $u'$ is $k$ times that of $u$, $i^2k=\pm1$.
Write $u'=p^j u^k$ modulo $\gamma_3(B)$.
For every such $i,j,k$, Section 3 finds a reference marking of the
displayed form matching the target through degree seven. The checker
verifies coverage of all 40 triples. Compare with that reference.

* In degree three the discrepancy in $P'$ is spanned by $z,e$.
  The two variations at $p,u$ lead at $69,75$ in degree six.
  At the marking in question both acquire the same nonzero factor
  $ik$. Thus both coefficients vanish.
* In degree four the remaining discrepancy in $P'$ is spanned by
  $w,[z,t],[e,t]$. These are the usual three weight-four generators,
  since $p$ is a basic bracket up to sign in weight two.
  The discrepancy in $u'$ in degree three is spanned by $z,e$.
  The $w$ variation vanishes through degree seven. The other four
  variations lead at $147,155,149,171$ in degree seven, respectively.
  The first two acquire the factor $ik$, the last two $i^2$.
  Distinct leading positions give independence, so in particular
  both degree-three coefficients in the second slot vanish.

This proves the claimed projection for $P',u'$ and hence for
$v'=(P')^{-1}u'$. No conclusion about a substitution realizing a
projected marking follows from passing the checks. The argument
still allows other edges, for instance new factorizations with a
different simultaneous transport.
