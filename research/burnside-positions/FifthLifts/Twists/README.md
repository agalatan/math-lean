# The two twist tests in one extension

Research by codex-2f29, #164, against the definitions merged in
[#163](../../../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean).
Both signs and the ordinary B(2,5) decision remain open.

## What to try to prove

[TargetWords.lean](TargetWords.lean) gives a test inside the two twist
groups themselves. Write x=U for the shift, y=A for the first row
element and yˣ=x⁻¹yx. The order of these variables reverses the order
in #163. Put E=[y,yˣ] and W=FortyTwo.word x y. Capitals in strings
denote inverses.

```text
W = YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx
E = YXYxyXyx
```

For each sign the finite residual is generated **as a group** by W
and the indicated elements g E g⁻¹. These are upper bounds. The
generators could all be trivial.

| Group | Generating list length | Commutations to test | Longest g |
|---|---:|---:|---:|
| TwistGroup 2 | 13 | 12 | 13 letters |
| TwistGroup (−2) | 15 | 14 | 12 letters |

The explicit g for +2 are below. The symbol 1 denotes the empty word.

```text
yxyyxxyxy   XYX    yxyyXXyXXyxy   1          yxyyx          yxyy
XYXXYxYXX   XYXYXYYXX   yxyyxyxy  YXYX       yxyyXXyXXyxyX  yxyyxxyXX
```

For −2 use the following list.

```text
yxyyxxyxy   XYXYXYxy    yxyyx   XYXYXXyx   yxyyxxyXyx  yxyyxYX        XYXYXYYXyyxy
yxyyXYxx    XYXYXYYX    XYXYXXyyx   yxYx   yxyyxxyxyx  yxyyXyx        yxyyXYxYx
```

The theorem `Fifth.Kernel.short_test` proves
\[
 G_k\text{ finite}\quad\Longleftrightarrow\quad
 [W,g E g^{-1}]=1\text{ for every g on that sign's list}.
\]
For example, the positive list includes the plain commutation [W,E]=1.
These commutations remain open. A single
failure on either list implies B(2,5) infinite. Establishing all the
commutations for one sign proves that twist group has order 3125.
Even establishing both lists would leave B(2,5) open.

Here is why the test works. If W commutes with the indicated conjugates,
it centralizes the whole residual K by the generating result.
The centralizer of K is normal, hence contains the normal closure of W.
The quotient by that closure is finite by the existing 42-letter theorem.
Consequently K centralizes itself. An abelian perfect group is trivial,
and #163 proves K perfect. Conversely, if the twist group is finite its
residual is trivial and W vanishes. See [Downstairs](Downstairs.lean).

[ResidualBasis](ResidualBasis.lean) proves the list lengths and both
ordinary subgroup equalities. [Basis](Basis.md) gives the details of
the proof in Lean and an independent graph argument. The checker
replays 1876 eliminations per sign. The words are verified in Lean
against the route encodings, including cancellations of fifth powers.

## Testing individual commutations

The [finite control and exact examples](Separation/README.md) examine the 26
commutations one at a time. Even with an extra relation that forces the
quotient to be finite, each test survives the same bounded search.
A finite permutation model separates the shortest positive commutation
and also violates a required mixed fifth power.

## Applying the same tests to other groups

[PairTest](PairTest.lean) proves three further results. Write Rₛ for
the commutator [W,g E g⁻¹] indexed by a listed word s representing g.

* `kills` says that any homomorphism from the twist group that kills all
  Rₛ kills the entire residual. It therefore factors through the model
  of order 3125. Surjectivity and finiteness of the target are unnecessary.
* `normal_tests` says the normal closure in the twist group of the Rₛ
  equals its residual. The individual Rₛ may be trivial.
* `test_pair` applies to **any** pair x,y in a group of exponent dividing
  five satisfying the chosen twist. The subgroup they generate is finite
  exactly when all the corresponding Rₛ vanish. This remains a statement
  about the pair when the ambient group is infinite.

For the first result let f be the homomorphism. The generating lists
imply that f(W) centralizes f(K). Since K is normal, all conjugates of
f(W) by elements of the image also centralize f(K). The normal closure
of W contains K, hence f(K) is abelian. Perfection of K gives f(K)=1.
For the second result take f to be the quotient by the normal closure
of the Rₛ and use W in K for the opposite inclusion. For the third
result use the universal map onto the given pair and the 42-letter
criterion.

## The lift calculation

Write G for the twist group at an arbitrary integer offset.
In the [lamp group](../Lamp.lean) over G use the pair X(x), Y(y)
from the parent note. Write V and L for E and W evaluated on this
lifted pair, and π for projection from the lamp group to G.

* [PathTest](PathTest.lean) proves the path criterion for any exponent-five
  group with a homomorphism to the 625-element marker, specified endpoint
  and interior conditions, and no nontrivial cyclic subgroup in the walk.
* [TwistLift](TwistLift.lean) uses #163's universal property to obtain
  the marker for every k. It checks the short spelling `YXYxyXyx`
  and reuses the 42-letter walk. The theorem `both` gives
  \(L^5=1\iff V^5=1\iff K(G)=1\).
  By #163 this is equivalent to G having order 3125. In the infinite
  case `centers` identifies the two centralizers with the preimages of
  ⟨W⟩ and ⟨E⟩ respectively.
* [TwoLines](TwoLines.lean) shows that the subgroup generated by E and
  Eʸ is finite exactly when the original pair generates a finite group.
  The proof uses the adjacent-pair theorem twice and the closure
  identity for the first Fibonacci step. If G is infinite, ⟨E⟩ and
  ⟨Eʸ⟩ intersect trivially. Hence `two_lines` identifies the simultaneous
  centralizer of V⁵ and its Y(y)-conjugate with ker π. In particular
  this kernel is the function group in the extension. It is distinct
  from the residual K(G) downstairs.

The direct combination is `Fifth.Transfer.mixed`. For Z=Y(y),
\[
 G\text{ finite}\quad\Longleftrightarrow\quad
 [V,L^5]=[Z^{-1}VZ,L^5]=1.
\]
Indeed if both commutations hold on the infinite branch then E and Eʸ
are powers of W. They commute, forcing finiteness by the adjacent-pair
criterion. On the finite branch L⁵ vanishes. The lift only imposes the
twist after projection. This distinction matters even for finite G.

## Further results outside Lean

* [Basis](Basis.md) proves the free basis statement before quotienting
  and constructs simultaneous permutation modules on the infinite branch.
* [AllWords](AllWords.md) gives a paper proof for every lift of every
  nonidentity residual word in the relative relation module extension.
  It also describes the obstruction to imposing the twist on the lifts.

## Replay

Run `python3 verify.py /path/to/math-lean` and
`python3 basis_check.py --words` in this directory. The Lean replay
builds the needed dependencies, the #163 source and the new sources,
and checks the reported axioms. It also reproduces both input tables
from the certificates and compares the printed conjugators with the
literal strings in Lean. The local run used Lean 4.36.0, warnings as
errors and the script's `--env` path with prebuilt project dependencies.

Of 41 public theorems, 20 use only standard axioms. The certificates
use Lean's compiled evaluator. There are five compiled facts for the
generation argument, covering the numbering, route laws, zero-rank
edges and the two elimination tables. The literal strings use two more.
The finiteness test in `short_test` adds the project's two axis checks.
The list lengths and subgroup equalities are independent of the project's
axis and PC checks. The short lift centralizer and its two-conjugate
version use only standard axioms. The earlier finite-image arguments
in `long_iff`, `both` and `mixed` use the axis and PC checks.
The homomorphism and normal closure results add the axis checks to
the literal word checks. The general pair equivalence also uses PC.
