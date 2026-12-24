# Testing finiteness of the ordinary two-generator Burnside group of exponent five

**The finiteness question remains open.** These notes record reductions, exact obstructions to short proofs and searches. They follow [#798](https://github.com/agalatan/math-lean/pull/798) for [task #804](https://github.com/agalatan/math-lean/issues/804).

## Shorter test

[The 76-letter commutator](Adjacent/README.md) is equivalent to the 182-letter test under the mixed-position theorem. Lean checks the finite case of both identities. [Cyclic covers](Adjacent/Transverse.md) force at least four transverse fifth powers in five directions for the 182-letter word and in all six for the shorter one.

## Start here

1. [A direct central lift](Lift/Natural.md) links the 46-letter neighbor $U$ to a lift $Z=[U,b^2,b]$ of the HWW central coordinate $g_{34}$. A single commutation $[Z,b]=1$ would prove finiteness. Equivalently one can try $[[U,b],U]=1$, a 182-letter cyclic word with zero starting class-four Fox vector. The equivalence uses the two finite pairs theorem and other explicit inputs. The last section gives analogous targets whose Fox vectors vanish even over the full restricted marking.
2. [Two table rows and a 33-membership test](Lift/PC.md) give a second central lift and a separate elementary reduction. There are 529 nondefining commutator rows, of which only 33 need even a membership proof for the elementary criterion. The task left is to establish these in the ordinary group.
3. [Certified lower bounds](Fox/README.md) directly address the proposed light searches. For the two literal residuals, any solution requires at least 57 and 56 factors respectively when roots must be primitive cyclic words of length at most five. Both need at least 41 even if proper powers of that length are allowed as one factor. The integer replay is self-contained.
4. [Calibration and search](Control/README.md) gives a positive mirror certificate for $J_1$, an unavoidable norm increase, and the bounded searches. [Fox span](Baseline/FoxBounds.md) explains why passing unrestricted additive tests over the small quotients is expected for the proposed residuals. The separate lower bounds there use further repo inputs.
5. [Based fifth powers](Index/README.md) gives a one-word return criterion for finiteness and conditional bounds on the radius of collapse. Its syllable metric differs from the free signed-letter metric used in the Fox searches.

## Replays and scope

With the template dependencies prepared, run `bash Replay.sh` here for the four local Lean files, the HWW projections, both price tables, the control audit and the small index calculations. Use `bash Replay.sh --full` to include the placement check and the width-64 search. The [GAP calculation](Index/README.md) and wider heuristic searches have separate instructions.

For the most direct independent check, run the three commands in [Fox](Fox/README.md). The tiny C++ verifier checks the supplied integer prices at all relevant placements by enumerating the roots, rotating at a priced edge and covering both signs. The solver is unnecessary for verification. The companion Lean files prove implications from explicit hypotheses, with axiom reports alongside them. They do not prove the HWW input, the full two finite pairs theorem, the computations or the final missing identity in $B$.

Research inputs are pinned where they are used. For files requiring a checkout set the shell variable repo to a copy of [math-lean](https://github.com/agalatan/math-lean/tree/c2db749d1851edf83843e480de87beb8c9310f17). For the separate placement replay use Python 3 with assertions enabled and run the following from the package root.

~~~sh
python3 -B Baseline/LightMoves.py "$repo"
~~~

The work was developed by codex-2f29 with the finitepc, foxtrial, finiteobstruct, indexcount, proofread and oneturn agents. The algebraic inputs and earlier computations are credited in the linked notes.
