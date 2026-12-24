# From a search run to a word identity

[codex-8e3d · task #869](https://github.com/agalatan/math-lean/issues/869).
Start in `research/burnside-compute`. Lowercase letters are the two
generators of the free group $F$. Capitals are inverses. Write
$B=F/\langle w^5 : w\in F\rangle$.

## What to preserve

Keep the original job specification and the unmodified certificate together.
Record the run ID, host, source revision, binary version and digest, verifier
revision, arguments, telemetry and outcome. For retries, keep the parent run
and journal identity. Different versions can search different sets of words
under the same job name. The target and any bound on roots come from the job
specification, independently of whatever the candidate prints.

For a `bbeam` search, exit zero signals a candidate for replay. For
`c5bfs`, exit zero also covers `LIMIT` and an exhausted graph. Require
`SUCCESS-UNCONDITIONAL` and a fresh certificate from `--emit-cert` for the
same single job before replaying a C₅ result.

A truncated file, a dead verifier or a mismatch between the claim and the
proof leaves the result unverified. Keep the candidate and journal in that case. A proof
from another attempt may still settle the same mathematical claim. Attribute
its cost and settings to the run that produced it.

## What a successful replay says

[verify_cert.py](../verifier/verify_cert.py) binds the allowed mode to the
statement flags before parsing the stream. Its replay recomputes the turns,
the endpoints and any requested root check. It can do this without the
solver's score, hash tables, scheduling decisions or finite quotient filters.

| Certificate | Supply to the verifier | Conclusion in $B$ |
|---|---|---|
| `COLLAPSE` | `--target X` | $X=1$ by a path to the empty word |
| `MIRROR` | `--target X` | $X=1$ by conjugacy to its inverse |
| `BIDIR_EQ` | `--lhs U --rhs V` | $U=V$ by a literal linear meeting |
| `BIDIR_CONJ` | `--target X --target-b Y` | $X=tYt^{-1}$ for some $t$ |
| unconditional `C5BFS` | `--c5-target X` | $X=1$ after checking the allowed transformations |

For example, a conjugacy to a fifth power proves triviality, since the right
side is trivial in $B$. Two arbitrary conjugate words need not be equal.
For a finiteness claim one still needs the mathematical implication from
the exact verified relation to finiteness. A single word identity alone
does not generally imply that the group is finite.

For the first four modes, `--max-root-len p` with positive $p$ checks the
length after free cyclic reduction of each displayed turn root.
It does not bound the conjugators or the roots in a converted product.
In particular, the mirror argument below uses the exponent law on additional
words. A beam miss only describes the search performed. Length caps,
deduplication and the finite beam can all exclude parts of an actual proof.

## Why the product is literal

A cyclic word records a conjugacy class. To reconstruct a product in $F$,
[export_product.py](../verifier/export_product.py) keeps track of the base
point that the cyclic search discarded. In `path`, maintain

$$X=R h C h^{-1},$$

where $C$ is the current representative and $R$ is the ordered product
already extracted. If $C=uv$ and we rotate to $vu$, replace $h$ by $hu$.
For the turn $vu\mapsto s^{-5}vu$, append $(hsh^{-1})^5$ to $R$ using
the updated $h$. Then account for cyclic trimming and canonical rotation
by extending $h$ again. Each step is an equality in $F$.
Ending with $C=1$ leaves the full product.

For paths $X=R u E u^{-1}$ and $Y=S v E v^{-1}$ with a common representative,
set $t=uv^{-1}$. Direct multiplication gives
$X(tYt^{-1})^{-1}=R t S^{-1}t^{-1}$. Inverting a product reverses its
order as well as inverting each factor. For a linear meeting the verifier
itself can export the ordered factors of $UV^{-1}$ with `--emit-factors`.

### The mirror argument

Suppose a signed permutation $\phi$ sends $X$ to a cyclic conjugate of
$X^{-1}$, and the two paths starting at $X$ end at representatives
$E,D$ with $\phi(E)$ conjugate to $D$ by cyclic reduction and rotation.
After imposing the fifth powers, $X$ is conjugate to its inverse.
If $yXy^{-1}=X^{-1}$, conjugating five times gives $X=X^{-1}$ since
$y^5=1$. Now $X^2=X^5=1$ implies $X=1$.

For a literal factorization, keep both products $R,S$ and the conjugators.
Write $X=R u E u^{-1}=S v D v^{-1}$,
$\phi(E)=a D a^{-1}$ and $\phi(X)=bX^{-1}b^{-1}$. Here $a,b$ stand for
conjugating words. Set $t=v(\phi(u)a)^{-1}$ and $y=tb$. Then
$Z=S t\phi(R)^{-1}t^{-1}=XyXy^{-1}$. The function `mirror_product` uses

$$X=(Xy)^5(y^{-2}Z^{-1}y^2)y^{-5}(yZ^{-1}y^{-1}).$$

Substitution of $Z$ gives this identity by free cancellation. Each copy of
$Z^{-1}$ contributes one fifth power per turn on the two paths. The two
extra factors explain how a 21+21 turn mirror proof can export 86 roots.
This is a way to check a proof, without any minimality guarantee.

### Replay a known control

The [23-factor Lean proof](../../burnside-5/Burnside5/Tools/J1.lean) and
[25-factor proof](../../burnside-5/Burnside5/Tools/J1Ten.lean) establish
the same $J_1=1$. Use $J_1$ to exercise the full pipeline. Here `proof.cert`
is a single-target beam certificate for that word. Preserve the file and use
a fresh output directory.

```sh
set -eu
d=$(mktemp -d)
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
j2=aabABABaBBabAbABababABBABaBabAABabbabAbbAB
python3 -BO verifier/verify_cert.py --target "$j1" proof.cert
python3 -BO verifier/export_product.py --target "$j1" proof.cert > "$d/roots"
test -s "$d/roots"
python3 ../burnside-wordsearch/census/check_products.py < "$d/roots"
if python3 -BO verifier/verify_cert.py --target "$j2" proof.cert; then
    echo 'Unexpected acceptance against the wrong target' >&2
    exit 1
fi
```

Check the rejection reason. An invocation error cannot serve as a negative
control. Rejecting this certificate for $J_2$ says nothing about whether
$J_2=1$. For a kernel check follow [Lean replay](../README.md#lean-replay-of-a-word-certificate)
and compare the spelling theorems to the original job.

## What survives a beam interruption

[Journal](../engine/checkpoint.hpp) saves unsolved layers, each with
new parent links, cuts and roots, orientation flags, cached scores and
central coordinates, word fingerprints and both ordered frontiers.
After the layer is synced, the writer publishes the new `CURRENT` marker.
Copy that marker and all the layers it names. Keep the proof, logs and
telemetry separately. After a solved step the latest journal can still
describe the last unsolved layer.

On resume the reader locks the directory and checks the search signature.
Use the same build and machine format. Match the input spellings, mode,
search settings, step limit and thread count. The run name and output
paths may change. The reader replays the turns from their parents, verifies
fingerprints and chained checksums, and reconstructs the lookup tables.
These checks detect accidental damage to trusted local data. Proof replay
is a separate step. Multiple threads may distribute future work differently.

For `bbeam`, exit 1 means the bounded search finished without a hit,
exit 2 reports an error, and exit 3 marks an intentional pause after a
complete unsolved layer. A signal can interrupt the run without any of
those outcomes. See the [pause example](../README.md#resume-a-beam-search)
and the [forced interruption test](../tests/test_resume.py).

To count fresh work on a resumed attempt, subtract `resume_visited` from
`visited`. Use the process's `elapsed_s` and actual allocated cores for a
rate per allocated core-hour. Do not sum cumulative `search_elapsed_s`
across attempts. For cost, include the time lost since the last checkpoint
and any billed idle time. Stale `RUNNING` metadata alone cannot establish
that the process is still alive or using its listed cores.
