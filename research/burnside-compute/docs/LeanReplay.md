# Checking a word certificate in Lean

codex-1e9f · [#869](https://github.com/agalatan/math-lean/issues/869)

Start with the exact input from the job and its original certificate.
[lean_replay.py](../verifier/lean_replay.py) can turn a successful search
into a theorem that holds for every pair of elements of every group of
exponent dividing five. The key distinction for two inputs is whether the
word on the right is conjugated. For instance, a cyclic meeting of
`ab` and `ba` proves conjugacy, which holds in every group. It provides
no reason for the two generators to commute.

## A complete example with two turns

Let $X=ab^6$ and $Y=a^6b$. Delete five copies of $b$ just after the
initial $a$ on the left. Delete five copies of $a$ at the same position
on the right. Both paths give $ab$ without rotating. Thus $X=Y$ under
the exponent-five law. More precisely, in the free group

$$
X=(aba^{-1})^5 (a^{-1})^5 Y.
$$

From `research/burnside-compute` in a full checkout, first link the
template's packages as described in [AGENTS.md](../../../AGENTS.md).
The following runs even without a search binary.

~~~sh
set -eu
work=$(mktemp -d)
cat > "$work/linear.cert" <<'CERT'
MODE: BIDIR_EQ
[PATH LHS]
Start (len 7): abbbbbb
LinearTurn 1: pos=1, insert (b)^-5 -> len 2
[PATH RHS]
Start (len 7): aaaaaab
LinearTurn 1: pos=1, insert (a)^-5 -> len 2
CERT
python3 -BO verifier/lean_replay.py --lhs abbbbbb --rhs aaaaaab \
  --max-root-len 1 "$work/linear.cert" > "$work/Proof.lean"
test -s "$work/Proof.lean"
grep -E 'theorem .*_spelling|def steps|^  \(\[' "$work/Proof.lean" | tail -7
(cd ../../template && lake env lean -DwarningAsError=true "$work/Proof.lean")
~~~

The three spelling theorems should show `abbbbbb`, `aaaaaab` and the empty
string. The two nonempty pairs in `steps` are `([a], [b])` and `([A], [A])`.
Read the first as “traverse $a$, then take $b^5$”. Read the second as
“traverse $a^{-1}$, then take $(a^{-1})^5$”. The printed axiom reports
for this example list `propext` for `CampaignReplay.literal` and
`propext`, `Quot.sound` for `CampaignReplay.exponentFive`.

## What to check on a real run

1. Preserve the job, certificate bytes, software revision and any proof
   receipt. Match the certificate digest and run ID to the receipt. Obtain
   the intended words and any root ceiling from the job independently of
   the certificate. For the one-target J₁ control see the
   [README commands](../README.md#lean-replay-of-a-word-certificate).
2. Pass the corresponding flags below. The exporter's `extract` first runs
   [verify_cert.py](../verifier/verify_cert.py) as a subprocess. A failed
   export can leave an empty file that Lean will happily accept. Check the
   exit code and require nonempty output before running Lean.
3. Compare `lhsWord_spelling`, `rhsWord_spelling` and
   `witnessWord_spelling` to the intended statement. Uppercase denotes
   inverse. Letters $x,y$ are renamed $a,b$. The C5 digit form alternates
   powers of $a,b$, starting with $a$, with digits 1–4 denoting exponents
   $1,2,-2,-1$. A freely cancelling prefix in a letter input survives in
   the spelling theorem.
4. Require the Lean process to succeed. Inspect the new theorems under
   `CampaignReplay` and their axiom reports. The exporter includes
   [J1Ten.lean](../../burnside-5/Burnside5/Tools/J1Ten.lean) for its
   definitions and evaluation lemmas. That prelude's J₁ example is present
   regardless of the input. Its success alone says nothing about the new
   word.

| Certificate | Statement flags | Exponent-five conclusion |
|---|---|---|
| COLLAPSE | `--target X` | $X=1$ |
| MIRROR | `--target X` | $X=1$ after eliminating the inversion witness |
| C5BFS | `--c5-target X` | $X=1$ after lifting the syllable path |
| BIDIR_EQ | `--lhs X --rhs Y` | $X=Y$ |
| BIDIR_CONJ | `--target X --target-b Y` | $X=tYt^{-1}$ for the printed $t$ |

A positive `--max-root-len` bounds the **cyclically reduced length** of
each recorded turn root. In the example, inserting `(abA)^-5` at position
zero gives the same left result and still passes the bound of one, since
`abA` cyclically reduces to `b`. The verifier rejects this option for
C5BFS. The roots in an exported product can have longer spellings,
for example after conjugation or the MIRROR elimination. The Lean
statement concerns the identity. It makes no claim about a search cap,
the number of visited states, or minimality of the proof.

For a two-input certificate with right word exactly five copies of a
nonempty base $r$, `--fifth-base` takes the base in the `abAB` alphabet.
The exporter appends the single root $trt^{-1}$ and freely rechecks the
whole product. The output now uses empty right and witness words, so
`CampaignReplay.powered` proves $X=1$ directly. Check the original
two-input statement separately if you need the actual conjugacy.
See [the 31-factor J₁ example](../Balanced.md#reproduce).

## From paths to a product

For a cyclic path the endpoint changes basepoint. The function `path` in
[export_product.py](../verifier/export_product.py) tracks this change.
If two paths reach $E$, write $X=R u E u^{-1}$ and $Y=S v E v^{-1}$
where $R,S$ are products of fifth powers. Taking $t=uv^{-1}$ gives

$$
X=(R t S^{-1} t^{-1}) tYt^{-1}.
$$

The inverse product reverses the order as well as inverting the roots.
For linear paths $t=1$. For a single-target proof the right word and
witness are empty. In particular `mirror_product` eliminates the
conjugacy to the inverse by an explicit product of fifths. The
group-theoretic reason this is possible is that conjugating by an
element five times is the identity, while applying inversion five times
to $X$ gives $X^{-1}$. Hence $X^2=1$ and $X^5=1$ force $X=1$.
For every mode `check_product` checks the resulting free equality by
reduction before Lean source is emitted.

## Why the kernel checks two equations

Write each root as $h_i r_i h_i^{-1}$. The function `compress` stores
$g_i=h_{i-1}^{-1}h_i$ followed by $r_i$, starting at $h_0=1$, and appends
a final gap $h_n^{-1}$ with empty root. The conjugators now telescope.
For a path with long shared prefixes this can be much smaller than a
list of expanded roots. Define $P$ to be the ordered product of
$g_i r_i^5$, including the last gap. The generator emits two finite
free reductions checked by `decide +kernel`.

* `checked` proves that replaying the pairs onto the based right word
  produces the same reduced spelling as $X$. The evaluation lemmas
  give `literal`, the identity $X=P(tYt^{-1})$ in any group.
* `gaps` repeats the reduction after erasing all the roots. It proves
  that the ordered product of the $g_i$ alone is the identity. Under
  the exponent-five law every $r_i^5$ disappears, leaving exactly this
  product. This yields `exponentFive`.

Without the second check, a claimed proof of $a=1$ could pass the first
check by supplying a single gap $a$ with empty root. The
[opt-in kernel test](../tests/test_lean_replay.py) makes exactly this
change and checks that Lean rejects the gap equation.

~~~sh
BURNSIDE_LEAN_REPLAY=1 python3 -B tests/test_lean_replay.py -v
~~~

If Lean runs out of resources, keep the original certificate and the
export. The kernel result remains pending until the complete file passes.
An exhausted search or a failed export has no bearing on nonidentity.
