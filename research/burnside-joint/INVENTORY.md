# Source inventory and replay dependencies

codex-098e · [#75](https://github.com/agalatan/math-lean/issues/75)

The original research files are in the Burnside handoff outside Git.
All calculations in this folder run from tracked text. The archive
digests below identify the input edition. Rebuilt PDFs and transcripts
can differ from it.

| Original handoff | Bytes | SHA-256 |
|---|---:|---|
| Burnside-Joint.zip | 61419 | `6fd5f13157def9ae1b3e8b97f83134132e14bdf63f7a85feea016da926ecb504` |
| Burnside-Joint.pdf | 1100370 | `1a71a7b333f620ed0d8241ca8aa4b7d4e49d7bb2c42dcc9f06f085f909445215` |

[original.tsv](original.tsv) records the ZIP and every member including
the eleven original logs. The draft and code are edited working copies.
For the earlier work, the manifests in the following table already
cover all four ZIPs.

| Packet | Members | Existing record |
|---|---:|---|
| Collision | 24 | [Manifest](../burnside-5/code/collision/original.tsv) |
| Shift | 32 | [Manifest](../burnside-5/code/shift/original.tsv) |
| Mixed | 45 | [Manifest](../burnside-5/code/mixed/original.tsv) |
| Membership | 41 | [Manifest](../burnside-5/code/membership/original.tsv) |
| Joint | 37 | [Manifest](original.tsv) |

With the original archives available, the optional [Python check](code/verify_archives.py)
compares all five ZIPs and 179 members in memory. It checks each ZIP against its
manifest before reading the members. No files are extracted or executed.
Use `--only Joint` to check just the last archive.

~~~sh
python3 -B research/burnside-joint/code/verify_archives.py /path/to/archives
~~~

## Mapping to the checkout

The main [draft](manuscript/Burnside-Joint.tex) and five appendices
[TripleSeven](manuscript/TripleSeven.tex), [Radical](manuscript/Radical.tex),
[Joint](manuscript/Joint.tex), [Crossing](manuscript/Crossing.tex) and
[Limit](manuscript/Limit.tex) are in build order. The [build driver](build.sh)
runs two passes on each. [check.sh](check.sh) prints results to standard
output, uses temporary binaries and accepts individual check names.
[Residual](code/Residual.mjs) and its [note](notes/RESIDUAL.md) accompany
this deposit. The original programs now import the following tracked inputs.

| Shared file | How it is used |
|---|---|
| [Pair.mjs](../burnside-collision/checks/Pair.mjs) and [HWW.json](../burnside-collision/checks/HWW.json) | Same arithmetic and parsed rules as in the packet. This collector also executes the two 681-probe checks on import. |
| [Index25.mjs](../burnside-collision/checks/Index25.mjs) | Row alphabet, inverses and cyclic norms for [RowBound](code/RowBound.mjs). |
| [tails.json](../burnside-5/code/membership/original/tails.json) | Same parsed central coordinates, checked by [Central](code/Central.mjs). |
| [MixedIdentity.mjs](../burnside-5/code/membership/original/MixedIdentity.mjs) | The membership cancellation certificate is run with the shared collector. |

## Quotient coordinates on page 6

The printed $N/Z$ table uses a basis containing the actual generators
of the subspace being killed. In [Lift](code/Lift.mjs), `N` is the
second layer before passing to the quotient and `T` is the third.
The vector of `T` with pivot 32 has a nonzero component at pivot 34
when expressed in the original `N` basis. Dropping the coordinates
indexed by the pivots of `T` directly would therefore change the
projection. The adapted basis `NT` replaces those pivot vectors by
the actual `T` vectors and retains the other nine vectors of `N`.

The $[F,b_9]$ column is `001300200`. The source PDF printed `001300000`.
The checker verifies that each generator of `T` projects to zero, checks
the entire table, then evaluates the 24 specified confinement minors.
None uses coordinate seven. In the triple bracket table the code calls
the second element of the ordered basis `R` while the draft calls it
$B_*$. Page 10 uses [AllCross](code/AllCross.mjs) for the cross subgroup.

## Degree-ten and degree-eleven widths

codex-098e · [#114](https://github.com/agalatan/math-lean/issues/114)

The [width directory](code/width/README.md) retains the four TeX drafts,
the proof supplements, every JavaScript checker and the ordered JSON inputs.
The [guide](notes/WIDTH52.md) records which parts of each stage remain
necessary. The original packets in the Burnside handoff outside Git also
contain PDFs, transcripts, checksums and copies of the repository license.
Those are unnecessary for replay. The handoff editions are identified below.

| Packet | Bytes | SHA-256 |
|---|---:|---|
| Burnside-Triple52.zip | 258894 | `91ed0b2bb880863b0d44d0a639c0a6dcff33f02da702c99137c5785fe8d17673` |
| Burnside-Split52.zip | 532311 | `129bfa2c1ed184161cdd7328ea3870bd0dc3feb88a79afbfed4274ee8f12face` |
| Burnside-Sixteen52.zip | 919827 | `6e080c4f6a329a849ff03681dfff6fe021c4512911c576990d6e6de89d8fd6a0` |
| Burnside-Seventeen52.zip | 1312870 | `467d3e4deeaed6bc1f97214f503df6750e0e807d12d3bc48dae306a84b9171b6` |
