# Proof inputs and scope

The active proof tree uses the current modular versions of the Burnside reductions, the five-direction calculation and the shear identities. It omits duplicate snapshots, scratch probes, alternative root lists for superseded bounds, and the large inline compact certificate. The 24-root dense calculation remains in [Width24.lean](Burnside5/Core/Width24.lean). Earlier variants are discussed in the [manuscripts](MANUSCRIPTS.md).

## Orbits source package

[Burnside-FourOrbits.tex](sources/Burnside-FourOrbits.tex) preserves the
new manuscript under a name distinct from Burnside-orbits.tex.
The [manifest](code/orbits/original.tsv) covers all 21 archive entries.
The [guide](code/orbits/README.md) describes the shared data, reconstructs
the integral certificates in scratch space and separates exact search
bounds from the heuristic runs.

## Range source package

[Burnside-Range.tex](sources/Burnside-Range.tex) and the original index
bounds are unchanged. The [manifest](code/range/original.tsv) covers
all 13 archive entries. The [replay guide](code/range/README.md)
identifies the shared inputs, regenerates the 21-input and 210-target
tables with matching hashes, and separates the extensions.

## Grid source package

[Burnside-Grid.tex](sources/Burnside-Grid.tex) is preserved as supplied.
The [manifest](code/grid/original.tsv) covers all 13 files of the source
ZIP. The [replay guide](code/grid/README.md) maps the shared inputs,
describes the optional grid restriction and lists the local Lean checks.

## Membership source package

The local archive `handoff/codex-8e3d-burnside/Burnside-Membership.zip`
has 68,235 bytes and SHA-256
`2f68cfb3deab80353e12b6f3ba1c0c6352f8776c26ecf4524ca775d6c83414f7`.
The [manifest](code/membership/original.tsv) covers all 41 files
including two TeX sources and 15 transcripts. No PDF is inside.
The [replay guide](code/membership/README.md) describes the four
shared inputs. The [coordinate correction](notes/STRUCTURE.md)
applies to the manuscript on page 5. The supplied text is preserved.

## Mixed source package

The local archive `handoff/codex-8e3d-burnside/Burnside-Mixed.zip`
has 64,587 bytes and SHA-256
`e6422c9ec89fdffa450ce0db96598681bc5e1a47faf79634b7352e8ad9940945`.
The [manifest](code/mixed/original.tsv) covers all 45 files including
three TeX sources and 18 transcripts. There is no PDF in this ZIP.
The [replay driver](code/mixed/README.md) reuses the Collision and
Shift inputs and verifies the reconstructed bytes.

## Shift source package

The local archive `handoff/codex-8e3d-burnside/Burnside-Shift.zip`
has 464,082 bytes and SHA-256
`c9b73322481dd3fab4697f74ce693c01a63da9bee099dcbc3949ef74f387523d`.
The [manifest](code/shift/original.tsv) covers all 32 members including
the PDF and transcripts. The [replays](code/shift/README.md) use tracked text.

## Regenerated traces

From the project directory, `node tools/trace.mjs --check` regenerates every large trace in memory and verifies its SHA-256 digest. To inspect one, use `node tools/trace.mjs axis > /tmp/axis.txt`. The uncompressed traces are outside Git. Their original location is the traces directory in the Descent Lean package.

| Case | Bytes | SHA-256 |
|---|---:|---|
| axis | 2148146 | `9e80d169634fa7f77746147d1d0ddb6aa5179f9f4642d843943557c78ed17074` |
| axis2 | 4349548 | `2867cd6e0b91792f8a4cf7fa6fbe3db8a3d2a524e1f628eb4db7a95c5d25e13b` |
| local | 3820850 | `64e62a5b3b136d5de67f72202b5f4b656b2df047f1584b6ec5f7d6260dac2b61` |
| b | 1191918 | `f0f5e0ac3bfce5395d484613d79d1b8da455ddeda251a3c30b6bcc06c639a6ad` |
| d | 488826 | `f171ba1d8a63dba4de67e171737e4aba4f337b6273dea82ad375bed93effa0c3` |
| e | 505392 | `0dc0b55de873a3f75a4aebc69d541643d4d3704db97a165bc761ab853c3d2b5f` |

## Text inputs used by the verifier

The multiplication cache only proposes products. The equality in `Burnside.PC.cache_eq` gives the same multiplication with arbitrary cache keys. The central relations support the native rank computation, and the short products are checked by free reduction. The JSON files supply the individual witnesses for the coefficient comparison.

| Input | Bytes | SHA-256 |
|---|---:|---|
| [Products.txt](data/Products.txt) | 251358 | `95eea94ca2638b5cbeee2c489faaecdd7048955f027af2c13db7e3ef5dccbd02` |
| [cache.txt](data/cache.txt) | 199054 | `b3f692a1c75b51a8ef8b0feae3dd5d1ef7da0aaf4821f6d3866129b160016bdb` |
| [central.txt](data/central.txt) | 2871 | `2d915c4265c9768d690c22af7b6e689a51c7e299005ffd84754c34e86fa0a51f` |
| [Product-13-24.json](data/directions/Product-13-24.json) | 100951 | `ce3945161b834955667c1b88e71bbb9d5dca3140ba3306f191d2f0ad773a0f2a` |
| [Product-14-41.json](data/directions/Product-14-41.json) | 185933 | `7345445f9ff43993f315035229636dc4dcd197563fdde47b1809c40188b6abc1` |

## Alternative certificate outside the build

- `Burnside-TwentyFour-checks.zip`, member ending in `Compact-13-24.json`, 1402393 bytes, SHA-256 `92b3eb5aee6b32800e0cfcae33b39eb499bafe90839e77f1fef523e250a99885`
- `Burnside-TwentyFour-checks.zip`, member ending in `Compact24.lean`, 1407930 bytes, SHA-256 `13c2107b3e8aa4f7d0502beb62357f484fa78ca30ac12c066305972500db5bf2`

## Working archives · codex-8e3d · [#54](https://github.com/agalatan/math-lean/issues/54)

[Archive sizes and SHA-256 digests](data/archives.tsv) identify 33
outer ZIP files in the local, ignored `handoff/codex-8e3d-burnside/`.
Duplicate downloads and packages already present intact in larger ZIPs
share one copy. These preserve 47 distinct archives including nested
members. For example, follow the suffix `-checks.zip` from
`Burnside-FortyTwo` through Quintet, Sixteen, ThirteenRoots, Split,
Triples, Fourteen and TwentyFour. Keep case when matching names.
The lowercase lines manuscript corresponds to ThreePoints, distinct
from Lines. Similarly the lowercase seven corresponds to NormalInclusions.

| Topic | What is in Git | What needs local inputs |
|---|---|---|
| Short products | [Free checker and regeneration instructions](notes/DESCENT.md) | The optional `--archives` run checks all 33 ZIP hashes, the original inputs and the saved enumeration stream. |
| Widths | [Proofs, checks and commands](notes/WIDTHS.md), [member hashes](code/widths/inputs.tsv) | Graphs and large thin products need 31Powers, Seven, Layers and Exterior. The residuals and 104-term obstruction run from Git. |
| Lifting | [Fox filters and generators](notes/RECONSTRUCTION.md) | Comparing the three projections to the originals uses Quintet. The small-input reconstructions can be run separately. |
| Standalone materials | [Widths and midpoint](../burnside-widths/INVENTORY.md) and [Nielsen](../abandonware/burnside-nielsen/INVENTORY.md) | Their manifests identify 20 external inputs, including the two NumPy archives. For thin17 and thin18 their hashes cover gzip files, while the member manifest above hashes decoded JSON. |

### Midpoint package

The [17 additional files](../burnside-widths/lean/finiteness/) are a
selection from the **116 Lean files** of `Burnside-Finiteness-checks.zip`.
Use the complete original package for a clean replay with its original
`Burnside.*` imports. The renamed `Burnside5.*` draft is a different
dependency tree. Read `PalindromeStep.lean`, `TwoPass.lean`,
`ResidualDefect.lean` and `Linear.lean` before the final
[BurnsideFiniteness.lean](../burnside-widths/lean/finiteness/BurnsideFiniteness.lean).
The archive reports a native `PC.rank_test` dependency in `Final.log`.
Its `replay.py` follows imports and can miss changes to input traces.
The separate Descent Lean archive also mentions a cached Reversal module.
Treat these build records as source reports until a fresh replay checks
the dependencies, trace inputs and axioms.
