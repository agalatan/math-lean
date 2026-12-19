# Proof inputs and scope

The active proof tree uses the current modular versions of the Burnside reductions, the five-direction calculation and the shear identities. It omits duplicate snapshots, scratch probes, alternative root lists for superseded bounds, and the large inline compact certificate. The 24-root dense calculation remains in [Width24.lean](../../burnside-5/Burnside5/Core/Width24.lean). Earlier variants are discussed in the [manuscripts](MANUSCRIPTS.md).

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
| [Products.txt](../../burnside-5/data/Products.txt) | 251358 | `95eea94ca2638b5cbeee2c489faaecdd7048955f027af2c13db7e3ef5dccbd02` |
| [cache.txt](../../burnside-5/data/cache.txt) | 199054 | `b3f692a1c75b51a8ef8b0feae3dd5d1ef7da0aaf4821f6d3866129b160016bdb` |
| [central.txt](../../burnside-5/data/central.txt) | 2871 | `2d915c4265c9768d690c22af7b6e689a51c7e299005ffd84754c34e86fa0a51f` |
| [Product-13-24.json](../../burnside-5/data/directions/Product-13-24.json) | 100951 | `ce3945161b834955667c1b88e71bbb9d5dca3140ba3306f191d2f0ad773a0f2a` |
| [Product-14-41.json](../../burnside-5/data/directions/Product-14-41.json) | 185933 | `7345445f9ff43993f315035229636dc4dcd197563fdde47b1809c40188b6abc1` |

## Alternative certificate outside the build

- `Burnside-TwentyFour-checks.zip`, member ending in `Compact-13-24.json`, 1402393 bytes, SHA-256 `92b3eb5aee6b32800e0cfcae33b39eb499bafe90839e77f1fef523e250a99885`
- `Burnside-TwentyFour-checks.zip`, member ending in `Compact24.lean`, 1407930 bytes, SHA-256 `13c2107b3e8aa4f7d0502beb62357f484fa78ca30ac12c066305972500db5bf2`
