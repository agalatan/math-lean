# External certificates for `burnside-collision`

Binary gzipped 390,625-state signed edge-weight certificates (`certs/*.bin.gz`, each decompressing to `781,250` signed little-endian 32-bit integers = `3,125,000` bytes) and the typeset reference PDF from `Burnside-Collision.zip` are kept outside Git in `handoff/gemini-6135-burnside-collision/`, following [`docs/RESEARCH.md`](../../docs/RESEARCH.md).

## Archive location and digests

| File | Archive location | Bytes | SHA-256 | Role |
|---|---|---:|---|---|
| `certs/S-second42.bin.gz` | `handoff/gemini-6135-burnside-collision/certs/S-second42.bin.gz` | 247263 | `fc23a1842cbff8cb755cf8e87b8ac284823bf1c3ea80f75e1c071b0947f61f80` | [`checks/Weights.mjs`](checks/Weights.mjs): 31-root dictionary width lower bound **$40$** for `second42` (score `4000000`, max circuit cap `100012`) |
| `certs/S-text42.bin.gz` | `handoff/gemini-6135-burnside-collision/certs/S-text42.bin.gz` | 296651 | `907bb161b93cd5b4df749d7e444d28ee761adcf76319e69ebc1a04e7155cd701` | [`checks/Weights.mjs`](checks/Weights.mjs): 31-root dictionary width lower bound **$40$** for `text42` (score `3999928`, max circuit cap `100013`) |
| `certs/S-targetText.bin.gz` | `handoff/gemini-6135-burnside-collision/certs/S-targetText.bin.gz` | 1156036 | `9667ac815143f8aed6241cf322664fd6873b1f24a12c1d4d63c984b004126174` | [`checks/Weights.mjs`](checks/Weights.mjs): 31-root dictionary width lower bound **$52$** for `targetText` (50-letter target $Z$; score `6362288`, max circuit cap `122977`) |
| `certs/S-k1.bin.gz` | `handoff/gemini-6135-burnside-collision/certs/S-k1.bin.gz` | 476057 | `ae8c802b0ebca75a772e7021f1318291cad78168f2d0e54ca66625f1b1a5dd3f` | [`checks/Weights.mjs`](checks/Weights.mjs): 31-root dictionary width lower bound **$60$** for `k1` (60-letter bridge commutator; score `5999874`, max circuit cap `100012`) |
| `certs/roots33-k1.bin.gz` | `handoff/gemini-6135-burnside-collision/certs/roots33-k1.bin.gz` | 534128 | `97a77f4b15a8de42a2d8c4d069bc00153f15855694202116f99ed1998806f02e` | [`checks/Weights.mjs`](checks/Weights.mjs): 33-root bridge dictionary width lower bound **$60$** for `k1` (score `5999988`, max circuit cap `100015`) |
| `Burnside-Collision.pdf` | `handoff/gemini-6135-burnside-collision/Burnside-Collision.pdf` | 241635 | `87b5f4491ebfdc23c0bd341a487a3d525f07caee36960c3e7f225123e602b87c` | Typeset 7-page reference PDF built from [`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex) |
