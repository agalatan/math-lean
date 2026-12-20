# External Archive Inventory (`handoff/`)

Per [`docs/RESEARCH.md`](../../docs/RESEARCH.md) (§"Text only"), binary archives, `.npz` matrices, compressed logs, and data or generated source files above `300 KB` stay outside the repository in the git-ignored local `handoff/` folders and are catalogued here with exact byte sizes, SHA-256 digests, and mathematical summaries.

## 1. `handoff/gemini-6135-burnside-downloads/` (`23` files, `35.89 MB` total)

Extracted during the `220`-file `~/Downloads` audit (`gemini-6135`, 19 December 2026) and verified against `handoff/gemini-6135-burnside-downloads/SHA256SUMS.json`.

| File | Bytes | SHA-256 | Contents & Mathematical Role |
|---|---:|---|---|
| `Burnside24.lean` | `1,462,456` | `fa79a0c350440c5ce1a4c9440a5856dda11ca67e069b630fe5895962440ac72c` | Standalone dense class-`13` width-`24` Lean 4 certificate module from the `Burnside-PositiveWords` / `TwentyFour` series (`> 300 KB`). |
| `Central-13-28.json` | `356,376` | `99e916a67ee7a3c64f55e7325d2ed17f13dec20fd7efb59e755e4772a9cc437b` | `28`-factor class-`13` central-discrepancy fifth-power product table. |
| `Compact-13-24.json` | `1,402,393` | `92b3eb5aee6b32800e0cfcae33b39eb499bafe90839e77f1fef523e250a99885` | Compact class-`13` width-`24` fifth-power elimination certificate table. |
| `Eighteen-products.json` | `3,176,878` | `06ced2481acc67225e683731e7f7ddba920972d0de0720eecf58b79ea8394c66` | Nilpotent fifth-power product data from `Burnside-Eighteen`. |
| `Factors.bin.z` | `4,041,875` | `f71b496f0e47df39026cf34b3e72f2514fb4d475a22d8564e285f4afc030fda3` | Compressed `626,552,794`-factor metabelian (`mod M'`) `31`-root representation of `text100` (`31Powers-Checks.zip`). |
| `Fifty-products.json` | `838,869` | `b234b3c1bbcf7d54baefc2964d892c4a4313d061fb91aa97442db6f73f655dea` | Nilpotent fifth-power recipes (`cyclicCover`, `simultaneous`) for the `50`-letter commutator `[c^-1 d, d^-1 q_4]`. |
| `Moments.npz` | `2,010,100` | `9942bf246c63d3ad69efd0943e4a46f2bc4bcbff52cfd5bdb2298e2b851325d0` | Exact PSD dual moment functional on `10,801` two-step indices (`65,737` labels in a `536`-dim class-`9` algebra quotient, `Burnside-Nielsen`) proving uncoupled 2-step SOS requires `alpha >= 2.50019999852 > 2`. |
| `Paths.npz` | `1,904,834` | `23a8a2ead73f7402fcc75edda92b9e0b5e440469ffc000c9ccec4c818444235d` | Exact PSD dual barrier (`Burnside-Nielsen`) proving separate complete 5th-power loop PSD blocks still force `alpha > 2.45 > 2`. |
| `Product-15-52.json` | `304,384` | `5c6585df8937f14ca09f185848a49edc7a65aa4f4dbbee8c74423d4604f9b0a7` | `52`-factor class-`15` fifth-power product certificate. |
| `Product-16-52.json` | `593,230` | `36bec68f62563a20e6c97c6d57d87f86241356415d5b3f71ccf5bffa83f0ce0f` | `52`-factor class-`16` fifth-power product certificate. |
| `Seventeen-products.json` | `1,538,903` | `a4bf751a64e0354606b33687ed803fd6eaafecb73e043bb07bb0c279b117b61c` | Nilpotent fifth-power product table from `Burnside-Seventeen`. |
| `omega.txt.gz` | `1,025,919` | `00ffa42d674d60f47cebc7126709e90e8bdfbb4a7e44c052f5b15e1c7299ad8b` | Gzipped `104,669,841`-syllable (`142.8 MB` uncompressed) single normal generator `Omega` of `K(B(2,5))` (`Burnside-one-sources.zip`). |
| `previous.bin.z` | `4,024,442` | `88ee1d45e3e5b1ed5f9b1c16638d157ee75cd50b72641b23623459e635833131` | Companion compressed lower-layer product archive for `31Powers-Checks` / `Layers-Checks`. |
| `thin10.json` | `47,801` | `d24cb3dc1cdc253efc02c521164c9e1f1e79d10a8c1c2809258efe9cceb116d1` | `290`-factor `31`-root product for `text100` in `F / gamma_11(F)` (class `10`, companion to `thin13..18`). |
| `thin11.json` | `110,048` | `a364e29c2622ec8361c066d4d8162129ece6ee8e17fe80856a5536d000af7363` | `722`-factor `31`-root product for `text100` in `F / gamma_12(F)` (class `11`, companion to `thin13..18`). |
| `thin12.json` | `244,768` | `c88eac17989bbe46bb4ba65973cb72b90cc3af0f7b525fca02c01b80a800812f` | `2,434`-factor `31`-root product for `text100` in `F / gamma_13(F)` (class `12`, companion to `thin13..18`). |
| `thin13.json` | `365,283` | `275e75cf0556d45cebaee1d37a1e52d73c235719f45378096b97c68ab6894377` | `5,162`-factor `31`-root product for `text100` in `F / gamma_14(F)` (class `13`). |
| `thin14.json` | `849,932` | `d58f38c9b7c60794c806d4b489808189b3a3f2964be33f97df08c2af1e69ebcd` | `10,888`-factor `31`-root product for `text100` in `F / gamma_15(F)` (class `14`). |
| `thin15.json` | `1,951,790` | `5df5933dd0a4ebce8fb60a51068aba509abde1adef9756901577d117c321865a` | `24,290`-factor `31`-root product for `text100` in `F / gamma_16(F)` (class `15`, `Exterior-Checks.zip`). |
| `thin16.json` | `3,757,602` | `8d064b6ae40ab7b940afe76039e94d19c963265d8c98c0d37717996a0c1c6d58` | `41,584`-factor `31`-root product for `text100` in `F / gamma_17(F)` (class `16`, `Seven-Checks.zip`). |
| `thin17.json.gz` | `1,847,671` | `b132acf2cbcbb921d42d43328f552ebc1b0603b1eabf67342dbd0d6cdd759a30` | Gzipped `83,706`-factor `31`-root product for `text100` in `F / gamma_18(F)` (class `17`, `Seven-Checks.zip`). |
| `thin18.json.gz` | `3,924,644` | `5263f10266bad10a0a135d2ec2e037b6928098c30345b5094d63434592ba9f58` | Gzipped `167,320`-factor `31`-root product for `text100` in `F / gamma_19(F)` (class `18`, `524,287` integer Magnus coefficients verified, nonzero degree-`19` discrepancy, `Layers-Checks.zip`). |
| `width.bin.z` | `1,114,522` | `f9d2b7f03d05997e2dda975caed99745a689ca8dfe17a65eaade1b3c6b1b6037` | Compressed width-lower-bound graph table from `31Powers-Checks` / `Burnside-Collision`. |

## 2. `handoff/gemini-6135-burnside-mixed/` (Companion Local Logs & Archive)

The reproducible C++17 algorithms and mathematics from `handoff/gemini-6135-burnside-mixed/` (`a_prime_explorer.mjs` and `a_prime_campaign.cpp`) are migrated directly into [`code/FiniteControlAndSynthesisAudit.cpp`](code/FiniteControlAndSynthesisAudit.cpp) (Part 3). The original zip archive and extended `(L=38, M=12)` droplet run log remain in `handoff/gemini-6135-burnside-mixed/`:

| File | Bytes | SHA-256 / Summary |
|---|---:|---|
| `Burnside-Mixed.zip` | `64,587` | `e6422c9ec89fdffa450ce0db96598681bc5e1a47faf79634b7352e8ad9940945` (`45` members; deposited separately under `research/burnside-mixed/`). |
| `coset_horizon_38_12.log` | `1,760` | Replay log of `CosetHorizon.cpp 38 12` (`215,124` half-roots, `242,961,884` allocated nodes, `25,811,663` merges, `217,150,221` live coset nodes at `radius 14`, `82,727,028` replayed mixed fifth-power placements, `4` power-only residuals `cdcdcdcdcd`, `DCDCDCDCDC`, `ccdcdcdcdcdC`, `cDCDCDCDCDCC`), extending `(L=36, M=10)` to `(L=38, M=12)` (`|m_i| >= 13`, `|m_i^5| >= 39`). |
