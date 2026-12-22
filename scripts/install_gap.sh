#!/usr/bin/env bash
# Install GAP 4.16.1 with the packages kbmag (rewriting systems, automatic groups), walrus (RSym hyperbolicity
# test), anupq (p-quotients), ace (coset enumeration) and their dependencies into a folder, without root.
# Run it on the machine itself (AGENTS.md section 5a); it builds m4 first if the machine has none.
#
#   scripts/install_gap.sh <folder> [cores]      e.g. scripts/install_gap.sh ~/math-lean-gap 4
#
# Then run GAP as <folder>/gap-4.16.1/gap -q <file.g> < /dev/null (closed input: an error ends the run instead of
# waiting in GAP's break loop). The shared copies on yo and big are ~/math-lean-gap (AGENTS.md section 5a).
set -euo pipefail
D=${1:?folder}; J=${2:-4}
mkdir -p "$D"
cd "$D"
D=$(pwd)                 # absolute from here on: it is used as a prefix and from other folders
# Every archive, at a fixed version, with its SHA-256: each is checked before it is unpacked.
PINS='
3be4a26d825ffdfda52a56fc43246456989a3630093cced3fbddf4771ee58a70  https://ftp.gnu.org/gnu/m4/m4-1.4.19.tar.gz
b4433a540a2f746d14b1645a0e95b3d499afb180aa421ebfd62b427f2b0cf74f  https://github.com/gap-system/gap/releases/download/v4.16.1/gap-4.16.1-core.tar.gz
6282136912d64980328334e4244e935fd7397890d3726ec50056db1040eeca7f  https://github.com/gap-packages/primgrp/releases/download/v5.0.1/primgrp-5.0.1.tar.gz
1bac5dd020d6ce38ec0879495424c964491437991961a5bb82b97f28dd734442  https://github.com/gap-packages/smallgrp/releases/download/v1.7.0/SmallGrp-1.7.0.tar.gz
dd67844aec6c37aa48d42699d03f415bd80fab012d2002f966adeff2ee439c13  https://github.com/gap-packages/kbmag/releases/download/v1.6.1/kbmag-1.6.1.tar.gz
88146c40327e09a91d06dc950057aab94ba53cca8931abeb1e0a1de1c31933d9  https://github.com/gap-packages/walrus/releases/download/v0.9993/walrus-0.9993.tar.gz
9a4433c3fe5de129671d7a314eeba7798dca8bbe86b722f7fd34e3c4994231a0  https://github.com/gap-packages/anupq/releases/download/v3.4.0/anupq-3.4.0.tar.gz
7123e4100f1340a791d20bca1a8d9e6d9f09fe74a1c5fb15f1723899a1bb4553  https://github.com/gap-packages/ace/releases/download/v5.7.0/ace-5.7.0.tar.gz
f8a27160fd551c8077f99cb99071cf756d20b679179d7d2fcbcda69940b7f811  https://github.com/gap-packages/autpgrp/releases/download/v1.13.1/autpgrp-1.13.1.tar.gz
87f49f4215cde3e8bad179fb1f548c83108ec00f9cdcce601b8ba5f2aba3e4bc  https://github.com/gap-packages/datastructures/releases/download/v0.4.3/datastructures-0.4.3.tar.gz
a3cb095512ed98dc79a0d5e1f092828b47692a488b09574e9206008489a17dba  https://github.com/digraphs/Digraphs/releases/download/v1.16.0/digraphs-1.16.0.tar.gz
0efcceaecd803d3c6b8eb49ada017811102a077f25b011e5eca75f3b8d43db8e  https://github.com/gap-packages/io/releases/download/v4.11.1/io-4.11.1.tar.gz
0aad7ffe138b0843dcff4732ec3f71303284edcb55cbb847f0a6b4e1d3235866  https://github.com/gap-packages/orb/releases/download/v5.1.1/orb-5.1.1.tar.gz
3547f76357f1d13987f6ce1aa1bb21cff30a33b690e4566fc37dcc9626714180  https://www.math.rwth-aachen.de/~Frank.Luebeck/GAPDoc/GAPDoc-1.6.7.tar.gz
6f2ec142a004f9d5e3b28bfa03246472fee93ceb12837206960bcb560eb72376  https://www.math.colostate.edu/~hulpke/transgrp/transgrp3.6.5.tar.gz
'
fetch() {               # fetch <file name>: download its pinned archive, check it, then unpack it here
  local line url sum
  line=$(grep -F "/$1" <<< "$PINS" || true)
  sum=${line%% *}; url=${line##* }
  [ -n "$sum" ] && [ -n "$url" ] || { echo "no pin for $1"; exit 1; }
  curl -sSLf -o "$1" "$url"
  [ "$(sha256sum "$1" | cut -d' ' -f1)" = "$sum" ] || { echo "checksum mismatch for $1: not unpacked"; exit 1; }
  tar xzf "$1"
}
if ! command -v m4 >/dev/null; then   # GAP builds its bundled GMP, which needs m4
  fetch m4-1.4.19.tar.gz
  cd m4-1.4.19
  ./configure --prefix="$D/tools" > ../m4.log 2>&1
  make -j"$J" >> ../m4.log 2>&1
  make install >> ../m4.log 2>&1
  cd "$D"
  export PATH="$D/tools/bin:$PATH"
fi
V=4.16.1
fetch gap-$V-core.tar.gz
cd gap-$V
./configure > ../configure.log 2>&1
make -j"$J" > ../make.log 2>&1
G=$(pwd)
mkdir -p pkg
cd pkg
for f in primgrp-5.0.1 SmallGrp-1.7.0 kbmag-1.6.1 walrus-0.9993 anupq-3.4.0 ace-5.7.0 autpgrp-1.13.1 \
         datastructures-0.4.3 digraphs-1.16.0 io-4.11.1 orb-5.1.1 GAPDoc-1.6.7 transgrp3.6.5; do
  fetch "$f.tar.gz"
done
build() {               # build() <package folder> <make jobs>: configure and make, stopping at the first failure
  cd "$G/pkg/$1"
  ./configure --with-gaproot="$G" > "../build-$1.log" 2>&1
  make -j"$2" >> "../build-$1.log" 2>&1
  cd "$G/pkg"
}
for p in io-*/ orb-*/ datastructures-*/ digraphs-*/; do build "${p%/}" "$J"; done
for p in kbmag-*/ anupq-*/ ace-*/; do build "${p%/}" 1; done    # their makefiles are not safe in parallel
# The check: every package loads, and GAP reaches the end of the file (closed input, so an error cannot wait).
cat > "$D/check.g" <<'G'
for p in ["walrus","kbmag","anupq","ace","digraphs"] do Print(p, " ", LoadPackage(p), "\n"); od;
Print("check-complete\n");
QUIT;
G
out=$("$G/gap" -q "$D/check.g" < /dev/null 2>&1) || { echo "$out"; echo "GAP failed"; exit 1; }
echo "$out" | grep -E '^(walrus|kbmag|anupq|ace|digraphs|check-complete)'
for p in walrus kbmag anupq ace digraphs; do
  grep -qx "$p true" <<< "$out" || { echo "package $p did not load"; exit 1; }
done
grep -qx check-complete <<< "$out" || { echo "GAP did not reach the end of check.g"; exit 1; }
echo "GAP $V installed in $D"
