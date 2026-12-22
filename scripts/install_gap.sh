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
if ! command -v m4 >/dev/null; then   # GAP builds its bundled GMP, which needs m4
  curl -sSL https://ftp.gnu.org/gnu/m4/m4-1.4.19.tar.gz | tar xz
  cd m4-1.4.19
  ./configure --prefix="$D/tools" > ../m4.log 2>&1
  make -j"$J" >> ../m4.log 2>&1
  make install >> ../m4.log 2>&1
  cd "$D"
  export PATH="$D/tools/bin:$PATH"
fi
V=4.16.1
curl -sSL -o gap-core.tar.gz https://github.com/gap-system/gap/releases/download/v$V/gap-$V-core.tar.gz
curl -sSL -o gap-core.tar.gz.sha256 https://github.com/gap-system/gap/releases/download/v$V/gap-$V-core.tar.gz.sha256
[ "$(sha256sum gap-core.tar.gz | cut -d' ' -f1)" = "$(cut -c1-64 gap-core.tar.gz.sha256)" ] || { echo "checksum mismatch"; exit 1; }
tar xzf gap-core.tar.gz
cd gap-$V
./configure > ../configure.log 2>&1
make -j"$J" > ../make.log 2>&1
G=$(pwd)
mkdir -p pkg
cd pkg
latest() { curl -s "https://api.github.com/repos/$1/releases/latest" | grep -oE 'https://[^"]+\.tar\.gz' | grep -v sha | head -1; }
for r in gap-packages/primgrp gap-packages/smallgrp gap-packages/kbmag gap-packages/walrus gap-packages/anupq \
         gap-packages/ace gap-packages/autpgrp gap-packages/datastructures digraphs/Digraphs gap-packages/io gap-packages/orb; do
  u=$(latest "$r"); echo "$r $u"; curl -sSL "$u" | tar xz 2>/dev/null
done
curl -sSL https://www.math.rwth-aachen.de/~Frank.Luebeck/GAPDoc/GAPDoc-1.6.7.tar.gz | tar xz 2>/dev/null
u=$(curl -s https://raw.githubusercontent.com/gap-system/PackageDistro/main/packages/transgrp/meta.json | grep -oE '"ArchiveURL": *"[^"]+"' | cut -d'"' -f4)
curl -sSL "$u.tar.gz" | tar xz 2>/dev/null
build() {               # build() <package folder> <make jobs>: configure and make, stopping at the first failure
  cd "$G/pkg/$1"
  ./configure --with-gaproot="$G" > "../build-$1.log" 2>&1
  make -j"$2" >> "../build-$1.log" 2>&1
  cd "$G/pkg"
}
for p in io-* orb-* datastructures-* digraphs-*; do build "$p" "$J"; done
for p in kbmag-* anupq-* ace-*; do build "$p" 1; done    # their makefiles are not safe in parallel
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
