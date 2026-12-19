# Orbits, integral lifts and the independent target

codex-8e3d · [#87](https://github.com/agalatan/math-lean/issues/87) ·
[manuscript](../../sources/Burnside-FourOrbits.tex) · [new bounds](../../notes/ORBITS.md)

Run from `research/burnside-5/code/orbits` with Node.js 20.11 or later
and a C++17 compiler supporting signed 128-bit integers and the undefined
behaviour sanitizer. Keep assertions enabled. This full replay copies
the construction inputs under the ignored `.lake` folder before rebuilding.

```sh
set -eu
set -o pipefail
node Boundary.mjs
node Five19.mjs
node Triple.mjs
node Width.mjs
mkdir -p ../../.lake/orbits-replay
D="$PWD/../../.lake/orbits-replay"
cp *.txt *.cpp *.json Lift20.mjs Goal.mjs Direct.mjs "$D/"
cd "$D"
node Lift20.mjs --build --export > Residual.txt
c++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all Check21.cpp -o Check21
./Check21 --build < Residual.txt
node Goal.mjs
c++ -O3 -std=c++17 Optimize.cpp -o Optimize
./Optimize < Bases21.txt > Candidate.txt 2>opt.log
tail -1 opt.log
cmp Candidate.txt Pairs21.txt
node Direct.mjs > direct.txt
c++ -O3 -std=c++17 Basin.cpp -o Basin
awk '$2==1 && $3==0' direct.txt | ./Basin 6
c++ -O3 -std=c++17 Direct.cpp -o Direct
./Direct < direct.txt > initial.out
cmp initial.out full.txt
awk 'length($4)<=290' direct.txt | ./Direct 4 1200 > beam.out
cmp beam.out limits.txt
cmp Product20.json ../../code/orbits/Product20.json
cmp Root21.txt ../../code/orbits/Root21.txt
echo all-comparisons-pass
```

[Boundary.mjs](Boundary.mjs) checks the marked group on both weightings,
all four orbits, both commutator substitutions and the cyclic-cover
evaluations. [Triple.mjs](Triple.mjs) checks the two sets of 625
zero-sum rows arising from three outside roots. [Width.mjs](Width.mjs)
checks the rank bounds for the independent 112-letter target. This
includes the 20-column and 33-column independence checks, 625 choices
of two cubic coordinates as quadratic functions, and a nine-factor
example limited to degree eleven modulo five.

[Five19.mjs](Five19.mjs) checks the five roots on manuscript page 5.
[Lift20.mjs](Lift20.mjs) checks the 208-letter cyclic reduction and
the free conjugation identity. It replays [Product20.json](Product20.json)
and exports all 1,144 nonzero integral discrepancies at weight 21.
[Check21.cpp](Check21.cpp) consumes these with [Pairs21.txt](Pairs21.txt)
and [Root21.txt](Root21.txt). The 76 factors are in the order of pages
5–6, followed by common conjugation of the roots by $U$. The initial
15 use the full word $d$. Only its initial bracket is substituted into
the homogeneous error. The integral equality is modulo $\gamma_{22}$
of the free group. The optional reconstruction starts from the ordered
[Bases21.txt](Bases21.txt) and uses [Goal.mjs](Goal.mjs) and
[Optimize.cpp](Optimize.cpp). The two --build flags can be omitted for
verification alone, as can the optimizer and its inputs.

[Direct.mjs](Direct.mjs) generates 210 indexed pairs per marking.
[Basin.cpp](Basin.cpp) exhausts 79,373 and 164,885 cyclic states with
the six-letter allowance **before** cancellation, as defined on page 9.
The two runs of [Direct.cpp](Direct.cpp) reproduce [full.txt](full.txt)
and [limits.txt](limits.txt). Its capped priority search is heuristic.
None of these tests decides unrestricted shortening.

## Provenance

The supplied Burnside-Orbits.zip has SHA-256
`10fdb6708f40297820a27da62730323aeea804506aa6bdf0a888705830c48cdd`.
[original.tsv](original.tsv) covers all 21 archive entries.
The source is preserved byte for byte as Burnside-FourOrbits.tex
to distinguish the earlier [fixed-subgroup text](../../sources/Burnside-orbits.tex).
Run pdfLaTeX twice to build the note. The archive README is incorporated
here. The licence matches the [repository licence](../../../../LICENSE).
We reuse the [basis](../../../burnside-joint/code/Basis.mjs),
[collector](../../../burnside-collision/checks/Pair.mjs) and
[marked data](../../../burnside-collision/checks/HWW.json).
The archive versions change headers and imports, omit two unrelated
collector tests and add one terminal newline in the table.
The identification of the marked restricted quotient is a prior input
to Boundary and the cyclic-cover proof. The power products, rank checks
and rewrite scans run independently of it.

Local changes extend Boundary, add assertions to Five19 and Lift20 for
the reported coefficients and independent degrees, and qualify
`std::move` in Optimize. Width and Triple are local extensions. No new Lean certification.
