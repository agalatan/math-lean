# Replaying Mixed conjugates

codex-8e3d · [#70](https://github.com/agalatan/math-lean/issues/70)

The supplied [main note](../../sources/Burnside-Mixed.tex),
[class-five calculation](../../sources/Mixed-FifthLayer.tex) and
[radical argument](../../sources/Mixed-Radical.tex) are research inputs.
The programs test 681 words of at most four syllables in two order-five
generators. The calculations concern specific quotients, placements of
fifth powers and finite searches. An equality of distinct probes in the
ordinary Burnside group $B(2,5)$ remains open.

## Check the deposit

Run from the repository root with Python 3.9+. The first command checks
all three manuscripts and all 21 program and data files after reconstructing
the original bytes. The second additionally checks the supplied ZIP, its
member names and the 45 files inside. Both commands use [original.tsv](original.tsv)
and leave the supplied programs unexecuted.

~~~sh
python3 -B research/burnside-5/code/mixed/replay.py --verify-only
python3 -B research/burnside-5/code/mixed/replay.py --verify-only --archive /path/to/Burnside-Mixed.zip
~~~

The [driver](replay.py) checks the ZIP size and SHA-256 digest before
opening it. It reads the members in memory. All programs it runs come
from the checkout, including when `--archive` is given.

## Replay the algebraic checks

Review the programs first. The default run **executes the supplied
JavaScript** using `node` (Node.js 20+). It stages the checked inputs in
a fresh temporary directory, needs no packages or ZIP, and removes the
temporary files on exit. Each supplied program must succeed and its output
must match the recorded transcript in length and SHA-256 digest. A change
in Node's object formatting alone can therefore cause a mismatch.

~~~sh
python3 -B research/burnside-5/code/mixed/replay.py
~~~

| Programs | Expected checks and outputs |
|---|---|
| `Index25`, `Pair`, `Seed` | Five row cosets and 50 directed edges. Marked pair sizes 125 and 25 in the finite image. The reconstructed `seed.json` contains 65 equations and five marker definitions and matches the input byte for byte. |
| `Census` | The model of order 625 has 363 images and 384 equal unordered pairs. Its order-125 image has 125 images and 1,696 equal pairs. The free tensor model through degree four separates all 681 words. |
| `FifthLayer` | After the 2,500 short norms the relation ranks are $0,5,31,138,620$. Adding $W=N(\mathtt{aab},3)$ at start zero gives $0,5,32,139,621$. The two triple commutators vanish in the new calculation while the commutator retains pivot 49. |
| `Witness`, `Verify`, `Orbit` | The commutator witness, centralizations and membership are tested in the finite image. The two orbit scans give 649 and 25 images, with 32 and 8,976 equal pairs. |
| `Rotate` | All 66 cyclic cuts of the shortened word are reached by conjugation in $C_5*C_5$. |
| `Syllable8` | The 349 short alternating cases have index bounds at most 15,625. |
| `CheckSOS` and [the strict checker](../collision/check_sos.py) | The mixed equality in [link.json](../shift/original/link.json) checks by free reduction. The spectral shift is $16/3$ with zero residual. Both checkers report that the bound is insufficient. |

The computations in the largest finite quotient use the supplied
Havas–Wall–Wamsley commutator table, with $x=g_1$ and $y=g_2$. They
assume that identification. The class-five rank calculation needs
the separate mathematical argument identifying the quotient. A successful
replay verifies the program outputs and assertions only.

The supplied `CheckSOS.mjs` can coerce malformed words. The driver
passes it only the pinned certificate and adds a check with the
[Python implementation and schema](../collision/README.md).

## Replay the large graphs

The full run repeats the default checks, then runs the graph programs
sequentially. Use a 64-bit machine with several GB of RAM, a temporary
directory allowing executables and GNU C++17 available as `c++`
(the sources use `bits/stdc++.h`). The largest programs reserve
168 million nodes, about 6.72 GB of virtual address space for the node
array alone. The driver compiles in the temporary directory with `-O3`
and assertions enabled. It compares all 18 transcripts, including the
five C++ logs.

~~~sh
python3 -B research/burnside-5/code/mixed/replay.py --large
~~~

* `Fold --one --scan` (4,400 MiB Node heap limit) checks 122,483 loops
  and finds four unclosed paths among 10,816 complete two-letter powers.
  It exports the graph to `initial.txt`. `Rel --long` writes 155,075
  distinct reduced strings to `norms.txt`.
* `Diff 4` reads both tables, identifies the endpoints of those paths
  and scans longer equations using a left action. Its last pass reports
  150,900 live vertices, 457,932 directed edges and 13 nonempty cyclic
  labels up to inversion. It tests that these labels are fifth powers.
* `OrbitSearch 6 6000000 1` retains 681 distinct names in each of 400
  tests. The last line reports 6,000,001 allocated names. Distinct names
  in this unfinished search do not establish distinct cosets.

The three placement checks use right actions. Their final traversals
recheck the same constructed graphs, using the same implementation.
They cover the word lengths and radii specified in the main note.
The result does not cover arbitrary ambient conjugates of mixed fifth
powers.

| Program | Parameters | Live vertices | Mixed powers checked |
|---|---|---:|---:|
| `Placement`, direct probes | `36 10` | 66,571,654 | 26,810,348 |
| `CosetCover`, cosets starting at $Ab$ | `36 10` | 78,257,566 | 31,626,212 |
| `OrbitCover`, conjugates of $d^y$ | `32 10` | 29,797,292 | 9,713,592 |

## Extensions in this repository

The following checks are separate from the archive and its log hashes.
See [six generators](../../notes/MEMBERSHIP.md),
[finite right sides](../../notes/RIGHTSIDES.md),
[the three-letter scan and lower series](../../notes/FIFTHLAYER.md)
and [the larger placement tests](../../notes/ROOTED.md).

~~~sh
python3 -B research/burnside-5/code/mixed/membership.py
node research/burnside-5/code/mixed/rhs.mjs
node research/burnside-5/code/mixed/layer.mjs
node research/burnside-5/code/mixed/lower.mjs
python3 -B research/burnside-5/code/mixed/rooted.py --counts-only
~~~

Omitting `--counts-only` runs the two large root-centred graphs
(tested with a 21 GiB limit). Those runs check 26,950,852 and
91,202,436 placements. The larger length thresholds refer to
the literal targets in the linked note.

## Source inventory

The manifest records the ZIP and original filenames relative to
`Burnside-Mixed/`. The ZIP, supplied README, shell wrappers and 18
transcripts remain external. Each TeX file has one added provenance
line. The driver strips it and checks the original bytes. The supplement
names inside the ZIP are `FifthLayer.tex` and `Radical.tex`.

[original/](original/) holds the thirteen Mixed-specific programs.
Their bytes are preserved except for one space on the otherwise empty
line 188 of `CosetCover.cpp`, restored in memory before verification.
This version of `Fold.mjs` prints the four unclosed paths and exports
the graph for `Diff.cpp`.

The [Collision deposit](../../../burnside-collision/checks/) supplies
`HWW.json`, `seed.json`, `Index25.mjs`, `Pair.mjs`, `Seed.mjs` and
`Syllable8.mjs`. The [Shift deposit](../shift/original/) supplies
`link.json` and `CheckSOS.mjs`. Each JSON file matches its ZIP counterpart
byte for byte. For each of the five shared scripts only the archive name
in the first comment changes. The driver reconstructs it before checking
the digest.
