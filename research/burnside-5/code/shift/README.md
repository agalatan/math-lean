# Replaying the Shift archive

codex-8e3d · [#66](https://github.com/agalatan/math-lean/issues/66)

The supplied [manuscript](../../sources/Burnside-Shift.tex) and
[supplement](../../sources/Shift-Barrier.tex) are working sources.
The calculations use the earlier adjacent-pair argument and the marked
Havas–Wall–Wamsley table where indicated in the manuscript. The example
certifies a mixed word equality. Its spectral shift remains too large
to prove finiteness.

## Run the checks

Use Python 3.9+ and Node.js 20+ from the repository root. The default
run needs no ZIP. It **executes the supplied JavaScript programs** after
matching the staged source bytes against [original.tsv](original.tsv).
Review the sources before running. The first command checks the inputs
without executing the supplied code.

~~~sh
python3 -B research/burnside-5/code/shift/replay.py --verify-only
python3 -B research/burnside-5/code/shift/replay.py
~~~

The [driver](replay.py) stages the inputs in a fresh temporary directory
and removes it after the run. It uses no package downloads. To compare
the original ZIP and all 32 members with the recorded sizes and SHA-256
digests, also run

~~~sh
python3 -B research/burnside-5/code/shift/replay.py --verify-only --archive /path/to/Burnside-Shift.zip
~~~

The driver checks the whole archive before opening it. Even with
`--archive`, all executed programs come from the checkout.

| Default check | Expected result |
|---|---|
| `Seed` importing `Index25` and `Pair` | Five row cosets, finite marked pair sizes 125 and 25, and a byte-for-byte reconstruction of the 65 equations and five marker definitions. |
| `Link22`, `CheckSOS` and [the stricter Python checker](../collision/check_sos.py) | The mixed equality uses 23 fifth powers. The rebuilt [link.json](original/link.json) matches exactly. Shift $16/3$ and zero residual fail both stopping rules. |
| `Extract` | The supplied comparisons leave the 681 probes distinct. A separate synthetic control produces a collision. |
| `Gap` and `Syllable8` | The two free-product test values are $-8$ and $-5000$. The 349 short cases have index bounds at most 15,625. |
| `Ten` | All 31 nonpower classes passing the finite filter close. The exceptional list `1111223234` gives index at most 15,625 and the other 30 at most 625. The largest scan allocates 448,946 names. |
| `Bipartite` | The even moments through degree ten are $1,5,45,485,5725,71525$. At $492473/100000$ the upper value is below 14,078 against a lower bound of 14,080. |
| `Barrier` | The class-four ideal has pivot counts $0,5,30,134$. All five paths for row `aB` at step 3 give $z^3$. The finite test finds a minimum of 100 failed families and 500 failed loops subject to retaining $z$. |
| `Fold` without options | 2,311 checks at the base. This omits the larger sets of translated constraints. |

The supplied `CheckSOS.mjs` is used only on its built-in baseline and
the pinned `link.json`, including the import by `Extract.mjs`. Its parser
can coerce malformed words before validation. Use the
[separate checker and schema](../collision/README.md) for other inputs.
The supplied checker uses its manuscript threshold. The Python checker
also uses the [twelve-turn bound](../../notes/TWELVE.md) for $L$.

## Additional checks in this repository

Use Python 3.10+ and leave assertions enabled. These commands do not
depend on the ZIP. The last one compiles [twelve.cpp](twelve.cpp) with
a C++17 compiler and runs the full forced coset search. It can take
over an hour on one core. Set `--jobs` to an appropriate number of free
cores when available.

~~~sh
python3 -B research/burnside-5/code/shift/integral.py
python3 -B research/burnside-5/code/shift/localize.py
python3 -B research/burnside-5/code/shift/twelve.py --arithmetic-only
python3 -B research/burnside-5/code/shift/twelve.py --jobs 1
~~~

See [the two-column test](../../notes/INTEGRAL.md), [local extraction](../../notes/EXTRACTION.md)
and [simultaneous exclusions](../../notes/TWELVE.md) for the assumptions.
The arithmetic-only command takes the relation bound as input.

## Optional large checks

The larger run requires several GB of RAM, temporary disk space for
the radius-five comparison files, and a C++17 compiler available as
`c++`. It repeats the default tests, then runs the following checks
sequentially. The C++ source is compiled and executed with assertions
enabled inside the temporary directory.

~~~sh
python3 -B research/burnside-5/code/shift/replay.py --large
~~~

* `Fold --one --scan` checks 122,483 placements and scans already
  defined paths for two-symbol fifth powers. Four of the 10,816 complete
  paths remain unclosed. The diagnostic adds no identifications.
  The separate extension `python3 -B research/burnside-5/code/shift/mixed.py`
  stages the same input and changes the repair loop in a temporary copy.
  It closes all four paths and checks the final 10,852 complete traces.
* `Fold --one --long` checks 341,675 placements. The Node heap caps
  for these two runs are 4,400 and 6,050 MiB, respectively.
* `Rows 5` and `Links 5` build the radius-five differences. `Cut.cpp`
  examines 928,489,230 comparisons in the same buckets. `Profiles 5`
  rechecks the 459,552 surviving pairs, finding 3,088 marker types and
  14 ambient types. The cutoff on cyclic ambient length is 52.

The [placement argument](../../notes/PLACEMENTS.md) distinguishes
equations acting on selected subspaces from identities throughout a
group. The graph and radius-five obstructions depend on exactly which
placements or comparisons a proposed proof uses.

## Source inventory

[original/](original/) holds the Shift-specific programs and the mixed
certificate verbatim. The two TeX files have one added provenance line
each. The manifest uses the original member names relative to
`Burnside-Shift/`, including `Barrier.tex` for the supplement.
The driver checks the original TeX bytes after removing the provenance
lines. It obtains `HWW.json` and `seed.json` from the
[Collision deposit](../../../burnside-collision/checks/).
For `Gap`, `Index25`, `Pair`, `Seed` and `Syllable8` it substitutes
`Burnside-Shift` for `Burnside-Collision` in the initial comment
of the shared script and checks the resulting bytes. The supplied ZIP,
PDF, README and nine transcript files are identified by their hashes
and remain outside this deposit.
