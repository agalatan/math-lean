"""codex-2f29. Reuse the merged B38 enumerator for an independent replay."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(sys.argv[1]).resolve()
source = ROOT / "research/burnside-schreier/code/TwistCosetProbe.cpp"
digest = "bd6f0f5e3a355540304adf67db44664c21e523aaab710cada2f30f957c1de0d1"
if sha256(source.read_bytes()).hexdigest() != digest:
    raise RuntimeError("Use the TwistCosetProbe.cpp revision at 7012601")

# Keep the row powers, relator canonicalization, enumeration and final checks.
# Replace the B38 inputs. Omit the abelian-action check specific to B38.
s = source.read_text()
a = s.index("    auto c0 = comm_word(x0, w0);")
b = s.index("    // Enumerate freely", a)
s = s[:a] + """
    // Rows.first, Rows.crossed and Rows.same in Rows.lean.
    (void)x0;
    (void)w0;
    std::vector<std::string> defects = {"BDEadADAedba"};
    if (mode == 1) defects.push_back("dBaCEBaDee");
    if (mode == 2) defects.push_back("caeDAdadEACD");
    for (const auto& str : defects)
        for (int j = 0; j < 5; ++j)
            rels.push_back(shift_word(parse_word(str), j));

""" + s[b:]
s = s.replace("static std::vector<int> comm_word", "static int mode;\n[[maybe_unused]] static std::vector<int> comm_word")
a = s.index("        // Also verify directly")
b = s.index("    double secs", a)
s = s[:a] + "    }\n" + s[b:]
s = s[:s.index("int main(")] + """
int main(int argc, char** argv) {
    assert(argc == 4);
    mode = std::atoi(argv[1]);
    int depth = std::atoi(argv[2]), cap = std::atoi(argv[3]);
    const auto r = run_enumerator("S65", "a", "ADAedb", depth, cap, false);
    if (mode == 1) assert(r.closed && r.live_cosets == 125);
    if (mode == 2) assert(r.closed && r.live_cosets == 625);
}
"""

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "Probe.cpp"
    binary = Path(tmp) / "Probe"
    path.write_text(s)
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                    str(path), "-o", str(binary)], check=True)
    jobs = [(1, 3, 5_000_000), (2, 3, 9_000_000)]
    if sys.argv[2:] == ["--single"]:
        jobs = [(0, 2, 30_000_000), (0, 3, 26_000_000), (0, 4, 3_000_000)]
    elif sys.argv[2:]:
        raise SystemExit("Run python3 -B Replay.py ROOT [--single]")
    for job in jobs:
        subprocess.run([str(binary), *map(str, job)], check=True)
