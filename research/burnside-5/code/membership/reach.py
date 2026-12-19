"""Membership reach test. codex-8e3d, #72. GNU C++17 and 64-bit size_t."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay import verified_inputs

L, FIFTH = 15, 42


def prepared():
    inputs, _ = verified_inputs(None)
    src = inputs["Bound.cpp"].decode()
    for before, after in [
        ("unsigned b:25,v:7;", "unsigned b,v;"),
        ("sizeof(E)==4", "sizeof(E)==8"),
        ("33554400", "118000000"),
        ("33554395", "117999995"),
    ]:
        assert src.count(before) == 1
        src = src.replace(before, after)
    assert sha256(src.encode()).hexdigest() == "e0bcb213e327c41a65f23b1486abb67f0eafd70b23860b75582974c4a52c9686"
    return src


def counts():
    # Normal words by length in C5*C5, refined by number of x letters.
    # State is (last generator, run length, x count). Switching gives two signs.
    counts_by_length = [1]
    states = {(None, 0, 0): 1}
    extra = 0
    for _ in range(max(L, (FIFTH-10)//2)):
        nxt = {}
        for (prev, run, n), count in states.items():
            for gen in "xy":
                if gen == prev and run == 2:
                    continue
                key = (gen, run+1 if gen == prev else 1, n+(gen == "x"))
                nxt[key] = nxt.get(key, 0) + (1 if gen == prev else 2)*count
        states = nxt
        if len(counts_by_length) <= L:
            extra += sum(c for (_, _, n), c in states.items() if n > 6)
        counts_by_length.append(sum(states.values()))
    bounded = sum((counts_by_length[i] - (4 if i == 2 else 0))//2 *
                  sum(counts_by_length[:1+(FIFTH-5*i)//2]) for i in range(2, FIFTH//5+1))
    one, two = 10, 0
    rows = []
    for _ in range(6):
        rows.append((one+two)*5//2)
        one, two = 8*(one+two), one
    assert (sum(rows), extra, bounded) == (1588050, 6843904, 122939984)
    print("Rows", rows, "additional", extra, "bounded conjugates", bounded, flush=True)
    return rows, extra, bounded


def verify(output):
    rows, extra, bounded = counts()
    lines = output.splitlines()
    for i, count in enumerate(rows, 1):
        assert f"replay {i} -1 1 {count}" in lines
    assert f"extra ordinary rooted checks {extra}" in lines
    assert f"replay bounded conjugates {bounded}" in lines
    assert f"independent replay {sum(rows)+extra} powers, 0 residuals" in lines
    assert any("live 51338993 labels 41 residuals 0" in s for s in lines)
    print("Verified", sum(rows)+extra+bounded, "placement tests.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts-only", action="store_true")
    src = prepared()
    if parser.parse_args().counts_only:
        counts()
    else:
        with TemporaryDirectory(prefix="math-lean-codex-8e3d-reach-") as tmp:
            cpp = Path(tmp) / "wider.cpp"
            exe = Path(tmp) / "wider"
            cpp.write_text(src)
            subprocess.run(["c++", "-std=c++17", "-O3", "-UNDEBUG", str(cpp), "-o", str(exe)], check=True)
            out = subprocess.check_output([str(exe), str(L), str(FIFTH)] + ["-1"]*6, text=True)
            print(out)
            verify(out)
