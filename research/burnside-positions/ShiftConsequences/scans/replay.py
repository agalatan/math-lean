"""codex-2f29. Regenerate eight one-equation scans. Default cap 4,096 per case."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ORIGINAL = "f75edc83e5f93d4cdc652f2a0d824675ca494c7a5731604a040d7a8e5ff65149"
ADAPTED = "f844c42f76a9ef0c7e6c30a613dfae96f7b966747185b09337c11bab5aaca110"
SMOKE = 4096


def verify(ok, reason):
    if not ok:
        raise ValueError(reason)


def cleanup(s):
    out = ""
    for c in s:
        if out and c.swapcase() == out[-1]:
            out = out[:-1]
        elif out.endswith(c+c):
            out = out[:-2]+c.swapcase()*2
        else:
            out += c
    return out


def rotations(w):
    return [w[i:]+w[:i] for i in range(len(w))]


def inverse(w):
    return w[::-1].swapcase()


def comm(x, y):
    return cleanup(inverse(x)+inverse(y)+x+y)


def shift(w, j):
    return "".join(chr((ord(c.lower())-97+j) % 5 + (97 if c.islower() else 65)) for c in w)


def collect(word):
    # Lowercase b before collection is the shift. After collection it is row 1.
    h, u = 0, ""
    for c in reversed(word):
        if c in "bB":
            h = (h + (1 if c == "b" else -1)) % 5
        else:
            u = shift(c, h) + u
    return h, cleanup(u)


def shortlex(s):
    return len(s), s


def canonical(w, mode):
    if mode == "norm":
        while w:
            new = min(map(cleanup, rotations(w)), key=shortlex)
            if new == w:
                break
            w = new
    else:
        verify(mode == "scan", "unknown mode")
        while len(w) > 1 and w[0].swapcase() == w[-1]:
            w = w[1:-1]
    return min(rotations(w)+rotations(inverse(w))) if w else ""


def generate(record):
    m, n = record["m"], record["n"]
    length = int(record["length"])
    verify(length in (2, 3) and set(m+n) <= set("abAB"), "invalid input marking")
    conjugate = cleanup(inverse(n)+m+n)
    A = comm(m, conjugate*2)
    q = cleanup(inverse(n)*2+m)
    h, qrow = collect(q)
    ha, arow = collect(A)
    hi, irow = collect(comm(A, q))
    verify(ha == hi == 0, "nonzero shift in A or I")
    loops = [arow] if h else [qrow, arow]

    def translates(w):
        return {canonical(shift(w, i), record["mode"]) for i in range(5)}

    rels = translates(irow)

    def visit(u):
        for d in range(5):
            rels.update(translates("".join(shift(u, j*d) for j in range(5))))
        if len(u) < length:
            for c in "abcdeABCDE":
                if c != u[-1].swapcase():
                    visit(u+c)

    visit("a")
    visit("A")
    rels.discard("")
    rels.update(c*5 for c in "ABCDE")
    verify(len(rels) == int(record["relators"]), "unexpected relator count")
    return (f"{len(loops)} {' '.join(loops)}\n"
            f"{len(rels)} {' '.join(sorted(rels, key=shortlex))}\n").encode("ascii")


# Exact driver used in the original runs. The input is reconstructed and hashed
# before use. Cases run in separate processes so the counter begins at zero.
DRIVER = '''
int main(int argc, char **argv){
    assert(argc==3);
    int limit=atoi(argv[1]); int seed=atoi(argv[2]);
    int n;cin>>n;vector<Word> sub;
    while(n-->0)sub.push_back(read_word());
    Relators r;
    cin>>n;
    for(int i=0;i<n;++i)r.add(read_word());
    Scan s;
    for(int i=0;i<10;i++)s.order.push_back((i%5)*2+i/5);
    if(seed>0)shuffle(s.order.begin(),s.order.end(),mt19937(seed));
    auto start=clock();
    const int live=s.run(r,limit,sub);
    cerr<<"bound "<<limit<<" seed "<<seed<<" rels "<<n<<" defined "<<s.nodes.size()-1<<" ident "<<s.identified<<" index "<<live<<" time "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
}'''


def source(root):
    path = root / "research/burnside-5/code/shear/PairedCover.cpp"
    raw = path.read_bytes()
    verify(sha256(raw).hexdigest() == ORIGINAL, f"source hash mismatch for {path}")
    src = raw.decode().split("int main()")[0]
    src = src.replace("int x=(ii%5)*2+(ii/5);", "int x=order[ii];")
    src = src.replace("struct Scan {", "struct Scan {\n    long long identified=0;\n    vector<int> order;")
    src = src.replace("if (a>b) swap(a,b);", "if (a>b) swap(a,b);\n            ++identified;")
    data = ("#include <random>\n#include <ctime>\n"+src+DRIVER).encode()
    verify(sha256(data).hexdigest() == ADAPTED, "adapted scan.cpp hash mismatch")
    return data


def run(binary, data, record, full):
    cap = int(record["cap"]) if full else SMOKE
    label = record["case"]
    p = subprocess.run([binary, str(cap), record["seed"]], input=data, capture_output=True, check=True)
    words = p.stderr.decode().split()
    verify(words[::2] == "bound seed rels defined ident index time".split(), f"{label} bad output")
    bound, seed, rels, defined, identified, index = map(int, words[1:-1:2])
    verify(bound == defined == cap and index == -1, f"{label} unexpected outcome {p.stderr!r}")
    verify(rels == int(record["relators"]) and seed == int(record["seed"]), f"{label} bad parameters")
    verify(0 <= identified < defined, f"{label} invalid count")
    if full:
        verify(identified == int(record["identified"]), f"{label} check std::shuffle implementation")
    print(f"{label:8} {rels:3} relators, {defined} names, {identified} identifications, capped",
          flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="math-lean checkout")
    parser.add_argument("--full", action="store_true", help="use original caps up to 65,000,000")
    parser.add_argument("--case", help="run one case, still verify every input")
    parser.add_argument("--cxx", default="c++", help="C++17 compiler")
    args = parser.parse_args()
    with Path(__file__).with_name("runs.tsv").open(encoding="ascii", newline="") as file:
        records = list(csv.DictReader(file, delimiter="\t"))
    verify(len(records) == len({r["case"] for r in records}) == 8, "expected eight cases")
    cases = []
    for r in records:
        verify(r["defined"] == r["cap"] and r["index"] == "-1", "invalid record")
        verify(0 < int(r["cap"]) <= 65000000 and 0 <= int(r["seed"]) <= 7, "invalid limit")
        data = generate(r)
        verify(sha256(data).hexdigest() == r["sha256"], f"{r['case']} input hash mismatch")
        if args.case is None or r["case"] == args.case:
            cases.append((r, data))
    verify(cases, "unknown case")
    with TemporaryDirectory() as work:
        cpp, binary = Path(work)/"scan.cpp", Path(work)/"scan"
        cpp.write_bytes(source(args.root))
        print("Verified 8 input hashes and both C++ hashes.")
        subprocess.run([args.cxx, "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        cpp, "-o", binary], check=True)
        for record, data in cases:
            run(binary, data, record, args.full)
    print("Original counts reproduced." if args.full else "Smoke tests only. Full scans skipped.")


if __name__ == "__main__":
    main()
