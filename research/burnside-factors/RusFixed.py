# research/burnside-factors/RusFixed.py
"""codex-2127. Literal factorizations relative to one fixed signed relator."""
import argparse
import csv
from functools import lru_cache
from RusTrace import CAT, HERE


def inv(s):
    return s[::-1].swapcase()


def free(s):
    st = []
    for c in s:
        if st and st[-1] == c.swapcase():
            st.pop()
        else:
            st.append(c)
    return "".join(st)


def value(fs):
    return free("".join(h + u * n + inv(h) for h, u, n in fs))


def reverse(fs):
    return [(h, inv(u), n) for h, u, n in fs[::-1]]


def transport(h, fs):
    return [(free(h + a), u, n) for a, u, n in fs]


@lru_cache(None)
def peel(w):
    # w = value(fs) h c h^-1 in the free group.
    fs, h, c = [], "", free(w)
    while c:
        if c[0] == inv(c[-1]):
            h, c = free(h + c[0]), c[1:-1]
            continue
        if len(c) < 3:
            break
        i = next((i for i in range(len(c)) if (c+c)[i:i+3] == c[i]*3), None)
        if i is None:
            break
        h, c = free(h + c[:i]), c[i:] + c[:i]
        fs.append((h, c[0], 5))
        c = free(inv(c[0])*2 + c[3:])
    assert free(value(fs) + h + c + inv(h)) == free(w)
    return fs, h, c


@lru_cache(None)
def key(s):
    # No power substitution or exchange on a hypothesis.
    t = peel(s)[2]
    return min(d[i:]+d[:i] for d in (t, inv(t)) for i in range(len(d)))


def spell(s, k, swap):
    def letter(i, m):
        mark = "vw"[(i+swap) % 2]
        return mark*m if m <= 2 else inv(mark)*(5-m)
    return "".join(letter(i, k*int(x) % 5) for i, x in enumerate(s))


def rules():
    # The eight choices merely instantiate product identities.
    tape = {}
    for file in ("RusTrace.txt", "RusExtra.txt"):
        for line in (HERE/file).read_text().splitlines():
            for swap in (0, 1):
                for k in (1, 2, 3, 4):
                    u, v = (spell(w, k, swap) for w in line.split())
                    z = free(u + inv(v))
                    for target, pair in [(z, (u, inv(v))), (u, (z, v)), (v, (inv(z), u))]:
                        tape.setdefault((key(target), *map(key, pair)), pair)
    return tape


def fifth(s):
    return len(s) % 5 == 0 and s[:len(s)//5]*5 == s


def paths(source, tape):
    plan = {key(source): (1, 0, None)}
    for _, a, b in tape:
        for x in (a, b):
            if fifth(x):
                plan[x] = (0, 0, None)
    while True:
        changed = False
        for (z, a, b), pair in tape.items():
            if a in plan and b in plan:
                cost = (plan[a][0] + plan[b][0], 1+plan[a][1]+plan[b][1])
                if z not in plan or cost < plan[z][:2]:
                    plan[z] = (*cost, pair)
                    changed = True
        if not changed:
            return plan


def proofs(source, plan):
    @lru_cache(None)
    def derive(goal):
        s = key(goal)
        args = plan[s][2]
        if args:
            word = "".join(args)
            middle = derive(args[0]) + derive(args[1])
        elif fifth(s):
            word = s
            middle = [("",s[:len(s)//5],5)]
        else:
            word = source
            middle = [("",word,1)]
        prefix, g, t = peel(goal)
        fs, h, c = peel(word)
        core = reverse(fs) + middle
        for sign in [1, -1]:
            d = c if sign > 0 else inv(c)
            i = (d+d).find(t)
            if i < 0 or len(d) != len(t):
                continue
            if sign < 0:
                core = reverse(core)
            return prefix + transport(g + inv(d[:i]) + inv(h), core)
        raise AssertionError(goal)
    return derive


def expand(s):
    return s.translate(str.maketrans({"v":"ab","w":"ba","V":"BA","W":"AB"}))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", default=CAT)
    parser.add_argument("--show", nargs=2, type=int, metavar=("SOURCE","TARGET"))
    args = parser.parse_args()
    with open(args.csv) as f:
        rows = {int(r["catalogue_id"]): r for r in csv.DictReader(f)}
    words = {i:r["left_vw"] + inv(r["right_vw"]) for i,r in rows.items()}
    for i,w in words.items():
        assert expand(w) == rows[i]["signed_relator"]
    tape = rules()
    reached = {}
    shown = False
    for i,w in words.items():
        plan = paths(w, tape)
        derive = proofs(w, plan)
        reached[i] = {j for j,z in words.items() if key(z) in plan}
        for j in sorted(reached[i]):
            fs = derive(words[j])
            lifted = [(expand(h), expand(u), n) for h,u,n in fs]
            # Independent final check in F(a,b), with exactly the fixed source.
            rel = rows[i]["signed_relator"]
            assert all(n == 5 or (n == 1 and u in (rel,inv(rel))) for _,u,n in lifted)
            assert value(lifted) == free(rows[j]["signed_relator"])
            if args.show == [i,j]:
                shown = True
                print("relative copies", sum(n == 1 for _,_,n in fs),
                      "fifth powers", sum(n == 5 for _,_,n in fs))
                for h, u, n in lifted:
                    print(n, h or "-", u)
        derive.cache_clear()
    if args.show:
        if not shown:
            raise ValueError("This tape does not yield the requested implication")
        return
    total = sum(len(t)-1 for t in reached.values())
    assert total == 666
    print("Non-reflexive implications", total)
    swap = str.maketrans("abAB", "baBA")
    assert rows[2]["signed_relator"] == inv(rows[1]["signed_relator"].translate(swap))
    seeds = {1, 2, 29, 233, 1935, 1998, 2036, 27, 266, 1822, 1823, 1857, 1896}
    fixed = {i for i in rows if reached[i] & seeds}
    assert len(fixed) == 42
    print("Fixed pair criteria from these seeds", sorted(fixed))
    for i,targets in reached.items():
        equiv = {j for j in targets if i in reached[j]}
        if i == min(equiv) and len(targets)>1:
            print("Interchangeable",sorted(equiv),"also yield",sorted(targets-equiv))


if __name__ == "__main__":
    main()
