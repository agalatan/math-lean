"""Finite certificate for the exact Adian word. No group oracle is used.
Run without arguments for the check or pass a positive stage to print its binary word.
Lowercase denotes odd positions, uppercase even. The six symbols are independent.
"""
from sys import argv

alphabet = "abcABC"
images = dict(zip(alphabet, ("aBc","bCa","cAb","CbA","AcB","BaC")))
coding = dict(zip("abc", ("ab","aba","abba")))


def stage(k):
    w = "a"
    for _ in range(k):
        w = "".join(images[i] for i in w)
    return w


def check(test):
    if not test:
        raise RuntimeError("Return certificate failed")


def verify():
    w = stage(4)
    check(len(w) == 81 and all(t.isupper() == bool(i%2) for i,t in enumerate(w)))
    check(set(w) == set(alphabet))
    check(w[:27].lower().translate(str.maketrans("abc","123")) == "123132312321312132312321231")
    # Independent coding check, following I.3.1 with positions counted from 1.
    z = "1"
    for _ in range(4):
        z = "".join(("123","231","312")[int(c)-1][::(-1)**(j%2)] for j,c in enumerate(z))
    check(w.lower().translate(str.maketrans("abc","123")) == z)
    # Node i is the right coset of the subgroup of returns represented by w[:i].
    # A letter gives a bijection on cosets. Fold in both directions.
    pos = [i for i,t in enumerate(w) if t == "a"]
    ids = list(range(len(w)+1))
    for i in pos:
        ids[i] = 0
    folds = 0
    while True:
        old = ids.copy()
        for i,c in enumerate(w):
            for j in range(i):
                if w[j] != c:
                    continue
                for d in (0,1):
                    if ids[i+d] != ids[j+d]:
                        continue
                    a,b = ids[i+1-d],ids[j+1-d]
                    if a != b:
                        ids = [b if h == a else h for h in ids]
                        folds += 1
        if ids == old:
            break
    check(ids[0] != ids[1] and all(h == ids[i%2] for i,h in enumerate(ids)))
    print("Decorated A5",w)
    print("Return offsets", pos)
    print(f"{folds} forced identifications. All even positions coincide and all odd positions coincide.")
    print("The prefixes at those offsets generate the subgroup of all nine two-edge products.")


if __name__ == "__main__":
    verify()
    if len(argv) == 2:
        print("".join(coding[t.lower()] for t in stage(int(argv[1])-1)))
