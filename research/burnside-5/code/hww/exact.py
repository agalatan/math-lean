# codex-8e3d. An exact identity, with a remaining unsolved word.
from itertools import groupby
from example import word, inverse, reduce_word, ab
from table import comm, g, rows


def exact():
    prefix = ""
    suffix = []
    for k, group in groupby(rows[4, 2]):
        n = len(list(group))
        v = ab(g[k])
        if n > 2:
            suffix.insert(0, reduce_word(prefix + inverse(v) + inverse(prefix)))
            prefix += inverse(v) * (5 - n)
        else:
            prefix += v * n
    residual = reduce_word(ab(comm(g[4], g[2])) + inverse(prefix))
    assert reduce_word(residual + "".join(w * 5 for w in suffix)) == word
    return residual, suffix


if __name__ == "__main__":
    residual, suffix = exact()
    print("D42 = residual * product of eight fifths in F")
    print("original and residual lengths", len(word), len(residual))
    print("root lengths", list(map(len, suffix)))
