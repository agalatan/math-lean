"""Magnus coefficients over F_5 by a prefix recurrence. Python 3."""
from collections import Counter


def check(ok):
    if not ok:
        raise AssertionError("marked-word check failed")


def coeff(word, pattern):
    v = [1]+[0]*len(pattern)
    for c in word:
        steps = range(len(pattern))
        if c.islower():
            steps = reversed(steps)
        for i in steps:
            if c.lower() == pattern[i]:
                v[i+1] = (v[i+1]+(1 if c.islower() else -1)*v[i]) % 5
    return v[-1]


def spell(mark, word):
    result = ""
    for c in word:
        index = int(mark["abc".index(c.lower())])
        result += "y"*index + ("X" if c.isupper() else "x") + "Y"*index
    return result


def free_reduce(w):
    result = []
    for c in w:
        if result and result[-1] == c.swapcase():
            result.pop()
        else:
            result.append(c)
    return "".join(result)


def square_free(w):
    return all(w[i:i+k] != w[i+k:i+2*k] for k in range(1,len(w)//2+1)
               for i in range(len(w)-2*k+1))


patterns = ["xxxyxy", "xxyxxy"]
check(Counter(patterns[0]) == Counter(patterns[1]))
pairs = [Counter(zip(w,w[1:])) for w in patterns]
check(pairs[0] == pairs[1])
probe = "ABCAcabcACabcaCABCac"
check([coeff(spell("124",probe),p) for p in patterns] == [4,3])
for mark in ("124","142","012"):
    print(mark, [coeff(spell(mark,probe),p) for p in patterns])

check(probe == "ABC"+"Ac"+"abc"+"AC"+"abc"+"aC"+"ABC"+"ac")
substituted = "ed"+"Ac"+"ED"+"dbe"+"ED"+"aC"+"ed"+"DBE"
descending = "".join("abcde"[(3-i)%5]+"ABCDE"[-i%5] for i in range(5))
check(free_reduce(substituted) == "e"+descending+"E")
corrected = probe.translate(str.maketrans("bBcC","cCbB"))
u,v = corrected[:10],corrected[10:][::-1].swapcase()
check(u != v and square_free(u) and square_free(v))
check(spell("124",corrected) == spell("142",probe))
print("Corrected signed pair", u, v)
