"""Run python3 PairClasses.py < words.txt, where signed labels include F1,F2."""
import sys
from collections import Counter, defaultdict, deque

rows = dict(line.split() for line in sys.stdin)
assert __debug__ and sum(i.isdigit() for i in rows) == 89


def inverse(s):
    return s[::-1].swapcase()


def free(s):
    st = []
    for c in s:
        if st and st[-1] == c.swapcase():
            st.pop()
        else:
            st.append(c)
    return "".join(st)


def rotate(s, i):
    return s[i:]+s[:i]


def substitute(s, a, b):
    return s.translate(str.maketrans({"a":a, "b":b, "A":inverse(a), "B":inverse(b)}))


def cyclic(s):
    t = []
    for c in s:
        if t and t[-1] == c.swapcase():
            t.pop()
        elif t[-2:] == [c,c]:
            t[-2:] = [c.swapcase()]*2
        else:
            t.append(c)
    s = "".join(t)
    while len(s)>2 and s[0].lower()==s[-1].lower():
        if s[0]!=s[-1]:
            s = s[1:-1]
        elif s[1]==s[0]:
            s = s[2:-1]+s[-1].swapcase()*2
        elif s[-2]==s[-1]:
            s = s[1:-2]+s[-1].swapcase()*2
        else:
            break
    return s


# The map a -> AAB, b -> b has inverse a -> (ab)^2, b -> b in exponent five.
for name, sign, offset in [("266",-1,1), ("1822",1,40), ("1823",1,2), ("1857",1,6), ("1896",1,36)]:
    result = cyclic(substitute(rows[name],"AAB","b"))
    assert result == rotate(rows["F2"] if sign==1 else inverse(rows["F2"]),offset)
    print("Direct:",name,sign,offset)


s = cyclic(substitute(rows["27"],"AB","b"))
for offset, root in [(4,"AbAABA"),(21,"aBaaba")]:
    s = rotate(s, offset)
    assert s.startswith(root*3)
    s = cyclic(inverse(root)*2 + s[3*len(root):])
assert s == rotate(rows["F2"],4)
print("Two cubes: 27")


# In pair marks a=01, b=10, substitute the old marks 0=aB, 1=b.
# The resulting pair is a,baB. Undoing this gives exact targets up to rotation.
targets = {"F1":"ABaaBBaaBAbaBAbbAAbbABab", "F2":"aBAABBAABabABabbaabbaBAb"}
for i,(key,t) in enumerate(targets.items(),1):
    assert free(substitute(t,"a","baB")) == rotate(rows[key],i)


def pair(s):
    d = {"ab":"a","ba":"b","BA":"A","AB":"B"}
    return "".join(d[s[i:i+2]] for i in range(0,len(s),2))


def syllables(s):
    st = []
    for f, m in s:
        if st and st[-1][0]==f:
            m = (m+st.pop()[1])%5
        if m:
            st.append((f,m))
    while len(st)>1 and st[0][0]==st[-1][0]:
        f, m = st.pop()
        m = (m+st[0][1])%5
        if m:
            st[0] = (f,m)
        else:
            st.pop(0)
    assert len(st)>=2 and len(st)%2==0
    return tuple(m for f,m in st)


def canon(numbers):
    # All rotations, reversal, and a COMMON scaling of both pair marks.
    # Swap of the two marks is implicit in dropping the first letter's name.
    def normalized(t):
        k = pow(t[0],-1,5)
        return tuple(v*k%5 for v in t)
    return min(normalized(rotate(t,i)) for t in (numbers,numbers[::-1]) for i in range(len(t)))


def encode(word):
    return canon(syllables((c.lower(), 1 if c.islower() else 4) for c in word))


def neighbors(s):
    n = len(s)
    for m in range(2,n//2+1,2):
        for i in range(n):
            t = rotate(s,i)
            if t[:m] != t[m:2*m]:
                continue
            j = 2*m
            while j<min(n,5*m) and t[j]==t[j-m]:
                j += 1
            rest = [(k%2,5-t[k%m]) for k in range(5*m-1,j-1,-1)]
            rest += [(k%2,t[k]) for k in range(j,n)]
            u = canon(syllables(rest))
            if len(u)<=24:
                yield u,(i,m,j)


def survey(s):
    paths = {s:[]}
    queue = deque([s])
    while queue:
        v = queue.popleft()
        for u,step in neighbors(v):
            if u not in paths:
                paths[u] = paths[v]+[step]
                queue.append(u)
    return paths


def digits(s):
    return "".join(map(str,s))


classes = defaultdict(list)
for key,word in rows.items():
    if key.isdigit():
        classes[encode(pair(word))].append(int(key))
print("Initial classes",len(classes))
groups = defaultdict(list)
hits = defaultdict(list)
for s,ids in classes.items():
    paths = survey(s)
    for key,word in targets.items():
        if encode(word) in paths:
            hits[key] += ids
    best = min(paths,key=lambda r:(len(r),r))
    groups[best] += ids
    print("Route", ids, digits(s), "->", digits(best), paths[best])
for u,ids in sorted(groups.items()):
    print("Group",digits(u), len(ids), sorted(ids))
print("Representatives",len(groups))
assert len(groups)==16 and not hits['F1'] and sorted(hits['F2'])==[27,266,1822,1823,1857,1896]

import csv
with open('Catalogue.csv') as table:
    catalogue = list(csv.DictReader(table))
reps = {k: min(ids) for ids in groups.values() for k in ids}
assert reps == {int(r['catalogue_id']): int(r['representative_catalogue_id']) for r in catalogue}
assert sum(v == 1 for v in reps.values()) == 30
