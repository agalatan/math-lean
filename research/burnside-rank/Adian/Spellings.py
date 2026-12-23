"""Emit the two ambient free words. Compare the encodings across replays."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
def read(name):
    return (here/name).read_text()
def inv(w):
    return w.swapcase()[::-1]
def reduce(w):
    a = []
    for c in w:
        if a and a[-1] == c.swapcase():
            a.pop()
        else:
            a.append(c)
    return ''.join(a)
alphabet = 'abcde'
p = q = ['ab','aba','abba']
for _ in range(2):
    p,q = ([p[i]+q[(i+1)%3]+p[(i+2)%3] for i in range(3)],
           [q[(i+2)%3]+p[(i+1)%3]+q[i] for i in range(3)])
marks = [reduce(w) for w in [p[1]+inv(p[0]), p[2]+inv(p[0]), *[p[0]+s for s in q]]]
assert list(map(len,marks)) == [50,54,54,54,54]
for c,m in zip(alphabet,marks):
    print(c, m)
lean = read('Audit2/Witness.lean').split('def testWord : F :=')[1].split('set_option')[0]
u = ''.join(alphabet[int(i)].upper() if sign=='true' else alphabet[int(i)]
            for i,sign in re.findall(r'mk ([0-4]) (true|false)',lean))
v = re.search("const longer='([a-eA-E]+)'",read('Word.mjs'))[1]
assert (len(u),len(v)) == (41,43)
assert "const w='"+u+"'" in read('Word.mjs')
for code in (u,v):
    for name in ('Depth12.inc','Direction.inc'):
        assert 'expand("'+code+'")' in read(name)
    print()
    print('Marked',len(code),code)
    w = reduce(''.join(marks[alphabet.index(c)] if c.islower()
                       else inv(marks[alphabet.index(c.lower())]) for c in code))
    print('Ambient freely reduced length',len(w))
    print(w)
