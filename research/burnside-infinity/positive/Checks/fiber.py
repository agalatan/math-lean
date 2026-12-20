"""codex-2f29. Classify the entire HWW fibre through the length of U."""
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
U = 'bbbaabbbababbbaabbbababbaaabbababb'
V = 'ababbaaabbababbbaabbbababbbaa'
assert len(U)==34 and len(V)==29
padded = {V[:i]+c*5+V[i:] for i in range(len(V)+1) for c in 'ab'}
assert len(padded)==31 and U not in padded
rows = (Path(sys.argv[1]) if len(sys.argv)>1 else Path('Fiber.expected')).read_text().splitlines()
def fiber(r):
    w,n,colon,*xs=r.split()
    assert colon==':' and int(n)==len(w)
    assert len(set(xs))==len(xs)
    return w,set(xs)
assert list(map(fiber,rows)) == [
    (U, {U,V} | padded),
    (U[1:], {U[1:],'bbbb'+V}),
    (U[:-1], {U[:-1],V+'bbbb'}),
    (V, {V})
]
print('34 -> 33 spellings including U, V, 31 insertions')
print('33 prefix and suffix -> two spellings each, no shorter spelling')
print('29 -> one spelling')
