"""Check the rank-three joins and the two tails used in OneStep.md."""

def red(*ws):
    out=[]
    for w in ws:
        for c,i in w:
            if out and out[-1][0]==c: i+=out.pop()[1]
            if i%5: out.append((c,i%5))
    return tuple(out)
def inv(w):
    return tuple((c,5-i) for c,i in reversed(w))
def pw(w,k):
    return red(*([w if k>=0 else inv(w)]*abs(k)))
def a(i): return (('a', i%5),)
def b(i): return (('b', i%5),)
X=red(a(1),b(1),a(1))
Y=red(b(-2),a(2),b(-2))
A=red(X,pw(Y,-2),pw(X,2),pw(Y,-2),pw(X,2),inv(Y))
C=red(inv(Y),pw(X,-2),pw(Y,-2),pw(X,-2),pw(Y,-2),inv(X))
x=red(A,inv(C))
g=red(a(2),b(1))
y=red(inv(g),x,g)
def loss(v,w):
    return len(v)+len(w)-len(red(v,w))
U=pw(g,5)
marks=(x,inv(x),y,inv(y),U,inv(U))
lengths = [len(w) for w in marks]
matrix = [[loss(v, w) for w in marks] for v in marks]
assert lengths == [52, 52, 55, 55, 10, 10]
assert matrix == [
    [0, 104, 1, 1, 0, 1],
    [104, 0, 0, 0, 1, 0],
    [0, 1, 3, 110, 0, 5],
    [0, 1, 110, 3, 0, 3],
    [0, 1, 3, 5, 0, 20],
    [1, 0, 0, 0, 20, 0],
]
for j, row in enumerate(matrix):
    assert max(n for k, n in enumerate(row) if k != (j ^ 1)) <= 5
print("Lengths", lengths)
for row in matrix:
    print(*row)
for c in "ab":
    for i in (1, 2):
        q = pw(red(a(1), b(i)) if c == "b" else red(b(i), a(4)), 5)
        stem = red(q, a(-2))
        losses = [loss(stem, v) for v in marks]
        assert len(stem) == (11 if c == "b" else 10)
        assert losses == [1, 0, 0, 0, 3 if c == "b" else 1, 0]
        assert max(loss(v, inv(stem)) for v in marks) <= 3
        print("Tail", c, i, len(stem), losses)
