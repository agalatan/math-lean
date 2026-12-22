"""codex-8e3d, #499. Check the word identities in TwoTests.md."""

from itertools import product
from FourRuns import inv, power, red, sub


def palindrome():
    # Coordinates x = s = ab, y = t = b, so a = xY. Only x^5=y^5=1
    # are used when asserting equalities here.
    s,t = "x","y"
    a,b = "xY","y"
    S,A = inv(s),inv(a)
    r = red(s+t+s)
    assert red(a+b) == s
    first = (s,A)
    second = (s*2,red(A+S))
    assert tuple(red(w+S) for w in [s*2,b]) == first
    assert tuple(red(w+S) for w in [S*2,b+S]) == second
    assert tuple(red(w+b) for w in [A+inv(b),a]) == first[::-1]
    assert tuple(red(w+s*3) for w in [S,b]) == second
    g = red(s*2+a)
    assert tuple(red(w+g) for w in second) == (inv(b),red(b+a))

    def exchange(w):
        return red(g+sub(w,b+a,a)+inv(g))

    assert exchange(s) == s and exchange(r) == inv(r)
    assert red(S+r+S) == t
    assert red(S+r) == t+s and red(r+S) == s+t
    assert red(S+r+S) == b and red(s+inv(b)) == a

    # All good words needed at p,q are powers of two-run words.
    good = set()
    for i,j,k in product(range(-2,3), repeat=3):
        for c,d in [(a,b),(b,a)]:
            good.add(red(power(red(power(c,i)+power(d,j)),k)))
    rows = [
        (t, "", first, first[::-1]),
        (t, S, first, second[::-1]),
        (t+s, "", second, first[::-1]),
        (t+s, S, first, first[::-1]),
    ]
    steps = set()
    for p,q,(u,v),(i,j) in rows:
        assert red(i+inv(q)+u) == p
        assert {red(u+inv(p)), red(v+inv(p)),
                red(i+inv(q)), red(j+inv(q))} <= good
        step = red(inv(q)+p)
        assert red(i+step) == red(p+inv(u)+p)
        steps.add(step)
    assert steps == {t,s+t,t+s,r}
    steps.add(s)
    steps |= {exchange(w) for w in steps}
    steps |= {inv(w) for w in steps}
    assert {sub(w,S,r) for w in ["x","y","xy","xY","Xy","xyx"]} <= steps
    print("Both brackets, four opposite pairs, exchange and six tests verified.")


def placements():
    # Consecutive brackets, shift of D_i, reversal of the line.
    z = "Yxy"
    for i in range(5):
        word = power("x",i)+"y"
        assert red(word+z) == power("x",i+1)+"y"
        assert red(power(z,i)+"Y") == inv(power("x",-i)+"y")
        for j in [-1,0,1]:
            assert red(power("x",i+j)+"y"+inv(word)) == power("x",j)
        assert red(sub("y","x",power("x",i)+"y")) == word
    # Return to the four-word criterion.
    s,t = "xy","Y"
    assert red(s+t) == "x" and red(t+s) == "Yxy"
    assert red(t+s) == z
    # Reflection on the axes.
    tests = {"x","xy"}
    assert tests | {sub(w,"y","x") for w in tests} == {"x","y","xy","yx"}
    print("Line, brackets, four-word placement and axis reflection verified.")


if __name__ == "__main__":
    palindrome()
    placements()
