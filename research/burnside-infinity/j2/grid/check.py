"""Direct Magnus expansion over F5, independent of the model in Lean."""
from itertools import product

literal = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'

def word(p, q, m):
    factors = []
    for j in range(5):
        g = 'B' * (p*j) + 'a' + 'b' * (q*j)
        factors.append(g + 'abAB' * m + g[::-1].swapcase())
    return ''.join(factors)

def coeffs(w, basis):
    # basis is prefix closed and sorted with longest words first.
    a = {s: int(not s) for s in basis}
    for letter in w:
        x = 'X' if letter.lower() == 'a' else 'Y'
        if letter.isupper():
            for s in reversed(basis):
                if s.endswith(x):
                    a[s] = (a[s] - a[s[:-1]]) % 5
        else:
            for s in basis:
                if s.endswith(x):
                    a[s] = (a[s] + a[s[:-1]]) % 5
    return {s: v for s, v in a.items() if v}

def check():
    basis = [''.join(t) for i in reversed(range(7)) for t in product('XY', repeat=i)]
    for w, k in [(word(1,3,1), 1), (literal, 2), ('a'+'b'*5+'A'+'B'*5, 1)]:
        row = coeffs(w, basis)
        assert row == {'': 1, 'XYYYYY': k, 'YYYYYX': 5-k}, row
        print(len(w), row)
    omega = {'YXYXYYYX': 1, 'YXYYYXYX': -1, 'YYXYXYYX': -1, 'YYXYYXYX': 1}
    prefixes = sorted({s[:i] for s in omega for i in range(9)}, key=len, reverse=True)
    for p,q,m in product(range(5), repeat=3):
        row = coeffs(word(p,q,m), prefixes)
        v = sum(row.get(s,0)*weight for s,weight in omega.items()) % 5
        assert v == 2*m*p*q*q*(p+q+m) % 5, (p,q,m,v)
        if (p,q) == (1,3):
            print('m =', m, 'omega =', v)
    print('All 125 evaluations passed.')

if __name__ == '__main__':
    check()
