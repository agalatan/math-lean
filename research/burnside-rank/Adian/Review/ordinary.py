"""Nonmetabelian Adian subgroup in B(2,5). Run with Python 3 and assertions enabled."""
from itertools import combinations
from collections import Counter

# F evaluates 4 degree-8 coefficients of the truncated augmentation algebra.
F = {"abbbaabb":1, "abbaabbb":-1, "aabbbabb":-1, "aabbabbb":1}
# Check F(prefix * P^5 * suffix) vanishes identically in all coefficients of P in I.
coeff = Counter()
for term, sign in F.items():
    for i,j,k,l,m,n in combinations(range(9),6):
        key = (term[:i], tuple(sorted((term[i:j], term[j:k], term[k:l], term[l:m], term[m:n]))), term[n:])
        coeff[key] += sign
assert len(coeff) == 83 and all(value == 0 for value in coeff.values())

# Compute F of the iterated commutator using only prefixes of these 4 words.
def inv(s):
    return s[::-1].swapcase()
def comm(u,v):
    return inv(u)+inv(v)+u+v
blocks = ['ab', 'aba', 'abba']*2
for _ in range(2):
    blocks = [''.join(blocks['abcABC'.index(c)] for c in w)
              for w in ['aBc','bCa','cAb','CbA','AcB','BaC']]
a,b,c,f,_,_ = blocks
b0,b1,b2 = b+inv(a), c+inv(a), a+f
w = comm(comm(b1,b0),comm(b2,b0))
def magnus_coeff(t):
    # For an inverse letter, multiply by (1+X)^(-1) via increasing-index recurrence.
    d = [1]+[0]*len(t)
    for letter in w:
        if letter.islower():
            for i in reversed(range(len(t))):
                if t[i] == letter: d[i+1] = (d[i+1]+d[i])%5
        else:
            for i in range(len(t)):
                if t[i] == letter.lower(): d[i+1] = (d[i+1]-d[i])%5
    return d[-1]
values = [magnus_coeff(t) for t in F]
assert values == [4,0,0,0] and sum(v*s for v,s in zip(values,F.values()))%5 == 4
print("F kills I-fifth ideal. On [[b1,b0],[b2,b0]] coefficients",values,"give F = 4 mod 5.")
