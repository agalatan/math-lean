"""Direct checks of the three-coefficient obstruction, independent of Lean."""
from itertools import combinations, product

assert __debug__
J2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert len(J2) == 42
words = ['XYYXYYY', 'XXYYYYY', 'XXXXXXY']
# The inverse series is computed in one variable.
P = [1, 1, 3, 1, 4, 0, 0, 0]
Q = [1]
for n in range(1,8):
    Q.append(-sum(P[i]*Q[n-i] for i in range(1,n+1)) % 5)
assert [sum(P[i]*Q[j-i] for i in range(j+1))%5 for j in range(8)] == [1]+[0]*7

def root_coeff(w, pattern, a, b):
    # The j-th cell is the coefficient of pattern[:j] after a prefix of w.
    state = [1]+[0]*len(pattern)
    for c in w:
        linear = a if c.lower()=='a' else b
        series = P if c.islower() else Q
        new = state.copy()
        for i,v in enumerate(state):
            for j in range(i+1,len(state)):
                v = v*linear[int(pattern[j-1]=='Y')] % 5
                new[j] = (new[j] + v*series[j-i]) % 5
        state = new
    return state[-1]

def axes(i,j):
    def annihilator(k):
        return (1,0) if k==5 else ((-k)%5,1)
    ax,bx = annihilator(i)
    ay,by = annihilator(j)
    assert (ax*by-bx*ay)%5
    return (ax,ay),(bx,by)

for i,j in [(5,k) for k in range(5)] + list(combinations(range(5),2)):
    a,b = axes(i,j)
    x,y,z = [root_coeff(J2,t,a,b) for t in words]
    val = (x-y+z)%5
    print('axes',i,j,'coefficients',x,y,z,'test',val)
    assert val == (2 if i==5 else -(i-j)**2%5)

def bracket(s,t):
    out = {}
    for u,x in s.items():
        for v,y in t.items():
            out[u+v] = out.get(u+v,0)+x*y
            out[v+u] = out.get(v+u,0)-x*y
    return out

X,Y = {'X':1},{'Y':1}
C = bracket(X,Y)
D,E = bracket(X,C),bracket(Y,C)

def coeff(terms,pattern):
    value = 1
    for term in terms:
        n = len(next(iter(term)))
        value *= term.get(pattern[:n],0)
        pattern = pattern[n:]
    assert pattern == ''
    return value

def sym(L,T):
    # One cubic slot or two quadratic slots, summing over each placement once.
    total = 0
    for slots in combinations(range(5),2 if T==C else 1):
        terms = [T if j in slots else L for j in range(5)]
        x,y,z = [coeff(terms,t) for t in words]
        total += x-y+z
    return total%5

for p,q in product(range(5),repeat=2):
    L = {'X':p,'Y':q}
    assert [sym(L,T) for T in (D,E,C)] == [(p**4-q**4)%5,0,0]
print('Checked all 25 linear terms and all three tensor types.')

a,b = (1,0),(0,1)
for n in range(1,6):
    for letters in product('XY',repeat=n):
        assert root_coeff(J2,''.join(letters),a,b)==0
print('All 62 nonconstant coefficients of J2 through degree 5 vanish.')

# Independent check. Enumerate the degree <= 3 states reachable under
# multiplication by P(X), P(Y), without using the Lie decomposition.
basis = [''.join(t) for i in range(4) for t in product('XY',repeat=i)]
def append(state,ch):
    v=dict(zip(basis,state))
    return tuple(sum(v[s[:j]]*P[len(s)-j] for j in range(len(s)+1)
                     if s[j:]==ch*(len(s)-j))%5 for s in basis)
initial = (1,)+(0,)*14
seen = {initial}
queue = [initial]
for s in queue:
    for letter in 'XY':
        r = append(s,letter)
        if r not in seen:
            seen.add(r)
            queue.append(r)
assert len(queue)==3125
def fifth(v,u):
    # All decompositions of 7 as a sum of five positive integers.
    ret=0
    for p in combinations(range(1,7),4):
        idx=(0,)+p+(7,)
        t=1
        for i in range(5):
            t*=v[u[idx[i]:idx[i+1]]]
        ret+=t
    return ret%5
count=0
for s in queue:
    v=dict(zip(basis,s))
    if (v['X']==0)==(v['Y']==0):
        x,y,z=[fifth(v,t) for t in words]
        assert (x-y+z)%5==0
        count+=1
print('Checked all',count,'allowed states among',len(queue),'reachable degree-three prefixes.')
