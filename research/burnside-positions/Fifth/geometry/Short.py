"""Finite fifth-power support check in C5*C5. Uppercase letters mean inverses."""
from itertools import groupby

def inv(w):
    return w[::-1].swapcase()

def power(w,i):
    return w*i if i>=0 else inv(w)*(-i)

def reduce(w):
    stack=[]
    for c in w:
        x=1 if c.islower() else -1
        if stack and stack[-1][0]==c.lower():
            x+=stack.pop()[1]
        x=(x+2)%5-2
        if x:
            stack.append((c.lower(),x))
    return ''.join(power(c,x) for c,x in stack)

def syllables(w):
    return tuple(''.join(ls) for _,ls in groupby(w,key=str.lower))

def rotations(w):
    return [w[i:]+w[:i] for i in range(len(w))]

def canonical(w):
    w=reduce(w)
    while len(w)>1 and w[0].lower()==w[-1].lower():
        runs=syllables(w)
        if len(runs)==1:
            break
        w=reduce(''.join(runs[1:]+runs[:1]))
    runs=syllables(w)
    return min(''.join(z) for z in rotations(runs)+rotations(syllables(inv(w)))) if runs else ''

x='AA'
u=x+'BB'
words={'u':u}
for i in [-2,-1,0,1,2]:
    z=power(u,i)+x
    words[f'z{i}']=z
    words[f'q{i}']=z*2+u
    words[f'e{i}']=z*2+u*2
    words[f'f{i}']=z*2+(z+u)*2
    for j in [-2,-1,0,1,2]:
        y=power(z,j)+u
        words[f'h{i},{j}']=y*3+inv(z)*2+y*2+inv(z)*2

# Each step is a signed rotation of the current word and the prefix replaced.
# The replacement is the inverse of the complement in a known fifth power.
moves={
    'q1':[('BBaBBaBBAA','BBaBBaBB','Abb')],
    'q2':[('AABBAABBaBBAABBaBB','AABBAABB','AABB'),
          ('AABBAABBAAbbaabb','AABBAABBAA','AABB'),
          ('AAbAAbAABB','AAbAAbAA','AAb')],
    'e0':[('BBABBAA','BBABB','ABB')],
    'f0':[('bbAbbAA','bbAbb','Abb')],
    'f-2':[('AAbAAbb','AAbAA','AAb')],
    'e2':[('AABBAABBAABBaBBAABBaBB','AABBAABBAABB','AABB'),
          ('AABBAABBAAbb','AABBAABBAA','AABB'),
          ('AABAABB','AABAA','AAB')],
    'f1':[('AABBaBBAABBaBBaBBaBB','AABBaBBAABBaBB','AABBaBB')],
    'f2':[('BBAABBaBBAABBaBBAABBaBBAABBAABBaBBAA','BBAABBaBBAABBaBBAABBaBBAABB','AABBaBB'),
          ('AABBAABBAAbbAbb','AABBAABBAA','AABB')],
    'e1':[('BBaBBaBBAABBAA','BBaBBaBB','Abb')],
    'h2':[('ababaBBAABBAABB','ababa','AB')]
}

required={'AB'}
def check(word,label):
    cur=canonical(word)
    for w,prefix,root in moves.get(label,[]):
        assert root in required and canonical(w)==cur and w.startswith(prefix), (root,canonical(w),cur,w,prefix)
        rels=[r*5 for r in rotations(root)+rotations(inv(root)) if (r*5).startswith(prefix)]
        assert len(rels)==1
        cur=canonical(inv(rels[0][len(prefix):])+w[len(prefix):])
    return cur

order='u z-2 z-1 z0 z1 z2 q-2 q-1 q0 q1 q2 f-1 e0 f0 f-2 e2 e-1 e-2 f1 f2 e1'.split()
for key in order:
    r=check(words[key],key)
    if r not in ['AA','BB']:
        required.add(r)
    print(key,r)
assert len(required)==20 and max(map(len,required))==11
print('Without the five W roots:', ' '.join(sorted(required,key=lambda w:(len(w),w))))
for i in [-2,-1,0,1,2]:
    key=f'h{i}'
    j=min(range(-2,3),key=lambda j:len(canonical(words[f'{key},{j}'])))
    r=check(words[f'{key},{j}'],key)
    required.add(r)
    print(key,j,r)
assert len(required)==25 and max(map(len,required))==13
print('25 mixed roots, maximum signed length 13, maximum syllables',max(len(syllables(r)) for r in required))
print(' '.join(sorted(required,key=lambda w:(len(w),w))))

# These checks are in C5*C5 without any previous central-power substitution.
for i in [-2,-1,0,1,2]:
    z=power(u,i)+x
    p=power(u,i-1)+x
    q=power(u,i-2)+x
    assert canonical(inv(z)+u)==canonical(p)
    assert canonical(inv(z)*2+u)==canonical(p*2+u)
    outputs=[p*2+(p+u)*2,q*2+u*2,'ab',z*2+u*2,z*2+(z+u)*2]
    for j,w in zip(range(-3,2),outputs):
        assert canonical(z*2+(power(z,j)+u)*2)==canonical(w)
print('All five output identifications agree in each of the five rows')
