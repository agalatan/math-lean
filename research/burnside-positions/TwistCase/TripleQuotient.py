"""codex-2f29. An upper bound after one unshifted recurrence in a cyclic row."""

def inv(w):
    return w.swapcase()[::-1]

def norm(root, step):
    return ''.join(chr(ord(g)-ord(g.lower())+97+(ord(g.lower())-97+i*step)%5)
                   for i in range(5) for g in root)

RELS = 'AbCb aaaaa bbbbb ddddd abcde acebd adbec aedcb aabbccddee abdebceacd aBdEbCeAcD aBeAdEcDbC'.split()
assert set(RELS[1:]) <= {norm(t, j) for t in ['a','b','d','aa','ab','aB'] for j in range(5)}

def index(rels, cap=25000):
    letters='abcdeABCDE'
    rotations={w[i:]+w[:i] for word in rels for w in [word,inv(word)] for i in range(len(w))}
    lookup={g: sorted((w for w in rotations if w[0]==g), key=lambda w: tuple(letters.index(c) for c in w))
            for g in letters}
    parent=[]
    edges=[]
    todo=[]
    def add():
        u=len(parent)
        if u==cap: raise RuntimeError('cap')
        parent.append(u)
        edges.append({})
        return u
    def rep(u):
        while parent[u]!=u:
            parent[u]=parent[parent[u]]
            u=parent[u]
        return u
    def link(u,g,v):
        # A missing arrow is either a new formal coset or forced by an equality.
        # If both endpoints have defined neighbors, identify those neighbors.
        links=[(u,g,v),(v,inv(g),u)]
        while links:
            u,g,v=links.pop()
            u,v=rep(u),rep(v)
            if g not in edges[u]:
                edges[u][g]=v
                todo.append((u,g))
            elif rep(edges[u][g])!=v:
                a,b=sorted([rep(edges[u][g]),v])
                parent[b]=a
                for h,z in edges[b].items():
                    links.append((a,h,z))
    def scan(u,w):
        v=u
        i,j=0,len(w)
        while i<j and w[i] in edges[u]:
            u=rep(edges[u][w[i]])
            i+=1
        if i==j:
            if u!=v: link(v,inv(w[-1]),rep(edges[u][inv(w[-1])]))
            return
        while i+1<j and inv(w[j-1]) in edges[v]:
            v=rep(edges[v][inv(w[j-1])])
            j-=1
        if i+1==j:
            link(u,w[i],v)
    def drain():
        while todo:
            u,g=todo.pop()
            for w in lookup[g]:
                scan(rep(u),w)
    add()
    link(0,'a',0)
    drain()
    i=0
    while i<len(parent):
        for g in letters:
            if i==rep(i) and g not in edges[i]:
                link(i,g,add())
                drain()
        i+=1
    live=[u for u in range(len(parent)) if rep(u)==u]
    for u in live:
        for w in rels+[c+inv(c) for c in letters]:
            v=u
            for g in w: v=rep(edges[v][g])
            assert u==v
    assert rep(edges[0]['a'])==0
    return len(live),len(parent)

if __name__=='__main__':
    result=index(RELS)
    print('coset upper bound and names defined',result)
    assert result[0]==3125
