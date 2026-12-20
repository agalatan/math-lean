def arson(length):
    s=[1]
    chunks={1:(1,2,4),2:(2,4,1),4:(4,1,2)}
    while len(s)<length:
        s=[h for i,t in enumerate(s) for h in chunks[t][::(-1)**i]]
    return s[:length]
def feasible(n,s,incoming_unique=False):
    incoming=[None]*n
    adj=[{} for _ in range(n)]
    seen=[set() for _ in range(n)]
    calls=0
    def dfs(x,top,t):
        nonlocal calls
        calls+=1
        if t==len(s):return True
        a=s[t]
        if a in adj[x]:
            return dfs(adj[x][a],top,t+1)
        for y in range(min(n,top+1)):
            if x==y or y in seen[x] or x in seen[y] or any(x in seen[z] for z in seen[y]):continue
            old=incoming[y]
            if incoming_unique and old not in (None,a): continue
            incoming[y]=a
            adj[x][a]=y
            seen[x].add(y)
            def valid(x):
                outcomes=set(seen[x])
                for child in seen[x]:
                    if outcomes.intersection(seen[child]):
                        return False
                    outcomes.update(seen[child])
                return True
            if valid(x) and all(valid(i) for i in range(top) if x in seen[i]) and dfs(y,max(top,y+1),t+1):return True
            incoming[y]=old
            seen[x].remove(y)
            del adj[x][a]
        return False
    return dfs(0,1,0),calls,adj

def infinite(adj):
    # State maps for images of the 6 parity-tagged symbols under substitution.
    n=len(adj)
    tags=[(a,b) for a in (1,2,4) for b in (0,1)]
    chunks={1:(1,2,4),2:(2,4,1),4:(4,1,2)}
    maps={key:tuple(row.get(key[0],n) for row in adj)+(n,) for key in tags}
    used=set()
    while tuple(maps.values()) not in used:
        used.add(tuple(maps.values()))
        if maps[(1,0)][0]==n:
            return False,len(used)
        new={}
        for a,b in tags:
            u,v,w=chunks[a][::(-1)**b]
            new[a,b]=tuple(maps[w,b][maps[v,1-b][maps[u,b][i]]] for i in range(n+1))
        maps=new
    return True,len(used)

if __name__=='__main__':
    ok,calls,graph=feasible(10,arson(100))
    assert not ok
    print('No 10-state path on the first 100 labels.',calls,'search nodes.')
    ok,calls,graph=feasible(10,arson(101)[1:])
    assert not ok
    print('No 10-state path on labels 2-101.',calls,'search nodes.')
    ok,calls,graph=feasible(11,arson(201)[1:],True)
    assert not ok
    print('No 11-state path with a unique incoming label on labels 2-201.',calls,'search nodes.')
    ok,calls,graph=feasible(11,arson(300))
    assert ok
    successors=[set(row.values()) for row in graph]
    for i,edges in enumerate(successors):
        assert len(edges)==len(graph[i])
        endpoints=list(edges)+[k for j in edges for k in successors[j]]
        assert len(set(endpoints))==len(endpoints)
        assert i not in endpoints
        assert all(i not in successors[k] for k in endpoints)
    assert infinite(graph)==(True,5)
    print("An 11-state graph accepts the infinite schedule after five distinct map tuples.")
    print(graph)
