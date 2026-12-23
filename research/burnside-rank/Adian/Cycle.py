def add3(*v):return [sum(a)%5 for a in zip(*v)]
def minus(v):return [(-i)%5 for i in v]
def dot(v,w):return sum(i*j for i,j in zip(v,w))%5
a,b,c,d,e=vec=[[1,0,0,0],[3,3,3,4],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
r=add3(a,minus(c),d)
p=[[0]*4,a,b]
q=[c,d,e]
import itertools
for k in range(2,15):
    i=(2-k)%3
    D=[add3(p[t],q[(t+1)%3]) for t in range(3)]
    u,v,w=add3(D[i],minus(D[(i+1)%3])),add3(D[(i+1)%3],minus(D[(i+2)%3])),D[(i+2)%3]
    chi=next(t for t in itertools.product(range(5),repeat=4) if [dot(t,j) for j in [u,v,w,r]]==[1,0,0,0])
    if k==3:ref=(u,v,w)
    if k>=3:
        for a,b in zip(ref,(u,v,w)):assert b==[3**(k-3)*t%5 for t in a]
        assert [dot((1,2,1,4),j)for j in [u,v,w]]==[3**(k-3)*3%5,0,0]
    print(k,u,v,w,chi)
    p,q=([add3(p[t],q[(t+1)%3],p[(t+2)%3])for t in range(3)],
         [add3(q[(t+2)%3],p[(t+1)%3],q[t])for t in range(3)])
