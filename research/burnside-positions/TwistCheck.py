"""codex-2f29. Direct checks of the short relations in BS14 at commit af52e09."""
from itertools import permutations

def matrix_product(M, N):
    a,b,c,d=M
    e,f,g,h=N
    return tuple(x%11 for x in [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h])
def matrix_inverse(M):
    a,b,c,d=M
    assert (a*d-b*c)%11==1
    return (d,-b%11,-c%11,a)
def permutation_product(M,N):
    return tuple(N[i] for i in M)
def permutation_inverse(M):
    return tuple(M.index(i) for i in range(len(M)))
def evaluate(U,A,I,m,inv):
    def power(X,k):
        return I if k==0 else m(X,power(X,k-1))
    def comm(X,Y):
        return m(m(inv(X),inv(Y)),m(X,Y))
    B=m(m(inv(U),A),U)
    C=m(m(inv(U),B),U)
    D=m(m(inv(U),C),U)
    K=comm(A,B)
    tw1=comm(A,m(m(B,A),inv(C)))
    W=m(m(B,power(A,2)),inv(C))
    tw2=comm(A,W)
    B38=comm(m(B,inv(A)),m(m(m(A,B),inv(D)),A))
    norms=[power(m(A,power(inv(U),k)),5) for k in range(5)]
    return B,C,W,K,(tw1,tw2,B38),power(U,5),norms

I=(1,0,0,1)
U=(5,0,0,9)
A=(3,0,1,4)
B,C,W,K,rels,U5,norms=evaluate(U,A,I,matrix_product,matrix_inverse)
assert U5==rels[1]==I and norms==[I,I,(1,0,9,1),I,I]
assert K==(1,0,7,1)
print("F11 B, C, W, K, C_tw2, U^5, norms",B,C,W,K,rels[1],U5,norms)
for n in (5,6):
    I=tuple(range(n))
    U=(1,2,3,4,0)+I[5:]
    # Every order-5 permutation here is a 5-cycle, hence conjugate in S_n to U.
    ps=[x for x in permutations(I) if x!=I and all(x[x[x[x[x[i]]]]]==i for i in I)]
    cnt=[[0]*2 for _ in range(3)]
    for A in ps:
        B,C,W,K,rels,U5,norms=evaluate(U,A,I,permutation_product,permutation_inverse)
        if K==I: continue
        for i,val in enumerate(rels):
            if val!=I: continue
            cnt[i][0]+=len(ps)
            if norms==[I]*5:cnt[i][1]+=len(ps)
    print("A",n,"direct counts tw1/tw2/B38:",cnt)
    assert cnt==[[0,0],[120 if n==5 else 1440,0],[0,0]]
