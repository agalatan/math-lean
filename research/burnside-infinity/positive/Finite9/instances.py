from phases import *
def configurations():
    for p in product(range(5),repeat=5):
        if sum(p)%5 or not any(p) or canonical(p)!=p: continue
        for t in range(5):
            a,b=action(p,t)
            H=phases(a,b)
            print(''.join(map(str,p)),t,len(H),*[''.join(map(str,d)) for d in H])
if __name__=='__main__':configurations()
