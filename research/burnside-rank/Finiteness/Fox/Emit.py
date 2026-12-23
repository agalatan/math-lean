import json,sys
for p in sorted(sys.argv[1:]):
    name,d,r,c,kind,den,val,weights=json.load(open(p))
    assert d==4 and c==5
    print(name,kind,den,val,len(weights))
    for k,v in sorted(weights.items(),key=lambda x:int(x[0])):print(k,v)
