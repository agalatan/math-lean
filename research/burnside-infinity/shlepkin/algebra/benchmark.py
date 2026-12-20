import csv, json
from collections import Counter
with open('hww.json') as f:
    rows = json.load(f)
edges = {v[0]:ij for ij,v in rows if len(v)==1}
assert len(edges)==32
weight={1:1,2:1}
for j in range(3,35):
    weight[j]=sum(weight[k] for k in edges[j])
for (i,j),v in rows:
    assert all(weight[k]>=weight[i]+weight[j] for k in v)
print('HWW weight multiplicities',list(Counter(weight.values()).values()))
dims=[1]+[0]*12
for c in weight.values():
    dims=[sum(dims[i-j*c] for j in range(5) if i>=j*c) for i in range(13)]
print('Jennings coefficients',dims)
with open('audit.tsv') as f:
    data={r['id']:r for r in csv.DictReader(f,delimiter='\t')}
def profile(k):
    return [int(data[k]['d'+str(i)]) for i in range(1,13)]
assert profile('I7')==profile('I8')==dims[1:]
keys=[k for k in data if k.isdecimal()]
assert len(keys)==89 and all(data[k]['mod6']=='0' for k in keys)
print('First nonzero degree modulo I5, 0 for zero',Counter(int(data[k]['mod5']) for k in keys))
for p,n in Counter(tuple(profile(k)[7:]) for k in keys).most_common():
    print(n,p)
assert all(profile(k)!=profile('I6') and profile(k)!=dims[1:] for k in keys)
print('Matches to R through degree 12',[k for k in data if profile(k)==dims[1:]])
