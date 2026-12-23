"""python3 Sharpen.py path/to/math-lean path/to/Proof725"""
from pathlib import Path
import sys,csv,re,json,subprocess
assert __debug__
repo,pack=map(Path,sys.argv[1:])
rows={r['catalogue_id']:r for r in csv.DictReader((repo/'research/burnside-infinity/shlepkin/Shlepkin-89.csv').open())}
axes=list(csv.DictReader((pack/'Axes.tsv').open(),delimiter='\t'))
words=json.loads(subprocess.check_output([sys.executable,'-B',str(pack/'Tagged.py'),str(repo),'--words']))
ex={'250','251','1859','1893'}
def labels(ids):return {p+i for i in ids for p in ('signed_relator_','changed_generators_relator_')}
def hits(group):return {int(r['index']) for r in axes if group.intersection(r['spellings'].split(','))}
def rot(w,n):return w[n:]+w[:n]
assert len(rows)==89 and len(words)==194 and len(axes)==163
for i,r in rows.items():
    for x in ('signed_relator','changed_generators_relator'):assert words[x+'_'+i]==r[x]
assert set().union(*(set(r['spellings'].split(',')) for r in axes))==set(words)
finiteness=hits(labels(set(rows)-ex))
exceptions=hits(labels(ex))
assert len(finiteness)==147 and len(exceptions)==6 and not exceptions.intersection(finiteness)
print('catalogue criteria',len(finiteness),'exceptional parallel axes',sorted(exceptions))
proof=(repo/'research/burnside-5/Burnside5/Core/FortyTwo.lean').read_text()
u=re.search(r'def letters := "([xyXY]+)"',proof)[1].translate(str.maketrans('xXyY','aAbB'))
assert rot(u,5)==words['E+']
def sides(i):
    r=rows[i]
    return r['left_ab'],r['right_ab']
l,r=sides('1')
v=rot(words['extra4'],49)
assert v.startswith(l) and r+v[len(l):]=='bababaabbaab'*5
l,r=sides('1981')
v=words['extra5']
assert v.startswith(r) and rot(l+v[len(r):],22)=='babaab'*5+'baababba'*5
print('E+ is rotation 5 of FortyTwo, extra4 is S1, extra5 is S1981')
finiteness.update(hits({'F2','new70','F50','E+','extra4','extra5'}))
assert len(finiteness)==153
other=set(range(1,163))-finiteness-exceptions
assert other==hits({'J2','g34x','extra2'})
assert len(other)==3
print('criteria',len(finiteness),'other', sorted(other))
g='b'
for c in 'abbababbaaaa':g=g[::-1].swapcase()+c.swapcase()+g+c
assert g==words['g34x']
print('checked [g34,x] commutator chain',len(g))
print('possible product ranks if infinite', sorted({125*e+6*q+j for e in range(2) for q in range(2) for j in range(4-q)}))
