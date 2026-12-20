# codex-2f29. Audit every new cyclic representative. Use PYTHONPATH=../Checks.
from pathlib import Path
from compress import greedy,simplify
from Four import label, text, U, V, plus
from csv import DictReader
base=Path(__file__).parent
def read(n):return (base/n).read_text().splitlines()
def rotate(w,i):return w[i:]+w[:i]
def swap(w):return w.translate(str.maketrans('ab','ba'))
def canon(w):return min(rotate(w,i) for i in range(len(w)))
def letters(n):return ''.join(map(str,n))
rows=read('Beyond.rows')
assert len(rows)==len(set(rows))==188
ans=[]
J=set()
for row in rows:
 n,w,l=row.split()
 assert len(w)==int(n)==60 and w==canon(w) and w not in J and text(label(w))==l
 J.add(w)
 if greedy(simplify(w)):ans.append(w)
assert len(ans)==2
second,first=sorted(ans)
assert first=='aabababbaabbaabababbaabbabaababbabaabbababaabbabaababbabaabb'
assert second=='aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb'
assert canon(swap(first))==second
r,s=list(DictReader(read('../../shlepkin/Shlepkin-89.csv')))[:2]
assert r['catalogue_id']=='1' and s['catalogue_id']=='2'
L,R=r['left_ab'],r['right_ab']
assert swap(R)==s['left_ab'] and swap(L)==s['right_ab']
T='abbaabbababaabbaabbababaabbaab'
assert L+T==rotate(second,49)==swap(rotate(first,25))
assert R+T=='bababaabbaab'*5
print('188 necklaces. 186 greedy identities. Remaining pair:')
print(first,second,sep='\n')
print('Shlepkin #1',L,R,'completion',T)
assert (base/'Suffix.expected').read_text().splitlines()[-1].endswith('cumulative exact 1')
t='aaabbbabababbbaaabbbabababbbbaabbbbababab'
assert 'solution '+t in read('Suffix.expected')
assert len(t)==41 and len(U+t)==75
s=V+t
for i,k in [(27,1),(31,2),(21,1),(26,1),(15,2),(18,1),(10,1),(11,1),(7,1),(2,2),(0,1)]:
 s=rotate(s,i)
 assert s[:k]*5==s[:k*5]
 s=s[k*5:]
assert not s
assert text(label(U+t))=='231132'
assert not any(row.split()[0] in (U+t)*2 for row in (base/'../Checks/cut.txt').read_text().splitlines())
print('75-letter test',U+t,'11 deletions for Vt, no circular hit through 27 for Ut')
orbit={rotate(w,i) for i in range(60) for w in ans}
assert len(orbit)==120
print('Distinct words in the two rotation orbits:',len(orbit))
