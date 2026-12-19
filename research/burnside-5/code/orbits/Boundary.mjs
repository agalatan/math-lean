// Burnside-Orbits/Boundary.mjs
// First construct a weighted basis in the marked restricted quotient. Then check
// the basis and all pair brackets directly, independently of how it was found.
import {mul,comm,sift,basis,by,power,inv} from '../../../burnside-joint/code/Basis.mjs'
import assert from 'node:assert/strict'
const x=[1],b=[2]
const E=(a,n)=>n?comm(E(a,n-1),b):a
function boundary(m,depth){
let G=[basis([x,b])]
const B=[],D=[]
for(let i=1;i<=25;i++) {
 const g=basis([...(i===1?[x]:[]),...(i<=m?[b]:[]),...G[i-1].map(a=>comm(a,x)),...G[Math.max(i-m,0)].map(a=>comm(a,b))])
 for(const v of g){B[v[0]]=v;D[v[0]]=i}
 G.push(g)
}
const basisAt=n=>B.filter((_,i)=>D[i]>=n)
assert.equal(basisAt(1).length,34)
function contains(v,depth,after=0){
 const candidates=B.filter((_,i)=>i>after&&D[i]>=depth)
 assert.deepEqual(sift(v,candidates),[])
}
for(let i=1;i<=34;i++){
 assert.equal(B[i][0],i)
 assert.equal(B[i].filter(k=>k===i).length,1)
 for(let j=1;j<i;j++)contains(comm(B[i],B[j]),D[i]+D[j],i)
}
contains(x,1)
contains(b,m)
const e=E(x,5)
contains(e,depth)
assert.deepEqual(sift(e,basisAt(depth+1)),[28,28,28,28])
assert.deepEqual([basisAt(depth).length,basisAt(depth+1).length],m===2?[6,4]:[5,3])
console.log('Verified 561 commutators. Weights in pc order',D.slice(1).join(' '))
console.log('Dimensions at',depth,depth+1,basisAt(depth).length,basisAt(depth+1).length,'residue',sift(e,basisAt(depth+1)))
return e
}
const top=boundary(3,21)
assert.deepEqual(top,boundary(2,15))
assert.notDeepEqual(E(x,4),[])
// Label the four orbits in order, left-normalized by E1, omitting the fixed point.
const L=t=>by(b,t)
for(const [n,expected,groups] of [[3,21,[1,5,5,5,5]],[2,13,[1,5,5,1,1]],[1,7,[1,5,1,1,1]],[0,2,[1,1,1,1,1]]]){
 const g=E(x,3-n),r=L(L(g))
 const arr=[[b],...[r,L(r),L(L(r)),L(L(inv(r)))].map(a=>[0,1,2,3,4].map(i=>by(a,power(b,i))))]
 const all=new Map()
 for(const w of arr.flat())all.set(w.join(),(all.get(w.join())||0)+1)
 assert.equal(all.size,expected)
 assert.deepEqual(arr.map(v=>new Set(v.map(w=>w.join())).size),groups)
 const matches=[...all.values()].reduce((s,n)=>s+n*(n-1)/2,0)
 assert.equal(matches,[130,65,20,0][n])
 console.log('Layer',n,'distinct',all.size,'equal pairs',matches)
}
const d=mul(x,b,inv(x),inv(b))
let w=x
for(let i=0;i<5;i++)w=comm(w,d)
assert.deepEqual(w,[])
console.log('Independent boundary generators, 1 distinct and 210 equal pairs in R.')
const v=by(x,b),d0=mul(x,v,inv(x),inv(v))
assert.deepEqual(comm(comm(comm(x,d0),d0),d0),[])
console.log('Marked triple Engel input vanishes in R.')

// Distinguish the two commutator markings. E3 need only vanish in the latter.
let first=x
for(let j=0;j<3;j++)first=comm(first,d)
assert.notDeepEqual(first,[])
console.log('Independent E3 nontrivial, marked E3 trivial.')
for(const p of [d,d0]){
 let g=x
 for(let j=0;j<3;j++)g=comm(g,p)
 const l=a=>by(p,a),r=l(l(g))
 const values=[p,...[r,l(r),l(l(r)),l(l(inv(r)))].flatMap(a=>[0,1,2,3,4].map(i=>by(a,power(p,i))))]
 assert.equal(values.length,21)
 for(const a of values)assert.deepEqual(a,p)
}

// Cyclic covers. The unused Schreier generator can be chosen to kill
// one outside fifth power. Test W and its translate independently.
const X=x, D=b
const engel=(u,v,n)=>n?comm(engel(u,v,n-1),v):u
const row=[X,mul(inv(D),X),mul(inv(D),X)]
const diff=(a,b)=>mul(a,inv(b))
assert.deepEqual(engel(row[0],diff(row[0],row[1]),5),top)
assert.deepEqual(engel(row[1],diff(row[1],row[2]),5),[])
const u1=mul(X,inv(D)), other=[D,[],u1,power(u1,2)]
const [d0c,d1c,d2c]=[0,1,2].map(j=>diff(other[j],other[j+1]))
const test=(a,b)=>engel(mul(inv(b),a),a,4)
assert.deepEqual(test(d0c,d1c),E(X,4))
assert.deepEqual(test(d1c,d2c),[])
console.log("Both cyclic covers separate W from its translate.")
