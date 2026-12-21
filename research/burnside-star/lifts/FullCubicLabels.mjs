// research/burnside-star/lifts/FullCubicLabels.mjs
// codex-2127, research only. P and C by author only, external to Lean. Run node FullCubicLabels.mjs.
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5, recip=[0,1,3,2,4]
const pivots=[]
function insert(row){
  for(let j=0;j<row.length;j++)if(row[j]){
    if(!pivots[j]){pivots[j]=row.map(x=>x*recip[row[j]]%5);return true}
    const v=5-row[j]
    for(let i=j;i<row.length;i++)row[i]=(row[i]+pivots[j][i]*v)%5
  }
  return false
}
import { roots, inv, power, word } from './LabelSeed.mjs'
assert.deepEqual(word("BAba"),[0,0,1,3,3])
// A nonzero log vector labels its projective point with its first nonzero scalar.
const dirs=Array.from({length:6},(_,i)=>i===5?[0,1]:[1,i])
const code=w=>w.reduce((a,b)=>a*5+b,0)
const lines=[],idx=Array(3125)
for(let i=1;i<3125;i++){
 let g=[0,1,2,3,4].map(j=>Math.floor(i/5**(4-j))%5)
 if(g.find(Boolean)!==1)continue
 for(let k=1;k<=4;k++)idx[code(g.map(a=>a*k%5))]=[lines.length,k]
 lines.push(g)
}
idx[0]=[0,0]
let seed=new Uint8Array(781)
for(let w of roots){let [h,c]=idx[code(word(w))];seed[h]=mod(seed[h]+c)}
assert.equal(lines.length,781)
// Images of the two log generators under each of seven substitutions.
const rules=[]
for(let [f,g] of [
 [[0,1],[1,0]],[[2,0],[0,1]],[[1,1],[0,1]],[[1,0,1],[0,1]],[[1,0,0,1],[0,1]],[[1,0,0,0,1],[0,1]],[[0,0],[0,1]]
]){
 let [a,b,c=0,d=0,e=0]=f,[p,q,r=0,s=0,t=0]=g
 const h=a*q-b*p
 rules.push(lines.map(([x,y,z,u,v])=>idx[code([
  a*x+p*y,b*x+q*y,c*x+r*y+h*z,d*x+s*y+(r*a-p*c)*z+h*(a*u+p*v),e*x+t*y+(r*b-q*c)*z+h*(b*u+q*v)
 ].map(mod))]))
}
function extend(seeds){
 let queue=[]
 const push=row=>{let b=row.slice();if(insert(b))queue.push(row)}
 for(let r of seeds)push(r)
 for(let row of queue)for(let rule of rules){
  const next=new Uint8Array(781)
  for(let i=0;i<781;i++)if(row[i]){
   let [j,k]=rule[i]
   next[j]=(next[j]+row[i]*k)%5
  }
  push(next)
 }
 return queue
}
const basis=extend([seed])
console.log('Rank of 35-root orbit',basis.length)

assert.equal(basis.length,702)
for(let r of basis){
 assert(!r.slice(0,6).some(Boolean))
 assert.equal(r.slice(6,31).reduce((a,b)=>a+b,0)%5,0)
}
const zero=n=>new Uint8Array(n),coords=lines.map((_,i)=>i).filter(i=>!pivots[i])
function reduceRow(B,x){
 x=x.slice()
 for(let i=0;i<x.length;i++)if(x[i]&&B[i]){
  let s=5-x[i];for(let j=i;j<x.length;j++)x[j]=(x[j]+s*B[i][j])%5
 }
 return x
}
const proj=lines.map((_,i)=>{
 let r=zero(781);r[i]=1;let y=reduceRow(pivots,r)
 return coords.map(j=>y[j])
})
pivots.length=0

const mats=rules.map(rule=>coords.map(i=>{
 let [j,k]=rule[i]
 return proj[j].map(t=>t*k%5)
}))
function apply(r,M){
 const out=Array(M[0].length).fill(0)
 for(let i=0;i<r.length;i++)if(r[i])for(let j=0;j<out.length;j++)out[j]+=r[i]*M[i][j]
 return Uint8Array.from(out.map(t=>t%5))
}
assert.equal(coords.length,79)
assert.deepEqual(coords.slice(0,6),[0,1,2,3,4,5])
// Degree-eleven Magnus projection. A leading bit precedes the monomial bits.
function least(w){for(let i=1;i<w.length;i++)if(w.slice(i)<=w)return false;return true}
const cols=[]
for(let i=32;i<4096;i++){
 const w=i.toString(2).slice(1)
 if(least(w)||w==='00000'||w==='11111'||w==='0101010101')cols.push(i)
}
assert.equal(cols.length,407)
function magnus(w){
 const u=new Uint8Array(256);u[1]=1
 for(const c of w){
  const k=c.toLowerCase()==='a'?0:1
  if(c==='a'||c==='b')for(let j=127;j>0;j--)u[2*j+k]=(u[2*j+k]+u[j])%5
  else for(let j=1;j<=127;j++)u[2*j+k]=(5+u[2*j+k]-u[j])%5
 }
 u[1]=0;return u
}
// log(q^5) = (q-1)^5 + 2 (q-1)^10. After h factors keep degrees through h+6.
function fifth(w){
 const u=magnus(w)
 let v=u
 for(let h=2;h<=5;h++){
  const a=new Uint16Array(1<<(h+7))
  for(let i=2;i<v.length;i++)if(v[i]){
   const m=1<<(h+7-(31-Math.clz32(i)))
   for(let j=2;j<m;j++)if(u[j])a[((i-1)<<(31-Math.clz32(j)))+j]+=v[i]*u[j]
  }
  v=a.map(x=>x%5)
 }
 return Uint8Array.from(cols.map(i=>{
  let d=v[i]
  for(let j=5;j<=6;j++)if((i>>j)>=32)d+=2*v[i>>j]*v[(1<<j)+i%(1<<j)]
  return d%5
 }))
}
const cc=(a,b)=>inv(a)+inv(b)+a+b
const G=cc('b','a'),D=cc(G,'a'),E=cc(G,'b')
function prefix([x,y,z,u,v]){
 const t=mod(z+3*x*y)
 const d=mod(u-3*t*(1-x)-3*x*x*y),e=mod(v-3*t*(1-y)+3*x*y*y)
 const w=power('a',x)+power('b',y)+power(G,t)+power(D,d)+power(E,e)
 assert.deepEqual(word(w),[x,y,z,u,v])
 return w
}
// Enumerate fixed-label differences by weighted Newton interpolation.
const suffix=[['aaaaa',4],['bbbbb',4]]
let level=[D,E]
for(let i=4;i<=7;i++){
 level=level.flatMap(w=>['a','b'].map(c=>cc(w,c)))
 for(let w of level)suffix.push([w,i-1])
}
let ns=0
function grid(prefix,base,start,budget){
 for(let j=start;j<suffix.length;j++){
  const [w,c]=suffix[j]
  if(c>budget)continue
  const p=prefix+w
  ns++
  insert(fifth(p).map((a,i)=>mod(a-base[i])))
  grid(p,base,j,budget-c)
 }
}
for(let [x,y] of dirs)for(let k=0;k<=3;k++)for(let d=0;d<=1;d++)for(let e=0;e<=1;e++){
 const budget=6-k-2*d-2*e
 if(budget<3)continue
 const w=power('a',x)+power('b',y)+power(G,k)+power(D,d)+power(E,e)
 grid(w,fifth(w),0,budget)
}
assert.equal(ns,936)
assert.equal(pivots.filter(Boolean).length,330)
const tailPivots=pivots.slice()
export function projectCubic(v){return reduceRow(tailPivots,v)}
export { cols, prefix, fifth, suffix }
console.log("Fixed-label differences, samples and rank",ns,330)
const tests=coords.map(i=>{
 const [x,y,z,u,v]=lines[i]
 const a=reduceRow(pivots,fifth(prefix(lines[i])))
 const choose=y===0 // zero vector plus horizontal direction
 return Uint8Array.from([...a,choose?u:0,choose?v:0])
})
pivots.length=0
for(let [i,row] of tests.entries()){
 let tag=zero(coords.length);tag[i]=1;insert(Uint8Array.from([...row,...tag]))
}
assert.equal(pivots.slice(0,cols.length).filter(Boolean).length,52)
assert.equal(pivots.slice(0,cols.length+2).filter(Boolean).length,54)
console.log("Magnus rank, then rank with horizontal equations",52,54)
const amb=pivots.slice(cols.length+2).filter(Boolean).map(r=>r.slice(cols.length+2))
assert.equal(amb.length,25)
// Seven totals and the action on the 25 remaining dimensions.

function tags(r){
 let z=0
 for(let [j,i] of coords.entries())if(i>=6&&i<31)z+=r[j]
 return [z%5,...r.slice(0,6)]
}
function span(U){pivots.length=0;return U.filter(r=>insert(r.slice()))}
function diff(U){
 let W=span(U.flatMap(r=>mats.slice(3,6).map(M=>apply(r,M).map((a,i)=>mod(a-r[i])))))
 for(let r of W)for(let M of mats.slice(0,6)){
  let v=apply(r,M)
  if(insert(v.slice()))W.push(v)
 }
 return W
}
pivots.length=0
for(let r of amb)insert(Uint8Array.from([...tags(r),...r]))
const Z1=reduceRow(pivots,Uint8Array.from([1,...Array(coords.length+6).fill(0)])).slice(7).map(x=>mod(-x))
const kernel=pivots.slice(7).filter(Boolean).map(r=>r.slice(7))
assert.deepEqual(tags(Z1),[1,0,0,0,0,0,0])
assert.equal(kernel.length,18)
span(amb)
for(let r of amb)for(let M of mats)assert(!insert(apply(r,M)))
let layers=[]
for(let U=[Z1,...kernel];U.length;U=diff(U)){
 assert(layers.length<5)
 if(layers.length)for(let r of U)assert(!tags(r).some(Boolean))
 layers.push(U.length)
}
assert.deepEqual(layers,[19,18,13,9,5])
console.log("Successive dimensions for substitution differences",...layers,0)

export { lines, coords, amb, basis }
