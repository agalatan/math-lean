// Rebuild17.mjs
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
// Adapted from research/burnside-joint/code/Support.mjs at b7f4678.
const degree=11

const N=2<<degree, rootCap=2<<(degree-4)
const width=i=>1<<(31-Math.clz32(i))
const mod=k=>(k%5+5)%5
function times(a,b,cap=N) {
  const out=new Uint8Array(cap)
  for(let i=1;i<a.length && i<cap;i++) if(a[i])
    for(let j=1;j<b.length && i*width(j)<cap;j++) if(b[j]) {
      const k=(i-1)*width(j)+j
      out[k]=(out[k]+a[i]*b[j])%5
    }
  return out
}
function series(w,cap) {
  const a=new Uint8Array(cap)
  a[1]=1
  for(const c of w){
    const bit=Number(c.toLowerCase()==='y')
    if(c==='x'||c==='y'){
      for(let i=cap/2-1;i>=1;i--)a[2*i+bit]=(a[2*i+bit]+a[i])%5
    }else{
      for(let i=1;i<cap/2;i++)a[2*i+bit]=mod(a[2*i+bit]-a[i])
    }
  }
  return a
}
const inv=w=>[...w].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join('')
const comm=(a,b)=>inv(a)+inv(b)+a+b

const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let n=2; n<=degree-4; n++){
  const S=span()
  for(let m=0;m<(1<<(n-2));m++){
    let key="xy",w=comm('x','y')
    for(let i=0;i<n-2;i++){const c=m>>i&1?"y":"x";w=comm(w,c);key+=c}
    const a=series(w,rootCap)
    if(S.push(a.slice(1<<n,2<<n)))gens.push([n-1,a,key,w])
  }
}
for(const c of ['x','y'])gens.push([4,series(c.repeat(5),rootCap),c.repeat(5),c.repeat(5)])
// Put the two fifth powers in weight order, alongside the weight-five brackets.
gens.sort((a,b)=>a[0]-b[0])
function fifth(a) {
  a=a.slice()
  a[1]=0
  const square=times(a,a)
  return times(times(square,square),a)
}
// Keep every coefficient from degree five onwards.
function project(a){return a.slice(32)}
function log5(a){
  const v=fifth(a),s=times(v,v)
  return project(v.map((k,i)=>(k+2*s[i])%5))
}
function span(previous) {
  const piv=new Map(previous)
  function push(v) {
    v=v.slice()
    for(let j=0;j<v.length;j++)if(v[j]){
      const row=piv.get(j)
      if(!row){
        const t=[0,1,3,2,4][v[j]]
        for(let i=j;i<v.length;i++)v[i]=v[i]*t%5
        piv.set(j,v)
        return true
      }
      const c=5-v[j]
      for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
    }
    return false
  }
  return {push,piv}
}
import {readFileSync,writeFileSync} from 'node:fs'
const sum=true
const file=new URL("Product-11-18.json",import.meta.url)
const d='xYxyXYXy'
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
// Nonhorizontal pairs, a horizontal quintuple and a horizontal pair.
const records=[]
const pairs=[]
function put(i,k,a,x,y,v){
 const labels=Array(gens.length).fill(0)
 labels.splice(0,4,a,x,y,v)
 records.push({i,k,labels})
}
for(const [i,x,y] of [[1,0,0],[2,0,0],[3,4,3],[4,4,4],[5,3,3]]){
 pairs.push(records.length)
 put(i,1,0,x,y,3)
 put(i,-1,0,x,y,0)
}
put(0,-1,0,1,2,0)
put(0,-1,0,-1,2,0)
put(0,2,0,0,2,1)
put(0,1,0,0,0,0)
put(0,-1,0,0,0,0)
pairs.push(records.length)
put(0,1,2,2,3,1)
put(0,-1,2,2,3,0)
function root({i,labels}){
 let a=series(dirs[i],rootCap)
 for(const [j,l] of labels.entries())for(let n=0;n<mod(l);n++)a=times(a,gens[j][1],rootCap)
 return a
}
function add(a,b,k=1){
 const v=new Uint8Array(a.length)
 const t=mod(k)
 for(let i=0;i<v.length;i++)v[i]=(a[i]+t*b[i])%5
 return v
}
const base=records.map(r=>log5(root(r)))
const residual=base.reduce((v,r,i)=>add(v,r,-records[i].k),project(target))
const rhs=sum?new Uint8Array([...residual,0,0]):residual
// Each pair admits three common quartic shifts. For weight five or higher,
// vary one root per pair and the three affinely independent labels of the quintuple.
const vars=[]
for(const i of pairs)for(let j=3;j<6;j++)vars.push([[i,j],[i+1,j]])
for(const i of [0,2,4,6,8,10,11,13,15])for(let j=6;j<gens.length;j++)vars.push([[i,j]])
function column(changes){
 let v=new Uint8Array(residual.length)
 for(const [i,j] of changes){
   const row=records[i]
   row.labels[j]++
   v=add(v,add(log5(root(row)),base[i],-1),row.k)
   row.labels[j]--
 }
 if(!sum)return v
 return new Uint8Array([...v,...['xxxxx','yyyyy'].map(w=>mod(changes.reduce((a,[i,j])=>a+(gens[j][2]===w?records[i].k:0),0)))])
}
// Two further columns account for conjugation. No zero-vector columns occur.
const cols=vars.map(column)
for(const i of [0,1]){
 const v=new Uint8Array(rhs.length)
 for(let j=1024;j<2048;j++){
   const l=j+1024+i*1024-32,r=j*2+i-32
   v[l]=mod(v[l]-target[j]);v[r]=mod(v[r]+target[j])
 }
 cols.push(v)
}
const piv=new Map()
function reduce(v,c){
 v=v.slice()
 for(let j=0;j<v.length;j++)if(v[j]){
   const pt=piv.get(j)
   if(!pt){
     const t=[0,1,3,2,4][v[j]]
     for(let i=j;i<v.length;i++)v[i]=v[i]*t%5
     for(let i=0;i<c.length;i++)c[i]=c[i]*t%5
     piv.set(j,[v,c]);return true
   }
   const a=5-v[j]
   for(let i=j;i<v.length;i++)v[i]=(v[i]+a*pt[0][i])%5
   for(let i=0;i<c.length;i++)c[i]=(c[i]+a*pt[1][i])%5
 }
 return false
}
for(const [i,v] of cols.entries()){
 const c=new Uint8Array(cols.length);c[i]=1;reduce(v,c)
}
const c=new Uint8Array(cols.length)
assert.equal(piv.size,sum?200:198)
assert(!reduce(rhs,c))
const rep=x=>mod(x)>2?mod(x)-5:mod(x)
for(const [p,changes] of vars.entries())for(const [i,j] of changes)records[i].labels[j]-=c[p]
const power=(w,n)=>n<0?inv(w).repeat(-n):w.repeat(n)
const h=power('x',rep(-c.at(-2)))+power('y',rep(-c.at(-1)))
assert.equal(h,'Y')
target[1]=1
// Re-express the conjugated roots in the Lyndon basis through degree seven.
const lyn=w=>[...w].every((_,i)=>!i||w<w.slice(i))
function bracket(w){
 if(w.length===1)return w
 let j=1
 while(!lyn(w.slice(j)))j++
 return comm(bracket(w.slice(0,j)),bracket(w.slice(j)))
}
const basis=[]
for(let n=2;n<=7;n++){
 for(let j=1<<n;j<2<<n;j++){
  const w=j.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
  if(lyn(w))basis.push({j,w,b:bracket(w)})
 }
 if(n===5)for(const w of ['xxxxx','yyyyy'])basis.push({j:w[0]==='x'?32:63,w,b:w})
}
const lyWords=[]
const roots=records.map(({i,k,labels})=>{
 const w0=dirs[i]+labels.map((l,j)=>power(gens[j][3],rep(l))).join('')
 const desired=series(inv(h)+w0+h,rootCap)
 let word=dirs[i],current=series(word,rootCap),dict={}
 for(const {j,w,b} of basis){
    const l=rep(desired[j]-current[j])
    if(!l)continue
    dict[w]=l
    word+=power(b,l)
    current=times(current,series(power(b,l),rootCap),rootCap)
 }
 assert.deepEqual(current,desired)
 lyWords.push(power(word,k))
 return [dirs[i],dict,k]
})
assert.equal(roots.length,17)
// Balance the first four degrees over Z, leaving twice the first quartic.
// These changes are invisible through root degree seven over F5.
const adjust={xxxxx:-5,xy:-220,xxy:5330,xyy:-1065,xxxy:-31795,xxyy:78390,xyyy:9075}
const row=roots[0][1]
for(const [w,n] of Object.entries(adjust)){
  assert.equal(mod(n),0)
  row[w]=(row[w]??0)+n
}
roots[0][1]=Object.fromEntries(basis.filter(({w})=>row[w]).map(({w})=>[w,row[w]]))
assert.deepEqual(series(lyWords.map(w=>w.repeat(5)).join(''),N),target)
const saved=JSON.parse(readFileSync(file,'utf8'))
assert.equal(JSON.stringify(saved.roots),JSON.stringify(roots))
assert.equal(saved.degree,degree)
if(process.argv[2])writeFileSync(process.argv[2],JSON.stringify({degree,roots},null,2)+'\n')
console.log('PASS',roots.length,'fifth powers, rank',piv.size,'through degree',degree,'modulo five')
