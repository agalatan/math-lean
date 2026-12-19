// Discover17.mjs
// Rebuild the seventeen roots over F_5. Adapted from Split52/Remaining.mjs.
import {writeFileSync} from "node:fs"
import assert from 'node:assert/strict'
const degree=11
assert([10,11].includes(degree))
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
const lyndon=w=>[...w].every((_,i)=>!i||w<w.slice(i))
function bracket(w) {
  if(w.length===1)return w
  let i=1
  while(!lyndon(w.slice(i)))i++
  return comm(bracket(w.slice(0,i)),bracket(w.slice(i)))
}
// Pairs (1,t) and (0,1). Using y^(t/2) x y^(t/2) sets the log area to zero.
const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let i=4;i<rootCap;i++) {
  const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
  if(lyndon(w))gens.push([w.length-1,series(bracket(w),rootCap)])
}
for(const c of ['x','y'])gens.push([4,series(c.repeat(5),rootCap)])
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
const x='x', v='Yxy'
const d=x+v+inv(x)+inv(v)
function free(w) {
  const a=[]
  for(const z of w)if(a.length && a.at(-1)===inv(z))a.pop()
  else a.push(z)
  return a.join('')
}
const word=comm(comm(comm(x,d),d),d)
let cyclic=free(word)
assert.equal(cyclic.length,90)
assert.equal(cyclic.slice(0,19),'YxyxYXyXYxyxYXyXYxy')
while(cyclic[0]===inv(cyclic.at(-1)))cyclic=cyclic.slice(1,-1)
assert.equal(cyclic,'XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
console.log('Degree',degree,'cyclic word',cyclic.length,cyclic)
const ids=dirs.map((_,i)=>i),digits=ids.slice(0,5),reference=s=>series(s,rootCap),multiply=(a,b)=>times(a,b,rootCap)
const cut = (v,d)=>v.slice(0,(2<<d)-32)
const subtract = (v,w)=>v.map((x,j)=>mod(x-w[j]))
const add = (v,w,k=1)=>v.map((x,j)=>mod(x+k*w[j]))
const size = S=>S.piv.size
const indices = (n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/5**i)%5)
assert.deepEqual(gens.slice(0,7).map(g=>g[0]),[1,2,2,3,3,3,4])
const roots = dirs.map(s=>{
  let a=reference(s)
  return digits.map(()=>{
    const val=a
    a=multiply(a,gens[0][1])
    return val
  })
})
const inv5=[0,1,3,2,4]
function label(a,p){
 for(let j=0;j<p.length;j++)for(let k=0;k<mod(p[j]);k++)a=multiply(a,gens[j+1][1])
 return log5(a)
}
function solve(rows,b){
 const s=span(),m=rows.length,n=b.length,ker=[]
 for(let i=0;i<=m;i++){
  const row=new Uint8Array(n+m+1)
  row.set(i===m?b:rows[i])
  row[n+i]=1
  s.push(row)
 }
 for(const [j,v] of s.piv)if(j>=n)ker.push(v.slice(n))
 const i=ker.findIndex(v=>v[m])
 if(i===-1)return
 const p=ker.splice(i,1)[0],c=p.slice(0,m).map(z=>mod(-inv5[p[m]]*z))
 return {c,ker:ker.map(v=>add(v.slice(0,m),c,v[m]))}
}
const range=n=>Array.from({length:n},(_,i)=>i)
const unit=(n,i)=>range(n).map(j=>+(j===i))

// Solve first for y W y^{-1} in order to normalize the lower labels.
// The solved records will then all be conjugated by y.
const goal=project(series('y'+word+'Y',N))
const vector=(v,j)=>v.map(t=>mod(t*j))
const tab=roots.map((arr,i)=>arr.map((r,a)=>({i,a,f:p=>label(r,p)})))
// Encode slot (mark, area) by five times its mark plus its area.
// The eight cubic centers are in the order of the slots. The entries
// of V are the first quartic components. The remaining two are zero.
{

const a=[5,10,15,20,25,0,1,2],labels=a.map(j=>tab[Math.floor(j/5)][j%5])
const V1=[1,1,1,1,1,4,3,4],u=[[0,0],[1,3],[0,4],[1,3],[1,1],[0,0],[0,0],[0,4]]
const b=[0,2,0]
const rec=[]
for(let j=0;j<8;j++){
 const V=[V1[j],0,0]
 if(j===5){
  const k=2
  for(const sign of [1,-1,0]){
    const D=add(vector(V,sign?inv5[4*k%5]:-inv5[4*k%5]),b,sign*inv5[2*k])
    rec.push({j,k:sign?k:1,u:[mod(sign),0],v:D})
  }
 }else{
  for(const sign of [1,-1])rec.push({j,k:sign,u:u[j],v:vector(V,3*sign)})
 }
}
function calc({j,k,u,v},h=[]){const r=labels[j]
 return vector(r.f([...u,...v,...h]),k)
}
let rhs=goal
const col=[]
for(const t of rec)rhs=subtract(rhs,calc(t))
for(let j=0;j<8;j++){
 const block=rec.filter(t=>t.j===j)
 const f=v=>block.reduce((s,t)=>add(s,calc({...t,v:add(t.v,v)})),vector(goal,0))
 const z=f([0,0,0])
 for(let l=0;l<3;l++)col.push(subtract(f(unit(3,l)),z))
}
for(const t of rec){
 const z=calc(t)
 for(let l=0;l<35;l++)col.push(subtract(calc(t,unit(35,l)),z))
}

// These are 24 common quartic shifts and 17 blocks of 35 higher labels.
// For the given lower inputs the whole dependence is affine.
assert.equal(col.length,619)
const S=solve(col,rhs)
assert(S)
assert.equal(S.ker.length,422)
const p=Array.from(S.c)
const out=rec.map((t,i)=>({...t,v:add(t.v,p.slice(3*t.j,3*t.j+3)),z:p.slice(24+35*i,59+35*i)}))
const sum=out.reduce((s,t)=>add(s,calc(t,t.z)),vector(goal,0))
assert.deepEqual(sum,goal)
// Recollect the conjugated labels in the original basis through degree seven.
// The direct integral replay uses exactly these signed exponents.

const names=[]
for(let i=4;i<rootCap;i++){
 const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
 if(lyndon(w))names.push([w,i])
}
names.push(['xxxxx',32],['yyyyy',63])
names.sort((a,b)=>a[0].length-b[0].length)
const mapped=out.map(t=>{
 const {j,k,u,v,z}=t
 const r=labels[j],s=dirs[r.i]
 let c=reference('Y'+s)
 const coeff=[r.a,...u,...v,...z]
 for(let i=0;i<coeff.length;i++)for(let q=0;q<coeff[i];q++)c=multiply(c,gens[i][1])
 c=multiply(c,reference('y'))
 let h=reference(s)
 const data={}
 for(let i=0;i<gens.length;i++){
   const [w,m]=names[i]
   const b=gens[i][1]
   assert.equal(b[m],1)
   const d=mod(c[m]-h[m])
   if(!d)continue
   const e=d>2?d-5:d
   data[w]=e
   for(let j=0;j<d;j++)h=multiply(h,b)
 }
 assert.deepEqual(h,c)
 return [s,data,k]
})

const filename=process.argv[2]??'Win18-prefix.json'
writeFileSync(filename,JSON.stringify({degree:11,roots:mapped},null,2))
console.log('PASS. Affine system of rank 197 on 619 coordinates. Rebuilt',filename)
}
