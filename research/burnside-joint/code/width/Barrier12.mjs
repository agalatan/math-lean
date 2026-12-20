// Barrier12.mjs
// Adapted from Split52/Remaining.mjs. Retain all coefficients in every test.
import assert from 'node:assert/strict'
const degree=12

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
// In degree n the additive coproduct splits a word in all ways preserving
// relative order in each of two subsequences. Keep multiplicities.
function checkPrimitives(n,expected){
  const m=1<<n, split=new Map()
  for(let col=0;col<m;col++)for(let mask=1;mask<m-1;mask++){
    let left=1, right=1
    for(let i=n-1;i>=0;i--){
      const bit=(col>>i)&1
      if(mask>>i&1) left=left*2+bit
      else right=right*2+bit
    }
    const key=left*(2*m)+right
    if(!split.has(key))split.set(key,new Uint8Array(m))
    const row=split.get(key)
    row[col]=(row[col]+1)%5
  }
  const rel=span(), lie=span()
  for(const row of split.values())rel.push(row)
  assert.equal(m-rel.piv.size,expected)
  for(const [cost,z] of gens)if(cost===n-1){
    assert.equal(z[1],1)
    assert(z.slice(2,m).every(t=>!t))
    const v=z.slice(m,2*m)
    for(const row of split.values())
      assert.equal(row.reduce((t,c,i)=>t+c*v[i],0)%5,0)
    assert(lie.push(v))
  }
  assert.equal(lie.piv.size,expected)
}
for(let n=2;n<=degree-4;n++)checkPrimitives(n,[0,0,1,2,3,8,9,18,30][n])
// Check the independent fifth tensor powers used for the factor count.
const tensors=span()
for(const s of dirs)assert(tensors.push(fifth(series(s,rootCap)).slice(32,64)))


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
// Zero-vector roots and changes to the target after normalization.
const Nroot=gens.length
assert.equal(Nroot,71)
const unit=(n,i)=>Array.from({length:n},(_,j)=>+(j===i))
const add=(a,b,k=1)=>a.map((x,j)=>mod(x+k*b[j]))
const minus=(a,b)=>add(a,b,-1)
function logRaw(base,coords){
 let h=base
 for(const [j,n] of coords)for(let t=0;t<mod(n);t++)h=times(h,gens[j][1],rootCap)
 return h
}
const logFrom=(b,c)=>log5(logRaw(b,c))
const ref=w=>series(w,rootCap)
const goal=project(series(word,N))
const extra=span()

const z=(...q)=>logFrom(gens[0][1],q.map((v,j)=>[j+1,v]))
for(let i=0;i<3;i++)for(let j=0;j+i<3;j++)extra.push(z(i,j))
for(let j=0;j<3;j++)extra.push(z(0,0,...unit(3,j)))
assert.equal(extra.piv.size,9)
function vary(s,t){return minus(project(series(word.replace(/[xyXY]/g,c=>({x:s,X:inv(s),y:t,Y:inv(t)})[c]),N)),goal)}
for(const w of [bracket("xxy"),bracket("xyy")])for(const e of [vary('x'+w,'y'),vary('x','y'+w)])extra.push(e)
for(const w of ["x","y","xx","xy","yx","yy"])extra.push(minus(project(series(inv(w)+word+w,N)),goal))
assert.equal(extra.piv.size,18)
// All horizontal logarithms. Fix the area, interpolate the rest at cost seven.
const common=span(extra.piv)
for(let a=0;a<5;a++){
 const b=ref('x'+comm('x','y').repeat(a))
 function visit(base,k,cost){
  common.push(log5(base))
  for(let j=k;j<Nroot;j++){
   const [w,g]=gens[j]
   if(w>cost)break
   visit(times(base,g,rootCap),j,cost-w)
  }
 }
 visit(b,1,7)
}
assert.equal(common.piv.size,281)
// Add the spans of differences from changing degrees four and higher.
function testStem(inputs){
 const S=span(common.piv)
 for(let i=1;i<=5;i++){
  const [x,y]=inputs[i-1]
  const b=logRaw(ref(dirs[i]),[[1,x],[2,y]])
  const first=log5(b)
  function visit(base,k,cost){
   if(cost<7)S.push(minus(log5(base),first))
   for(let j=k;j<Nroot;j++){
    const [w,g]=gens[j]
    if(w>cost)break
    visit(times(base,g,rootCap),j,cost-w)
   }
  }
  visit(b,3,7)
 }
 assert.equal(S.piv.size,559)
 assert(S.push(goal))
 assert.equal(S.piv.size,560)
 console.log('Degree 12',inputs,'rank 559 to 560')
}

const inv5=[0,1,3,2,4]
function quotient(A,n){
 const piv=[...A.piv].sort(([i],[j])=>i-j)
 const keep=Array.from({length:n},(_,j)=>j).filter(j=>!A.piv.has(j))
 const q=v=>{
  v=v.slice()
  for(const [j,row] of piv)if(v[j]){
    const c=5-v[j]
    for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
  }
  return Uint8Array.from(keep,j=>v[j])
 }
 return Object.assign(q,{n:keep.length,keep})
}
function comb(rows,c){
 const out=new Uint8Array(rows[0].length)
 for(let i=0;i<c.length;i++) if(c[i])for(let j=0;j<out.length;j++)out[j]=(out[j]+rows[i][j]*c[i])%5
 return out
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
// Truncate through nine or ten as needed.
const d9=v=>v.slice(0,1024-32),d10=v=>v.slice(0,2048-32)
const H0=span()
for(const x of common.piv.values())H0.push(d10(x))
const tmp=Array.from({length:5},(_,t)=>Array.from({length:5},(_,a)=>{
 const r=ref(dirs[t+1]+comm("x","y").repeat(a)),L=log5(r)
 const high=[]
 for(let j=6;j<Nroot&&gens[j][0]<=5;j++)high.push(d10(minus(logFrom(r,[[j,1]]),L)))
 const w=Array.from({length:3},(_,j)=>d10(minus(logFrom(r,[[3+j,1]]),L)))
 return {w,high}
}))
const stats={}
for(let n=1;n<125;n++){
 const digits=[0,0,n%5,Math.floor(n/5)%5,Math.floor(n/25)]
 const L=digits.map((a,i)=>tmp[i][a])
 const H=span(H0.piv)
 for(const x of L.flatMap(r=>r.high))H.push(x)
 const S=span()
 for(const x of H.piv.values())S.push(d9(x))
 const m=S.piv.size
 for(const x of L.flatMap(r=>r.w))S.push(d9(x))
 const k=[S.piv.size-m,H.push(d10(goal))]
 stats[k]=(stats[k]||0)+1
}
assert.deepEqual(stats,{'15,true':124})
console.log('124 nonzero quadratic stems excluded through ten.')

// Zero stem. The degree-nine kernel is the common quartic sum.
const H=span()
for(const x of common.piv.values())H.push(d10(x))
const V=[],M=[]
for(let i=1;i<=5;i++){
 const r=ref(dirs[i]),L=log5(r)
 for(let j=6;j<Nroot&&gens[j][0]<=5;j++)H.push(d10(minus(logFrom(r,[[j,1]]),L)))
 const w=Array.from({length:3},(_,j)=>d10(minus(logFrom(r,[[3+j,1]]),L)))
 V.push(...w)
 if(i>=3)for(let k=1;k<=2;k++)M.push(w.map((v,j)=>minus(d10(minus(logFrom(r,[[k,1],[3+j,1]]),logFrom(r,[[k,1]]))),v)))
}
const A=span()
for(const v of H.piv.values())A.push(d9(v))
for(let j=0;j<3;j++)assert(!A.push(d9(V.filter((_,k)=>k%3===j).reduce((a,b)=>add(a,b)))))
const n=A.piv.size
for(const x of V)A.push(d9(x))
assert.equal(A.piv.size-n,12)
assert.equal(H.piv.size,104)
const solved=[]
const q=quotient(H,d10(goal).length)
for(let z=0;z<125;z++){
 const e=[z%5,Math.floor(z/5)%5,Math.floor(z/25)]
 const g=q(minus(d10(goal),comb(V,Array(5).fill(e).flat())))
 const sol=solve(M.map(arr=>q(comb(arr,e))),g)
 if(!sol)continue
 assert.equal(sol.ker.length,0)
 solved.push(z)
 testStem([[0,0],[0,0],...Array.from({length:3},(_,j)=>[sol.c[2*j],sol.c[2*j+1]])])
}
assert.deepEqual(solved,[1,2,3,4])
console.log('PASS. At least one nonhorizontal line must split through cubic degree.')
