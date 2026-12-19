// ThreeLines12.mjs
// Adapted from Split52/Remaining.mjs. Use a fixed necessary coordinate projection.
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
// A failure after projection is sufficient, regardless of injectivity.
// Keep the Lyndon coordinates and three extra powers in degrees 5 and 10.
const coord=[]
for(let i=32;i<N;i++){
 const w=i.toString(2).slice(1)
 if(lyndon(w)||w==='00000'||w==='11111'||w==='0101010101')coord.push(i)
}
function project(a){return Uint8Array.from(coord,j=>a[j])}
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

const hot=new Map(),fixed=new Map()
function raw(j,x,y){
 const key=[j,x,y].join("-")
 if(fixed.has(key))return fixed.get(key)
 const b=logRaw(ref(dirs[j]),[[1,x],[2,y]])
 const first=log5(b),r=[]
 function visit(base,k,cost){
   if(cost<7)r.push(minus(log5(base),first))
   for(let j=k;j<Nroot;j++){
     const [w,g]=gens[j]
     if(w>cost)break
     visit(times(base,g,rootCap),j,cost-w)
   }
 }
 visit(b,3,7)
 fixed.set(key,r)
 return r
}
function full(j){
 if(hot.has(j))return hot.get(j)
 const r=span()
 for(let a=0;a<5;a++){
   const b=ref(dirs[j]+comm('x','y').repeat(a))
   function visit(base,k,cost){
     r.push(log5(base))
     for(let j=k;j<Nroot;j++){
       const [w,g]=gens[j]
       if(w>cost)break
       visit(times(base,g,rootCap),j,cost-w)
     }
   }
   visit(b,1,7)
 }
 hot.set(j,[...r.piv.values()])
 return hot.get(j)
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

// On the three marks outside the exceptions the normalized roots have
// common labels a,u. Only differences starting at the quartic survive.
const cut=d=>v=>v.slice(0,coord.filter(j=>j<(2<<d)).length)
const d9=cut(9),d10=cut(10)
const fields=dirs.map(base=>Array.from({length:5},(_,a)=>{
 const r=ref(base+comm('x','y').repeat(a)),f=log5(r)
 const high=[]
 for(let j=6;j<Nroot&&gens[j][0]<=5;j++)high.push(d10(minus(logFrom(r,[[j,1]]),f)))
 const V=Array.from({length:3},(_,j)=>d10(minus(logFrom(r,[[3+j,1]]),f)))
 const M=[1,2].map(k=>V.map((v,j)=>minus(d10(minus(logFrom(r,[[k,1],[3+j,1]]),logFrom(r,[[k,1]]))),v)))
 return {high,V,M}
}))
const smaller={}
for(let mask=0;mask<64;mask+=2){
 const D=dirs.map((w,j)=>j).filter(j=>!(mask>>j&1))
 if(D.length!==4)continue
 const H=span()
 for(const v of extra.piv.values())H.push(d10(v))
 for(let i=1;i<=5;i++)if(mask>>i&1)for(const v of full(i))H.push(d10(v))
 for(let a=0;a<5;a++)for(let b=0;b<5;b++){
   const L=D.map((j,t)=>fields[j][[0,0,a,b][t]])
   const S=span(H.piv)
   for(const v of L.flatMap(r=>[...r.high,...r.V]))S.push(v)
   for(const v of L.slice(2).flatMap(r=>r.M.flat()))S.push(v)
   const k=[S.piv.size,S.push(d10(goal))]
   smaller[k]=(smaller[k]||0)+1
 }
}
console.log(smaller)
assert.deepEqual(smaller,{"161,true":10,"169,true":240})
const stats={}
for(let mask=0;mask<64;mask+=2){
 const D=dirs.map((w,j)=>j).filter(j=>!(mask>>j&1))
 if(D.length!==3)continue
 assert.equal(D[0],0)
 const free=span(extra.piv)
 for(let j=1;j<6;j++)if(mask>>j&1)for(const v of full(j))free.push(v)
 const init=span()
 for(const v of free.piv.values())init.push(d10(v))
 const base=span(free.piv)
 for(const i of D.slice(0,2))for(const v of raw(i,0,0))base.push(v)
 for(const a of [1,2,3,4,0]){
   const L=D.map((i,t)=>fields[i][t===2?a:0])
   const H=span(init.piv)
   for(const v of L.flatMap(r=>r.high))H.push(v)
   const V=L.flatMap(r=>r.V)
   const A=span()
   for(const v of H.piv.values())A.push(d9(v))
   const lo=A.piv.size
   if(!a)for(let j=0;j<3;j++)
     assert(!A.push(d9(add(add(V[j],V[j+3]),V[j+6]))))
   for(const v of V)A.push(d9(v))
   const r=A.piv.size-lo
   assert.equal(r,a?9:6)
   if(a){
     assert(H.push(d10(goal)))
     stats.nonzero=(stats.nonzero||0)+1
     continue
   }
   const q=quotient(H,d10(goal).length)
   const solved=[]
   for(let z=0;z<125;z++){
     const e=[z%5,Math.floor(z/5)%5,Math.floor(z/25)]
     const g=q(minus(d10(goal),comb(V,[...e,...e,...e])))
     const sol=solve(L[2].M.map(arr=>q(comb(arr,e))),g)
     if(!sol)continue
     assert.equal(sol.ker.length,0)
     solved.push(z)
     const R=span(base.piv)
     for(const v of raw(D[2],...sol.c))R.push(v)
     const A11=span(),d11=cut(11)
     for(const v of R.piv.values())A11.push(d11(v))
     assert.equal(A11.piv.size,362)
     assert(A11.push(d11(goal)))
     assert.equal(R.piv.size,696)
     assert(R.push(goal))
     stats.final=(stats.final||0)+1
     console.log('Common marks',D,'quartic scalar',z,'last cubic',Array.from(sol.c),'ranks 362 to 363 and 696 to 697')
   }
   assert.deepEqual(solved,[1,2,3,4])
 }
}
assert.deepEqual(stats,{nonzero:40,final:40})
console.log('PASS. If the horizontal mark does not split through degree three, at least four others do.',stats)
