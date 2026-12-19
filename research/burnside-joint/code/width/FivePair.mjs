// FivePair.mjs
// Adapted and extended from Support.mjs and Multiplicity.mjs of
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Symmetric reference roots, projective moments, split labels and rank tests.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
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
for(let n=2;n<=degree-4;n++)checkPrimitives(n,[0,0,1,2,3,8,9,18][n])
// Check the independent fifth tensor powers used for the factor count.
const tensors=span()
for(const s of dirs)assert(tensors.push(fifth(series(s,rootCap)).slice(32,64)))

// Visit the lower set of the Newton interpolation grid, including its origin.
function rows(s) {
  const {piv,push}=span()
  let ct=0
  function visit(a,k,budget) {
    ct++
    push(log5(a))
    for(let j=k;j<gens.length;j++){
      const [cost,b]=gens[j]
      let z=a
      for(let e=1;e<=4 && e*cost<=budget;e++){
        z=times(z,b,rootCap)
        visit(z,j+1,budget-e*cost)
      }
    }
  }
  visit(series(s,rootCap),0,degree-5)
  assert.equal(ct,degree===10?59:134)
  assert.equal(piv.size,s?(degree===10?57:128):(degree===10?1:3))
  return [...piv.values()]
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
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
assert(target.slice(0,1024).every(x=>!x)&&target.some(x=>x))
const ids=dirs.map((_,i)=>i),digits=ids.slice(0,5),reference=s=>series(s,rootCap),multiply=(a,b)=>times(a,b,rootCap)
const cut = (v,d)=>v.slice(0,(2<<d)-32)
const subtract=(v,w)=>add(v,w,-1)
function add(v,w,k=1){
 const z=new Uint8Array(v.length)
 k=mod(k)
 for(let j=0;j<v.length;j++)z[j]=(v[j]+k*w[j])%5
 return z
}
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
const logs = roots.map(row=>row.map(log5))

// Fixed initial labels cancel within a pair. Evaluate the difference
// from the prefix alone on the Newton lower set, retaining all other labels.
function differences(base,start,keep) {
  const S=span()
  function visit(a,prefix,k,budget) {
    if(k>start && gens[k-1][0]>keep)S.push(subtract(log5(a),log5(prefix)))
    for(let j=k;j<gens.length;j++){
      const [cost,b]=gens[j]
      let z=a
      for(let e=1;e<=4 && e*cost<=budget;e++){
        z=multiply(z,b)
        visit(z,cost<=keep?z:prefix,j+1,budget-e*cost)
      }
    }
  }
  visit(base,base,start,degree-5)
  return [...S.piv.values()]
}
function linear(base,cost,d) {
  const ref=log5(base)
  return gens.filter(g=>g[0]===cost).map(([,b])=>
    cut(subtract(log5(multiply(base,b)),ref),d))
}
const T=project(target), zero=rows('')
function space(vs,stage) {
 const S=span()
 for(let v of vs)S.push(stage?cut(v,stage):v)
 return S
}
const masks=n=>Array.from({length:64},(_,i)=>ids.filter(j=>i>>j&1)).filter(l=>l.length===n)
const without=(a,b)=>a.filter(i=>!b.includes(i))
const inv5=[0,1,3,2,4]
const conjugate=[]
// Include both possible degree-eleven directions from simultaneous conjugation.
if(degree===11)for(let bit=0;bit<2;bit++){
 let v=new Uint8Array(T.length)
 for(let i=1024;i<2048;i++){
   let l=i+1024+1024*bit-32, r=i*2+bit-32
   v[l]=mod(v[l]-target[i])
   v[r]=mod(v[r]+target[i])
 }
 conjugate.push(v)
}
const extra=[...zero,...conjugate]
const zeros=()=>new Uint8Array(T.length)
function label(a,p){
 for(let j=0;j<p.length;j++)for(let k=0;k<mod(p[j]);k++)a=multiply(a,gens[j+1][1])
 return log5(a)
}

function quotient(A,n){
 const piv=[...A.piv].sort(([i],[j])=>i-j)
 const keep=Array.from({length:n},(_,j)=>j).filter(j=>!A.piv.has(j))
 const q=v=>{
  v=v.slice()
  for(const [j,row] of piv)if(v[j]){
    const c=5-v[j]
    for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
  }
  const z=new Uint8Array(keep.length)
  for(let i=0;i<keep.length;i++)z[i]=v[keep[i]]
  return z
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
function append(S,rows){const R=span(S.piv);for(const v of rows)R.push(v);return R}
const range=n=>Array.from({length:n},(_,i)=>i)
const unit=(n,i)=>range(n).map(j=>+(j===i))
const nz=[1,2,3,4]
const targets=[]
for(const a of nz)for(const b of digits)for(const c of nz){
 const x='x'.repeat(a),l='x'.repeat(mod(3*b)),y=l+'y'.repeat(c)+l,v=inv(y)+x+y,d=x+v+inv(x)+inv(v)
 const scaled=series(comm(comm(comm(x,d),d),d),N)
 const f=project(scaled).map(t=>mod(t*inv5[mod(a**7*c**3)]))
 assert.deepEqual(cut(f,10),cut(T,10))
 if(!targets.some(t=>!space(conjugate).push(subtract(f,t))))targets.push(f)
}
console.log("Distinct targets up to conjugation",targets.length)
assert.equal(targets.length,16)

for(const t of targets)extra.push(subtract(t,T))
const all=space([...dirs.flatMap(rows),...extra,T])
const columns=[...all.piv.keys()].sort((a,b)=>a-b)
const project2=v=>Uint8Array.from(columns,j=>v[j])
const at=d=>columns.filter(j=>j+32<(2<<d)).length
const goal=project2(T), extra2=extra.map(project2)
const timesk=(v,k)=>v.map(t=>mod(t*k))
const vals=roots.map(r=>r.map(b=>{
 const f=p=>project2(label(b,p))
 const base=f([])
 const uv=range(5).map(j=>subtract(f(unit(5,j)),base))
 const vals=range(25).map(j=>f(indices(j,2)))

 const C=differences(b,1,3).map(project2)
 // The linear-in-v coefficient of F(u,v) is affine in u.
 const mixed=range(3).map(t=>{
   const g=(i,j)=>subtract(f([i,j,...unit(3,t)]),vals[i+5*j])
   const v=g(0,0)
   const z=subtract(f([0,0,...unit(3,t).map(e=>-e)]),base)
   return [timesk(subtract(v,z),3),subtract(g(1,0),v),subtract(g(0,1),v)]
 })
 return {base,f,uv,vals,C,mixed}
}))
const slots=L=>L.map(([i,a,k])=>({i,a,k,...vals[i][a]}))
const offset=R=>comb(R.map(r=>r.base),R.map(r=>r.k))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))

// The sign and scale of the pair are temporarily normalized through ten.
const axes=digits.map(t=>[1,t]).concat([[0,1]])
const mu=(l,i)=>l===5?axes[i][0]:mod(axes[i][1]-l*axes[i][0])
function* lists(){
 for(const l of ids)for(const p of digits)for(let mask=0;mask<32;mask++){
   const L=[];let j=0
   for(const i of ids){
    if(i===l){ L.push([i,p,1],[i,p,4]);continue }
    const c=mask&(1<<j++)?1:4
    for(const a of digits){
      const k=mod(mu(l,i)*(c-a*a))
      if(k)L.push([i,a,k])
    }
   }
   yield {L,kind:l===0?'x':'y'}
 }
}
function code(L){return L.map(row=>row.join('')).sort().join('')}
const maps=[]
for(const a of nz)for(const b of digits)for(const c of nz){
 const data=axes.map(([x,y])=>{
   const X=mod(a*x+b*y),Y=mod(c*y),h=X||Y
   return [X?mod(Y*inv5[X]):5,mod(a*c*inv5[h]),h]
 })
 maps.push(data)
}
function orbits(){
 const seen=new Set(),ans=[]
 const counts={},groups={}
 for(const {L,kind} of lists()){
    counts[kind]=(counts[kind]||0)+1
    if(seen.has(code(L)))continue
    for(const map of maps){
      const U=L.map(([i,u,k])=>[map[i][0],mod(u*map[i][1]),mod(k*map[i][2])])
      const [pair,t]=ids.map(i=>U.filter(s=>s[0]===i)).sort((a,b)=>a.length-b.length)
      pair[0][2]=1;pair[1][2]=4
      const scale=mod(mu(pair[0][0],t[0][0])*inv5[mod(t.reduce((sum,[,a,k])=>sum+a*a*k,0))])
      for(const row of U)if(row[0]!==pair[0][0])row[2]=mod(row[2]*scale)
      seen.add(code(U))
    }
    groups[kind]=(groups[kind]||0)+1
    ans.push({kind,L})
 }
 console.log('cases',counts,groups,seen.size)
 assert.deepEqual(groups,{x:7,y:16})
 assert.equal(seen.size,Object.values(counts).reduce((a,b)=>a+b))
 return ans
}
const reps=orbits()
function dim8(R){
 const m=at(8)
 const cut=v=>v.slice(0,m)
 const V=R.flatMap(r=>r.uv.slice(2))
 const U=R.flatMap(r=>r.uv.slice(0,2).map(v=>timesk(v,r.k)))
 const p=quotient(space(V.map(cut)),m)
 // set first u on the first two directions to zero
 const rm=[0,1,2*R.findIndex(r=>r.i===1)]
 rm.push(rm[2]+1)
 const pick=range(34).filter(i=>!rm.includes(i))
 const expand=c=>Uint8Array.from(range(34),i=>c[pick.indexOf(i)]||0)
 const sol=solve(pick.map(i=>p(cut(U[i]))),p(cut(subtract(goal,offset(R)))))
 assert(sol)
 assert.equal(sol.ker.length,12)
 return {c:expand(sol.c),ker:sol.ker.map(expand)}
}
// Quotient first by all changes after the quartics, then by
// redistributions of quartic labels with fixed weighted means.
function through10(R){
 const hitsU=[]
 const {c,ker}=dim8(R)
 const end=at(10)
 const C=space([...R.flatMap(r=>r.C),...extra2].map(w=>w.slice(0,end)))
 assert.equal(size(C),89)
 const q=quotient(C,end)
 const by=ids.map(i=>range(17).filter(j=>R[j].i===i))
 const mixed=R.map(r=>r.mixed.map(g=>g.map(v=>q(v.slice(0,end)))))
 const tables=R.map(r=>r.vals.map(z=>timesk(q(z.slice(0,end)),r.k)))
 const toTable=u=>R.map((r,j)=>tables[j][u[2*j]+5*u[2*j+1]])
 const params=by.slice(2).flatMap(I=>range(2).map(h=>Uint8Array.from(range(34),j=>+(I.includes(j>>1)&&h===(j&1)))))
 const span0=space(params)
 const mov=ker.filter(v=>span0.push(v))
 assert.equal(mov.length,4)
 const T=q(goal.slice(0,end))
 for(let n=0;n<625;n++){
  const u=add(c,comb(mov,indices(n,4)))
  const v=mixed.map((m,j)=>m.map(([a,b,d])=>add(add(a,b,u[2*j]),d,u[2*j+1])))
  const vs=by.flatMap(([j,...I])=>I.flatMap(i=>range(3).map(h=>subtract(v[i][h],v[j][h]))))
  const z=space(vs)
  const p=quotient(z,q.n)
  const W=toTable(u).reduce((a,b)=>add(a,b))
  const Wp=params.map(vec=>p(subtract(toTable(add(u,vec)).reduce((a,b)=>add(a,b)),W)))
  const V=by.flatMap(([j])=>v[j].map(p))
  const Vp=by.slice(2).flatMap(([j])=>range(2).flatMap(h=>mixed[j].map(m=>p(m[h+1]))))
  // First allow the eight shifts times the three quartic means freely.
  const D=space([...Wp,...V,...Vp])
  const t=p(T),base=p(W)
  let hits=0
  for(const s of nz)if(!span(D.piv).push(add(base,t,-s)))hits++
  if(!hits)continue
  const rhs=subtract(goal,comb(R.map((r,j)=>r.vals[u[2*j]+5*u[2*j+1]]),R.map(r=>r.k)))
  const ms=at(8)
  const sol=solve(by.flatMap(([j])=>R[j].uv.slice(2).map(w=>w.slice(0,ms))),rhs.slice(0,ms))
  assert.equal(sol.ker.length,3)
  for(let n0=0;n0<125;n0++){
   const h=add(sol.c,comb(sol.ker,indices(n0,3)))
   const res=add(base,comb(V,h))
   const rows=Wp.map((w,j)=>add(w,comb(Vp.slice(3*j,3*j+3),h.slice(6+3*(j>>1),9+3*(j>>1)))))
   const D=space(rows)
   for(const s of nz){
    const w=add(res,t,-s)
    if(span(D.piv).push(w))continue
    const l=solve(rows,timesk(w,-1))
    for(let b=0;b<5**l.ker.length;b++){
     const x=l.ker.length?add(l.c,comb(l.ker,indices(b,l.ker.length))):l.c
     const f=add(u,comb(params,x))
     hitsU.push([s,f,[...h]])
    }
   }
  }
 }
 return hitsU
}
// Actual quartic lifts through eleven. Restore both possible pair scales.
function lift(R,H){
 const q=quotient(space([...R.flatMap(r=>r.C),...extra2]),goal.length)
 const by=ids.map(i=>range(17).filter(j=>R[j].i===i))
 const n=q.keep.filter(j=>j<at(10)).length
 const cut=v=>v.slice(0,n), high=v=>v.slice(n)
 const T=q(goal)
 console.log('lift',q.n,n)
 assert.equal(by[0].length,2)
 const indices3=range(3)
 const slots=R.map(r=>({b:r.vals.map(q),v:r.mixed.map(g=>g.map(q))}))
 const sym=indices3.flatMap(j=>range(j+1).map(k=>[j,k]))
 const Q=by.map(([i])=>sym.map(([j,k])=>{
   const r=R[i], f=w=>q(r.f([0,0,...w]))
   const a=unit(3,j), b=unit(3,k)
   const z=subtract(subtract(add(f(a.map((x,t)=>x+b[t])),slots[i].b[0]),f(a)),f(b))
   return high(j===k?timesk(z,3):z)
 }))
 const contrasts=by.flatMap(([p,...I],i)=>(i===0?[]:I.slice(i===1?1:0)).flatMap(j=>indices3.map(k=>[p,j,k])))

 for(const [s,u,h] of H)for(const d of [1,2]){
    const a=Uint8Array.from(u)
    for(let j=0;j<4;j++)a[j]=mod(3*((u[j]+u[j^2])+inv5[d]*(u[j]-u[j^2])))
    const V=slots.map(({v},j)=>v.map(([b,x,y])=>add(add(b,x,a[2*j]),y,a[2*j+1])))
    const K=R.map((r,j)=>j<2?mod(d*r.k):r.k)
    const W=comb(slots.map(({b},j)=>b[a[2*j]+5*a[2*j+1]]),K)
    const v=range(17).map(()=>[0,0,0])
    for(const [i,[p]] of by.entries())v[p]=h.slice(3*i,3*i+3)
    v[0]=v[1]=h.slice(0,3).map(e=>mod(3*e))
    const rhs=add(add(W,T,-s),comb(V.flat(),v.flat()))
    const D=contrasts.map(([p,j,k])=>subtract(V[j][k],V[p][k]))
    const sol=solve(D.map(cut),timesk(cut(rhs),-1))
    assert(sol)
    assert.equal(sol.ker.length,3)
    const base=high(rhs), J=D.map(high)
    const fun=m=>{
       const y=v.map(x=>x.slice())
       for(const [l,[p,j,k]] of contrasts.entries()){
          y[p][k]-=m[l];y[j][k]+=m[l]
       }
       const out=add(base,comb(J,m))
       for(const [i,I] of by.entries())for(const [t,[j,k]] of sym.entries()){
         const b=mod(I.reduce((b,r)=>b+y[r][j]*y[r][k]*inv5[K[r]],0))
         if(b)for(let l=0;l<out.length;l++)out[l]=(out[l]+b*Q[i][t][l])%5
       }
       return out
    }
    const f=fun(sol.c), G=sol.ker.map(v=>subtract(fun(add(sol.c,v)),f))
    for(const [i,v] of sol.ker.entries())for(let j=0;j<=i;j++)G.push(subtract(fun(add(add(sol.c,v),sol.ker[j])),f))
    const S=space(G)
    assert(S.push(f))
    ranks[size(S)-1]++
 }
}
const ranks=[0,0],counts={}
for(const [i,{L}] of reps.entries()){
 const R=slots(L)
 const H=through10(R)
 if(H.length){
   console.log('Degree-ten survivors',i,H.length,L.map(r=>r.join('')).join(' '))
   counts[i]=H.length
   assert(H.every(([,u])=>u[2]||u[3]))
   lift(R,H)
 }
}
assert.deepEqual(counts,{2:10320,6:20})
assert.deepEqual(ranks,[20000,680])
console.log('PASS. All 20680 lifts fail through degree eleven. Quartic ranks zero and one:',ranks)
