// Eight17.mjs
// Adapted from TwoExtra.mjs and Split52/Remaining.mjs, itself derived from
// Support.mjs and Multiplicity.mjs of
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
function append(S,rows){const R=span(S.piv);for(const v of rows)R.push(v);return R}
const range=n=>Array.from({length:n},(_,i)=>i)
const unit=(n,i)=>range(n).map(j=>+(j===i))
const {columns,stored}=(()=>{
 const all=space([...dirs.flatMap(rows),...extra,T])
 const columns=[...all.piv.keys()].sort((a,b)=>a-b)
 const narrow=v=>Uint8Array.from(columns,j=>v[j])
 const stored=roots.map(r=>r.map(b=>{
   const f=p=>narrow(label(b,p))
   const base=f([])
   const uv=range(5).map(j=>subtract(f(unit(5,j)),base))
   const B=differences(b,1,2).map(narrow)

   const vals=range(25).map(j=>f(indices(j,2)))
   const C=differences(b,1,3).map(narrow)
   return {base,uv,B,C,vals}
 }))
 return {columns,stored}
})()
const project2=v=>Uint8Array.from(columns,j=>v[j])
const at=d=>columns.filter(j=>j+32<(2<<d)).length
const goal=project2(T), extra2=extra.map(project2)
const vals=stored.map((r,i)=>r.map((v,a)=>({...v,f:p=>project2(label(roots[i][a],p))})))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))
const elt=(r,x,y)=>r.vals[mod(x)+5*mod(y)]
const vector=(v,j)=>v.map(t=>mod(t*j))
const cube=range(25).map(i=>indices(i,2))
function diff(r,x,y){
 const v=elt(r,0,0),b=subtract(elt(r,x,y),v)
 function step(p,q){return subtract(subtract(elt(r,p+x,q+y),elt(r,p,q)),b)}
 return {b,rows:[[1,0],[0,1],[2,0],[0,2],[1,1]].map(([p,q])=>step(p,q))}
}
function both(r){return [...diff(r,1,0).rows,...diff(r,0,1).rows]}

// Placement representatives. Five-mark cases are redefined below.
const d8=v=>v.slice(0,at(8)),d9=v=>v.slice(0,at(9)),d10=v=>v.slice(0,at(10))
const zeroAt=space(extra2.map(d10))
const goal10=d10(goal)
const pairs=digits.flatMap(a=>digits.filter(b=>a<b).map(b=>[a,b]))
const triples=pairs.flatMap(([a,b])=>digits.filter(c=>b<c).map(c=>[a,b,c]))
const tab=vals.map((r,i)=>r.map((v,a)=>{
 const {uv,B}=v
 const Q=both(v)
 const H=[...B,...Q,...uv.slice(0,2)]
 const trim=A=>[...space(A.map(d10)).piv.values()]
 const c=uv.slice(0,2)
 const q=uv.slice(2)
 return {...v,i,a,c8:c.map(d8),q8:q.map(d8),q9:q.map(d9),C10:trim(v.C),H10:trim(H),B10:trim(B),Q10:trim(Q),Q}
}))
const cases=[[[0,5],1],[[5,1],0],[[5,1],3],[[5,1],2],[[0,5]],[[5,1]],[[0]],[[5]]]
function* lists(j){
 const [splits,miss]=cases[j]
 const rest=ids.filter(i=>!splits.includes(i)&&i!==miss)
 const ss=rest.slice(0,2).map(i=>tab[i][0])
 function* rec(S,t){
   if(t<rest.length){
     for(const a of digits)yield* rec([...S,tab[rest[t]][a]],t+1)
     return
   }
   if(splits.length===2){
     const [a,b]=splits
     for(const p of pairs)for(const r of pairs)yield [...S,...p.map(x=>tab[a][x]),...r.map(x=>tab[b][x])]
   }else{
     for(const p of triples)yield [...S,...p.map(x=>tab[splits[0]][x])]
   }
 }
 yield* rec(ss,2)
}
function compact(L){return L.map(r=>5*r.i+r.a)}
function recover(arr){return arr.map(t=>tab[Math.floor(t/5)][t%5])}
function count(obj,key){obj[key]=(obj[key]||0)+1}
function lift(L,key){
 return append(zeroAt,L.flatMap(r=>r[key]))
}
function urank(L){
 const S=space(L.flatMap(r=>r.q8))
 assert.equal(size(S),15)
 const R=append(S,L.flatMap(r=>r.c8))
 return size(R)-15
}
function enumk(k,cb){
 const walk=(j,v)=>{
   if(j===k.length)cb(v)
   else for(const a of digits)walk(j+1,add(v,k[j],a))
 }
 walk(0,vector(k[0],0))
}
// w17
const five=[[[5,1,3],0],[[1,2,3],5],[[0,1,2],5],[[0,1,4],5]]
function* sets(j){
 if(j>=4){yield* lists(j);return}
 const [X,n]=five[j]
 const rest=ids.filter(i=>!X.includes(i)&&i!==n)
 for(const x of pairs)for(const y of pairs)for(const z of pairs)
    yield [...rest.map(i=>tab[i][0]), ...[x,y,z].flatMap((p,j)=>p.map(a=>tab[X[j]][a]))]
}
const dirm=[[0,0],[1,0],[1,1],[1,2],[1,3],[1,4],[0,1]]
for(const r of tab.flat()){
 r.D=dirm.map(([x,y])=>{const f=(x,y)=>elt(r,x,y)
 const b=subtract(add(f(x,y),f(-x,-y)),vector(f(0,0),2))
 const q=[[1,0],[0,1]].map(([i,j])=>subtract(subtract(add(f(x+i,y+j),f(-x+i,-y+j)),vector(f(i,j),2)),b))
 return {b,q}
 })
 r.D10=r.D.map(v=>d10(v.b))
}
for(const r of tab.flat()){
  r.tail=r.C10
  const F=(x,y,j=-1)=>d10(r.f([x,y,...unit(3,j)]))
  const f=(x,y)=>d10(elt(r,x,y))
  r.lin=range(3).map(j=>subtract(F(0,0,j),f(0,0)))
  r.mix=[[1,0],[0,1]].map(([x,y])=>range(3).map(j=>subtract(subtract(F(x,y,j),f(x,y)),r.lin[j])))
}
// w17u
for(const r of tab.flat()){
  r.qd=[1,2,6].map(k=>r.D10[k])
}
// w17f
const ivect=(v,j)=>Uint8Array.from([...v,...unit(3,j)])
function fast(noZ=false){
 for(const j of (noZ?[4,5]:[0,1,2,3,4,5])){
 const stats={},hits=[]
 let last, g, t,R,G,K,miss
 for(const L of sets(j)){
  const s=j<4?2:4
  const prefix=compact(L.slice(0,s)).join(',')
  if(last!==prefix){
   last=prefix
   const D=[...new Set([...L.slice(0,s),...L.slice(s).flatMap(r=>tab[r.i])])]
   R=space([...(noZ?[]:extra2.map(d10)),...D.flatMap(r=>r.C10)])
   G=space([...R.piv.values(),...D.flatMap(r=>r.mix.flat())])
   const p=quotient(G,at(10)), q=quotient(R,at(10))
   for(const r of D){
    r.V=r.lin.map((v,i)=>noZ?ivect(p(v),i):p(v))
    r.Q=r.qd.map(v=>noZ?ivect(p(v),-1):p(v))
    r.V0=r.lin.map(q)
    r.D0=r.D10.map(q)
    r.M=r.mix.map(row=>row.map(q))
   }
   t=noZ?ivect(p(goal10),-1):p(goal10)
   g=q(goal10)
   miss=L.slice(0,4).every(r=>!r.a)
  }
  if(j>=4&&miss!==noZ)continue
  if(!noZ)assert.equal(urank(L),16)
  const V=L.flatMap(r=>r.V)
  const A=space(V)
  for(const [i,T] of L.entries()){
   const G=append(A,T.Q)
   if(G.push(t))continue
   const sol=solve([...V,...T.Q],t)
   const {ker,c}=sol
   const k=c.slice(24)
   if(ker.length||k[1]||k[2]||!k[0]){
    assert.fail("Unexpected quartic or cubic quadratic moment")
   }
   const rhs=subtract(add(g,T.D0[1],-k[0]),comb(L.flatMap(r=>r.V0),c.slice(0,24)))
   const m=L.flatMap((r,n)=>[...(n===i?r.M[0]:[]),...r.M.map(rows=>comb(rows,c.slice(3*n,3*n+3)))])
   const solved=solve(m,rhs)
   count(stats,[ker.length,'e1',T.i,!!solved])
   if(solved)hits.push([compact(L),i,k[0],[...c.slice(0,24)]])
  }
 }
 console.log(j,noZ,stats,hits.length)
 if(j===5&&!noZ){assert.equal(hits.length,64);f5(hits)}else assert.equal(hits.length,0)
 }
}

// w17i
const tgts=[1,2,3,4].map(a=>{let w=word.replace(/[xX]/g,t=>t.repeat(a))
  return vector(project2(project(series(w,N))),a)
})
for(const T of tgts)assert.deepEqual(d10(T),goal10)
function pre11(L){
 for(const r of L){
  if(r.post)continue
  const {uv,f,base}=r
  const ref=(x,y,j)=>subtract(f([x,y,...unit(3,j)]),elt(r,x,y))
  const M=[[1,0],[0,1]].map(([x,y])=>range(3).map(j=>subtract(ref(x,y,j),uv[2+j])))
  const P=range(3).map(i=>range(3).map(j=>subtract(subtract(subtract(f([0,0,...add(unit(3,i),unit(3,j))]),uv[2+i]),uv[2+j]),base)))
  const q=range(3).map(j=>add(uv[j+2],P[j][j],-3))
  const G=range(8).map(i=>{
    const v=(x,y)=>subtract(f([x,y,0,0,0,...unit(8,i)]),elt(r,x,y))
    const z=v(0,0)
    return [z,subtract(v(1,0),z),subtract(v(0,1),z)]
  })
  const high=differences(roots[r.i][r.a],14,4).map(project2)
  r.post={M,P,q,G,high}
 }
}
// w17j
function f5(hits){
 const stats={}
 for(const [a,i,k,v] of hits){
  const L=recover(a)
  const r=L[i]
  assert.equal(r.i,0)
  assert(v.every((x,j)=>!(j%3)||!x))
  pre11(L)
  const stem=L.findIndex((s,n)=>s.i&&v[3*n])
  assert(stem>=0 && v[3*i])
  const active=L.map((s,n)=>n).filter(n=>n!==i&&n!==stem&&v[3*n])
  const Q=add(comb(L.flatMap(s=>s.post.q),v),r.D[1].b,k)
  const m=[...r.post.M[0],...active.flatMap(n=>L[n].post.M.map(cols=>vector(cols[0],v[3*n])))]
  const P=quotient(lift(L,'C10'),at(10))
  const sol=solve(m.map(d10).map(P),P(d10(subtract(goal,Q))))
  if(!sol){count(stats,['fail10']);continue}
  const H=space([...extra2,...L.flatMap((s,n)=>!v[3*n]?s.C:[...s.post.high,...(n===i?s.post.G.flatMap(([b,e])=>[b,e]):n===stem?s.post.G.map(([b])=>b):[])]), ...L.flatMap((s,n)=>n===i?s.post.P.flat():!v[3*n]?[]:s.post.P.map(row=>row[0]))])
  const z=quotient(H,at(11))
  const g=tgts.map(T=>z(subtract(T,Q)))
  const U=m.map(z)
  const W=active.map(n=>L[n].post.G.map(cols=>cols.map(z)))
  const broad=space([...W.flat(2),...U])
  const ok=g.map(v=>!span(broad.piv).push(v))
  if(!ok.some(Boolean)){count(stats,['broad']);continue}
  assert.equal(sol.ker.length,1)
  assert.equal(size(H),218)
  let passed=0,ct=0
  enumk(sol.ker,t=>{
    const f=add(sol.c,t)
    const s=space(W.flatMap((cols,j)=>cols.map(([b,c,d])=>add(add(b,c,f[3+2*j]),d,f[4+2*j]))))
    const y=comb(U,f)
    if(g.some(T=>!span(s.piv).push(subtract(T,y))))passed++
    ct++
  })
  count(stats,[sol.ker.length,passed,ct])
 }
 assert.deepEqual(stats,{broad:52,"1,0,5":12})
 console.log("Degree eleven",stats)
}
// w17s
function integralStem(){
 for(const i of [0,5]){
 const other=ids.filter(k=>i!==k)
 const X=tab[i]
 const S=space([...X.flatMap(r=>r.H10)])
 const stats={}
 for(let n=0;n<1;n++){
   const L=other.map((j,t)=>tab[j][t<2?0:indices(n,3)[t-2]])
   const H=append(S,L.flatMap(r=>r.C10))
   if(!H.push(goal10))throw 1234
   for(const t of L){
     const HH=append(S,L.flatMap(r=>r.C10))
     const h=append(HH,t.mix.flat())
     const q=quotient(h,at(10)),g=q(goal10)
     const hits=[]
     for(let j=0;j<7;j++){
      const d=q(t.D10[j])
      for(let k=1;k<=4;k++)if(g.every((x,l)=>x===mod(k*d[l])))hits.push([j,k])
     }
     assert(!hits.length)
   }
 }
 console.log("Zero stem integral",i)
 }
}

// w17g
function stem17(){
 for(const i of [0,5]){
 const other=ids.filter(k=>i!==k)
 const X=tab[i]
 const S=space([...extra2.map(d10),...X.flatMap(r=>r.H10)])
 const stats={}
 const hits=[]
 for(let n=1;n<125;n++){
   const L=other.map((j,t)=>tab[j][t<2?0:indices(n,3)[t-2]])
   const H=append(S,L.flatMap(r=>r.C10))
   const A=space([...H.piv.values()].map(d9))
   const R=append(A,L.flatMap(r=>r.q9))
   const B=space([...A.piv.values(),...L.flatMap(r=>r.q9)].map(d8))
   const U=append(B,L.flatMap(r=>r.c8))
   assert.equal(size(U)-size(B),10)
   assert.equal(size(R)-size(A),15)
   const q=quotient(append(H,L.flatMap(r=>r.mix.flat())),at(10)),g=q(goal10)
   const h=quotient(H,at(10)),p=h(goal10)
   const V=L.flatMap(r=>r.lin)
   const Vq=V.map(q),Vh=V.map(h)
   assert(span(H.piv).push(goal10))
   for(const [a,t] of L.entries()){
     const sol=solve([...Vq,...t.qd.map(q)],g)
     if(!sol)continue
     const {c,ker}=sol
     const k=c.slice(15)
     count(stats,[a,ker.length,k.join('')])
     if(ker.length||k[1]||k[2]){hits.push([n,a,0]);continue}
     const rhs=subtract(add(p,h(t.D10[1]),-k[0]),comb(Vh,c.slice(0,15)))
     const m=L.flatMap((r,n)=>n===a&&k[0]?r.mix[0].map(h):r.mix.map(rows=>h(comb(rows,c.slice(3*n,3*n+3)))))
     if(!space(m).push(rhs))hits.push([n,a,k[0]])
   }
 }
 assert(!hits.length)
 console.log("Nonzero stems",i,stats)
 }
}

fast()
fast(true)
stem17()
integralStem()
