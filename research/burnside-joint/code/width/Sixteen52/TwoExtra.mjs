// TwoExtra.mjs
// Adapted from Split52/Remaining.mjs, itself derived from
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
   return {base,uv,B,vals}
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

// Placement representatives. Only cases 4 and 6 require degree eleven.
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
 return {...v,i,a,c8:c.map(d8),q8:q.map(d8),q9:q.map(d9),H10:trim(H),B10:trim(B),Q10:trim(Q),Q}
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
function test(j,expected){
 const stats={},hits=[]
 for(const L of lists(j)){
  const r=urank(L)
  if(L.length*2===r){
   const S=lift(L,'B10')
   if(j<4){
    for(let i=0;i<3;i++){
     const triples=L.slice(0,3).filter((_,h)=>i!==h)
     const ok=!append(S,triples.flatMap(r=>r.Q10)).push(goal10)
     count(stats,[r,ok])
     if(ok)hits.push([compact(L),i])
    }
   }else{
    const ok=!S.push(goal10)
    count(stats,[r,ok])
    if(ok)hits.push([compact(L),-1])
   }
  }else{
   const ok=!lift(L,'H10').push(goal10)
   count(stats,[r,ok])
   if(ok)hits.push([compact(L),-2])
  }
 }
 console.log('case',j,stats,'hits',hits.length)
 assert.deepEqual(stats,expected)
 return hits
}

// Enumerate weighted cubic sums modulo the quartic columns through eight,
// or quartic sums modulo fifth-degree columns through nine.
const cutAt=d=>v=>v.slice(0,at(d))
function kernels(L,deg){
 const h=deg===8 ? L.flatMap(r=>r.q8) : L.flatMap(r=>(r.high9??=linear(roots[r.i][r.a],4,degree).map(project2).map(d9)))
 const t=deg===8?L.flatMap(r=>r.c8):L.flatMap(r=>r.q9)
 const R=space(h)
 const p=quotient(R,at(deg))
 return solve(t.map(p),p(goal.slice(0,at(deg)))).ker
}
function enumk(k,cb){
 const walk=(j,v)=>{
   if(j===k.length)cb(v)
   else for(const a of digits)walk(j+1,add(v,k[j],a))
 }
 walk(0,vector(k[0],0))
}
const cubeD=tab.map(row=>row.map(r=>cube.map(([x,y])=>diff(r,x,y))))
function cubic(L,d,sol){
 const t=cutAt(d)
 const R=space([...extra2,...L.flatMap(r=>r.B)].map(t))
 const p=quotient(R,at(d)),g=p(t(goal))
 const tables=L.map(r=>cubeD[r.i][r.a].map(({b,rows})=>({b:p(t(b)),rows:rows.map(z=>p(t(z)))})))
 const hits=[]
 function one(v){
  const blocks=tables.map((r,j)=>r[v[2*j]+5*v[2*j+1]])
  const S=space(blocks.flatMap(b=>b.rows))
  const z=blocks.reduce((a,t)=>subtract(a,t.b),g)
  if(!S.push(z))hits.push([...v])
 }
 if(sol)sol.forEach(one)
 else enumk(kernels(L,8),one)
 return hits
}

// Pair midpoint formulas through ten for all thirty slots.
for(const r of tab.flat()){
  r.tail=differences(roots[r.i][r.a],3,3).map(project2).map(d10)
  const F=(x,y,j=-1)=>d10(r.f([x,y,...unit(3,j)]))
  const f=(x,y)=>d10(elt(r,x,y))
  r.lin=range(3).map(j=>subtract(F(0,0,j),f(0,0)))
  r.mix=[[1,0],[0,1]].map(([x,y])=>range(3).map(j=>subtract(subtract(F(x,y,j),f(x,y)),r.lin[j])))
  r.cases=cube.map(([x,y])=>{
    const d=f(x,y),g=f(-x,-y)
    const b=vector(subtract(d,g),3)
    const q=[[1,0],[0,1]].map(([a,b])=>subtract(subtract(f(x+a,y+b),d),subtract(f(a,b),f(0,0))))
    const m=range(3).map(j=>add(vector(r.mix[0][j],x),r.mix[1][j],y))
    return {b,q,m}
  })
}
function nonzeroCubic(L,v,finish){
 const D=L.map((r,j)=>r.cases[v[2*j]+5*v[2*j+1]])
 const V=L.flatMap(r=>r.lin)
 const hv=D.flatMap((r,j)=>v[2*j]||v[2*j+1]?r.q:[])
 const hm=D.flatMap((r,j)=>v[2*j]||v[2*j+1]?r.m:[])
 const rhs=D.reduce((v,r)=>subtract(v,r.b),goal10)
 const H=lift(L,'tail')
 // Free the horizontal mixed terms. Unknowns are the 24 weighted quartic
 // differences, six horizontal cubic centers and six scaled cubic centers
 // on the last three undoubled marks. Restore the mixed terms below.
 const p=quotient(append(H,[...hm,...L.slice(5).flatMap(r=>r.mix.flat())]),at(10))
 const m=L.flatMap(r=>r.mix).map(rows=>rows.map(p)).slice(4,10)
 const aug=m.map(rows=>rows[0])
 const shifted=solve([...V,...hv].map(p).concat(aug),p(rhs))
 assert.equal(shifted.ker.length,4)
 const g=quotient(append(H,hm),at(10)),h=g(rhs)
 const linear=[...V,...hv].map(g).concat(L.slice(2,5).flatMap(r=>r.mix.map(q=>g(q[0]))))
 const cross=L.slice(5).flatMap(r=>r.mix.map(q=>q.map(g)))
 const hits=[]
 enumk(shifted.ker,w=>{
  const z=add(shifted.c,w)
  if(!z[0])return
  assert.deepEqual([...z.slice(0,15)],range(5).flatMap(()=>[z[0],0,0]))
  const a=comb(linear,z)
  for(let i=0;i<6;i++) {
   let j=15+3*(i>>1)
   const m=comb(cross[i],z.slice(j,j+3))
   for(let x=0;x<a.length;x++)a[x]=mod(a[x]+m[x]*z[24+i])
  }
  if(a.every((x,j)=>x===h[j]))hits.push([...z])
 })
 assert.equal(hits.length,100)
 for(const z of hits)assert.deepEqual(finish(v,z),[72,false])
}

// Degree eleven. Keep the same quartic center in its polarization and in
// the mixed term, and the same cubic center in all degree-five columns.
function setup(L){
 assert.equal(gens[14][0],5)
 const hi=space([...extra2,...L.flatMap(r=>differences(roots[r.i][r.a],14,4).map(project2))])
 const p=quotient(hi,at(11))
 const list=L.map(r=>{
  if(!r.post){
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
   r.post={M,P,q,G}
  }
  const {M,P,q,G}=r.post
  return {r,M:M.map(u=>u.map(p)),P:P.map(u=>u.map(p)),q:q.map(p),G:G.map(u=>u.map(p)),c:r.vals.map(p)}
 })
 return function finish(v,z){
  const u=[0,0,0,0,...vector(z.slice(30),inv5[z[0]]),...z.slice(24,30)]
  let b=p(goal)
  const S=span()
  for(let i=0;i<8;i++){
   const {M,P,q,G,c}=list[i]
   const x=u[2*i],y=u[2*i+1],d=v[2*i]
   const V=z.slice(3*i,3*i+3)
   const W=c[mod(x+3*d)+5*y],Y=c[mod(x-3*d)+5*y]
   b=subtract(b,subtract(W,Y))
   if(d){
    // A weight is ±1 or ±2. Negation merely swaps the endpoints.
    const W2=c[mod(x-d)+5*y],Y2=c[mod(x+d)+5*y] // d/(2*2)=4*d
    S.push(add(subtract(W,Y),subtract(W2,Y2),-2))
   }
   b=subtract(b,comb(q,V))
   b=add(b,comb(M[0],V),-x)
   b=add(b,comb(M[1],V),-y)
   for(let j=0;j<3;j++)S.push(add(comb(P[j],V),M[0][j],d))
   for(const [A,B,C] of G){
     S.push(add(add(A,B,x),C,y))
     if(d)S.push(B)
   }
  }
  return [size(S),!S.push(b)]
 }
}
// Double splits. Every placement has two independent undoubled marks first.
function doubleSplits(){
 const expected=[
  ...Array(4).fill({'14,false':1500}),
  {'14,true':88,'14,false':12,'16,false':2400},
  {'14,false':100,'16,false':2400}]
 const stats={}
 for(let j=0;j<=5;j++){
  const hits=test(j,expected[j])
  for(const [a,i] of hits){
   assert.equal(j,4)
   assert.equal(i,-2)
   const L=recover(a)
   const sol=cubic(L,10)
   const sol2=sol.length?cubic(L,11,sol):[]
   count(stats,[sol.length,sol2.length])
   if(!sol2.length)continue
   assert.equal(sol2.length,1)
   assert(!sol2[0].some(Boolean))
   const K=kernels(L,9)
   assert.equal(K.length,3)
   const H=lift(L,'tail')
   const p=quotient(H,at(10)),g=p(goal10)
   const m=L.flatMap(r=>r.mix).map(rows=>rows.map(p)),l=L.flatMap(r=>r.lin).map(p)
   enumk(K,v=>{
    const u=subtract(g,comb(l,v))
    const s=space(m.map((A,i)=>comb(A,v.slice(3*(i>>1),3*(i>>1)+3))))
    assert(s.push(u))
   })
  }
 }
 assert.deepEqual(stats,{'4,0':16,'0,0':48,'5,1':24})
 console.log('Double splits excluded. Cubic passes at 10 and 11',stats)
}

// Triple split. Discard all changes on one mark. At a nonzero stem the
// remaining pairs agree through degree four, and the higher span misses T.
function stems(){
 for(const i of [0,5]){
  const other=ids.filter(k=>i!==k)
  const X=tab[i]
  const S=space([...extra2.map(d10),...X.flatMap(r=>r.H10)])
  for(let n=0;n<125;n++){
   const L=other.map((j,t)=>tab[j][t<2?0:indices(n,3)[t-2]])
   const H=append(S,L.flatMap(r=>r.tail))
   const A=space([...H.piv.values()].map(d9))
   const R=append(A,L.flatMap(r=>r.q9))
   const B=space([...A.piv.values(),...L.flatMap(r=>r.q9)].map(d8))
   const U=append(B,L.flatMap(r=>r.c8))
   assert.equal(size(U)-size(B),n?10:8)
   assert.equal(size(R)-size(A),n?15:12)
   if(!n&&i===0)commonDifference(L,A,H)
   assert(H.push(goal10))
  }
 }
 for(const L of [...lists(7)].slice(0,10)){
   assert(L.slice(0,5).every(r=>!r.a))
   assert(lift(L,'H10').push(goal10))
 }
 console.log('Triple split reduced to horizontal, all five other labels zero.')
}
function commonDifference(L,A,H){
 const p=quotient(H,at(10)),g=p(goal10)
 const m=L.flatMap(r=>r.mix).map(rows=>rows.map(p))
 const lin=range(3).map(i=>L.reduce((s,r)=>add(s,r.lin[i]),vector(goal10,0)))
 for(const z of lin)assert(!A.push(d9(z)))
 const hits=[]
 for(let j=0;j<125;j++){
  const e=indices(j,3)
  const S=space(m.map(z=>comb(z,e)))
  if(!S.push(subtract(g,comb(lin.map(p),e))))hits.push(j)
 }
 assert.deepEqual(hits,[1,2,3,4])
}
// Check the remaining zero cubic differences, including all quartic directions.
function zeroCubic(L){
 const K=kernels(L,9)
 assert.equal(K.length,6)
 for(let i=0;i<6;i++)assert.deepEqual([...K[i].slice(0,15)],range(5).flatMap(()=>unit(3,i)))
 const H=lift(L,'tail')
 const p=quotient(H,at(10)),g=p(goal10)
 const m=L.flatMap(r=>r.mix).map(rows=>rows.map(p)),l=L.flatMap(r=>r.lin).map(p)
 for(let j=1;j<=4;j++)enumk(K.slice(3),w=>{
    const v=add(w,K[0],j)
    const u=subtract(g,comb(l,v))
    const h=m.map((A,i)=>comb(A,v.slice(3*(i>>1),3*(i>>1)+3)))
    assert(space(h).push(u))
 })
}
function horizontal(){
 const stats={}
 for(const L of [...lists(6)].slice(0,10)){
  assert(L.slice(0,5).every(r=>!r.a))
  const V=cubic(L,10)
  const W=cubic(L,11,V)
  count(stats,[V.length,W.length])
  let finish
  for(const v of W){
    if(!v.some(Boolean)){zeroCubic(L);continue}
    const j=v[10]
    assert(j)
    assert.deepEqual(v,[0,0,0,0,0,0,0,0,0,0,j,0,2*j%5,0,2*j%5,0])
    assert(['014','023'].includes(L.slice(5).map(r=>r.a).join('')))
    finish??=setup(L)
    nonzeroCubic(L,v,finish)
  }
 }
 assert.deepEqual(stats,{'25,1':4,'125,5':2,'5,1':4})
 console.log('Horizontal triple split excluded. Cubic passes at 10 and 11',stats)
}
doubleSplits()
stems()
horizontal()
console.log('All width-16 double and triple splits excluded.')
