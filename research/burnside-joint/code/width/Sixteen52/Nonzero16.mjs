// Nonzero16.mjs
// Adapted and extended from Support.mjs and Multiplicity.mjs of
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Symmetric reference roots, projective moments, split labels and rank tests.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=10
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
 const B=differences(b,1,2).map(project2)
 const C=differences(b,1,3).map(project2)
 return {base,f,uv,vals,B,C}
}))
const slots=L=>L.map(([i,a,k])=>({i,a,k,...vals[i][a]}))
const offset=R=>comb(R.map(r=>r.base),R.map(r=>r.k))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))
const nz=[1,2,3,4]
function* lists(){
 for(let n=0;n<125;n++){
   const [a,b,c]=indices(n,3)
   const q=digits.map(t=>mod(a+b*t+c*t*t)).concat(c)
   const z=q.filter(v=>!v).length
   const cands=q.map(v=>digits.map(r=>digits.map(u=>mod(-(u**3)-v*u-r))))
   function* choose(L,i){
     if(L.length+2*(6-i)>16)return
     if(i!==6){
       for(const row of cands[i]){
         const next=digits.filter(j=>row[j]).map(j=>[i,j,row[j]])
         yield*choose([...L,...next],i+1)
       }
     }else{
       if(L.length===16)yield {L,kind:z?'sq4':'ns4'}
       if(L.length===15)for(const [j,[l,u,k]] of L.entries()){
          for(const h of nz)if(h<=mod(k-h)){
            yield {L:[...L.slice(0,j),[l,u,h],[l,u,mod(k-h)],...L.slice(j+1)],kind:'rep'}
          }
       }
       if(L.length===14)for(const l of ids)for(const u of digits){
          if(L.some(t=>t[0]===l&&t[1]===u))continue
          for(const h of [1,2])yield {L:[...L,[l,u,h],[l,u,5-h]],kind:'new'}
       }
     }
   }
   yield*choose([],0)
 }
}
function code(L){return L.map(row=>row.join('')).sort().join('')}
const axes=digits.map(t=>[1,t]).concat([[0,1]])
const maps=[]
for(const a of nz)for(const b of digits)for(const c of nz){
 const data=axes.map(([x,y])=>{
   const X=mod(a*x+b*y),Y=mod(c*y),h=X||Y
   return [X?mod(Y*inv5[X]):5,mod(a*c*inv5[h]),mod(h*inv5[mod(a*c)])]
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
      seen.add(code(U))
    }
    groups[kind]=(groups[kind]||0)+1
    ans.push({kind,L})
 }
 console.log('cases',counts,groups,seen.size)
 assert.deepEqual(counts,{new:1920,sq4:600,ns4:480,rep:9600})
 assert.deepEqual(groups,{new:38,sq4:9,ns4:8,rep:132})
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
 const pick=range(32).filter(i=>!rm.includes(i))
 const expand=c=>Uint8Array.from(range(32),i=>c[pick.indexOf(i)]||0)
 const sol=solve(pick.map(i=>p(cut(U[i]))),p(cut(subtract(goal,offset(R)))))
 assert(sol)
 assert.equal(sol.ker.length,10)
 return {c:expand(sol.c),ker:sol.ker.map(expand)}
}
function test(R,d){
 const {c,ker}=dim8(R)
 const m=at(d)
 const B=space([...R.flatMap(r=>r.B),...extra2].map(v=>v.slice(0,m)))
 const p=quotient(B,m)
 const goal1=p(goal.slice(0,m))
 const z=new Uint8Array(p.n)
 const tables=R.map(r=>r.vals.map(v=>timesk(p(v.slice(0,m)),r.k)))
 const fun=u=>{
   const out=z.slice()
   for(let j=0;j<16;j++){
     const w=tables[j][u[2*j]+5*u[2*j+1]]
     for(let i=0;i<out.length;i++)out[i]+=w[i]
   }
   return out.map(k=>k%5)
 }
 const coeff=[[],[],[],[]]
 const f0=fun(c)
 function visit(u,a,lo,k){
    if(k){
      let v=z.slice()
      for(let mask=0;mask<1<<k;mask++){
        let e=c,s=1
        for(let l=0;l<k;l++)if(mask>>l&1)e=add(e,ker[a[l]]);else s=-s
        v=add(v,fun(e),s)
      }
      coeff[k].push(v)
    }
    if(k<(d===11?3:2))for(let j=lo;j<ker.length;j++)visit(null,[...a,j],j,k+1)
 }
 visit(null,[],0,0)
 const S=space([...coeff[3],...coeff[2]])
const pp=quotient(S,p.n)
 const E=coeff[1].map(pp)
 const output=[]
 const active=[...S.piv.keys()]
 let tested=0
 for(const k of nz){
   const rhs=timesk(goal1,k)
   const sol=solve(E,pp(subtract(rhs,f0)))
   if(!sol)continue
   const first=add(c,comb(ker,sol.c))
   const moves=sol.ker.map(v=>comb(ker,v))
   const n=moves.length
   assert.equal(n,7)
   // Quadratic interpolation on the affine subspace.
   const f0b=subtract(fun(first),rhs)
   const f1=moves.map(u=>subtract(fun(add(first,u)),rhs))
   const co=active.map(j=>[f0b[j],...f1.map(w=>mod(w[j]-f0b[j]))])
   for(let l=0;l<n;l++)for(let r=0;r<=l;r++){
     const w=subtract(fun(add(add(first,moves[l]),moves[r])),rhs)
     active.forEach((j,i)=>co[i].push(mod(w[j]-f1[l][j]-f1[r][j]+f0b[j])))
   }
   const x=new Uint8Array(n)
   function evalPoly(a){
     let z=a[0]
     for(let i=0,t=n+1;i<n;i++){
       let v=a[i+1]
       for(let j=0;j<i;j++)v+=a[t++]*x[j]
       z+=x[i]*v+a[t++]*x[i]*(x[i]-1)/2
     }
     return z%5
   }
   function search(l,c0,idx){
     if(l===n){
       tested++
       if(c0%5)return
       for(let i=1;i<co.length;i++)if(evalPoly(co[i]))return
       const u=add(first,comb(moves,x))
       assert.deepEqual(fun(u),rhs)
       output.push([k,[...u]])
       return
     }
     let v=co[0][l+1]
     for(let j=0;j<l;j++)v+=co[0][idx+j]*x[j]
     const q=co[0][idx+l]
     for(let i=0;i<5;i++){x[l]=i;search(l+1,c0+i*v+i*(i-1)/2*q,idx+l+1)}
   }
   search(0,co[0][0],n+1)
 }
 return {output,tested}
}
// Resolve each surviving quadratic evaluation using the actual
// linear dependence of quartic terms on its two cubic coordinates.
function tighten(H){
 const m=at(10)
 const cut=v=>v.slice(0,m)
 const cacheV=new Map()
 function quartic(r,u){
   const key=r.i*5+r.a
   if(!cacheV.has(key)){
      const F=(x,y,j)=>subtract(r.f([x,y,...unit(3,j)]),r.f([x,y]))
      const G=range(3).map(j=>{
         const v=F(0,0,j)
         return [v,subtract(F(1,0,j),v),subtract(F(0,1,j),v)].map(cut)
      })
      cacheV.set(key,G)
   }
   return cacheV.get(key).map(([v,x,y])=>add(add(v,x,u[0]),y,u[1]))
 }
 const pass=[],stat={}
 for(const {i,L,kind,output} of H){
   const R=slots(L)
   const C=space([...R.flatMap(r=>r.C),...extra2].map(cut))
   for(const [k,u] of output){
     const Z=span(C.piv)
     let rhs=timesk(cut(goal),k)
     for(const [j,r] of R.entries()){
       rhs=add(rhs,cut(r.vals[u[2*j]+5*u[2*j+1]]),-r.k)
       for(const v of quartic(r,u.slice(j*2,j*2+2)))Z.push(v)
     }
     const rank=size(Z)
     const ok=!Z.push(rhs)
     if(ok)pass.push({i,L,k,u})
     const name=[kind,size(C),rank,ok];stat[name]=(stat[name]||0)+1
   }
 }
 console.log('actual quartic',stat)
 assert.deepEqual(stat,{"ns4,89,125,false":192})
 return pass
}
const stats={},allHits=[]
let total=0
for(const [i,{kind,L}] of reps.entries()){
 const {output,tested}=test(slots(L),10)
 total+=tested
 const key=[kind,tested,output.length]
 stats[key]=(stats[key]||0)+1
 if(output.length)allHits.push({i,kind,L,output})
}
console.log(total,stats)
assert.equal(total,50000000)
assert.deepEqual(stats,{'new,312500,0':16,'new,0,0':22,'sq4,0,0':5,'sq4,312500,0':4,'ns4,312500,24':8,'rep,312500,0':132})
assert.deepEqual(tighten(allHits),[])
console.log("Nonzero first moment excluded.")
