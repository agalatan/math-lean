// UniformOrdinary.mjs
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
const addTo=(v,w,k=1)=>{
  for(let j=0;j<v.length;j++)v[j]=mod(v[j]+k*w[j])
  return v
}
const subtract = (v,w)=>add(v,w,-1)
const add = (v,w,k=1)=>addTo(v.slice(),w,k)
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

// At either cutoff use all coordinates for the support test.
const hot=roots.map(r=>r.map(b=>differences(b,1,1)))
const cool=roots.map(r=>r.map(b=>differences(b,1,2)))
const following=roots.map(r=>r.map(b=>[linear(b,2,8),linear(b,3,8)]))
const all=space([...hot.flat(2),...logs.flat(1),...extra,T])
const columns=[...all.piv.keys()].sort((a,b)=>a-b)
const narrow=v=>Uint8Array.from(columns,j=>v[j])
const goal=narrow(T), init=space(extra.map(narrow))
const H=hot.map(r=>r.map(A=>A.map(narrow)))
const Cseq=cool.map(r=>r.map(A=>A.map(narrow)))
const leads=logs.map(r=>r.map(narrow))
function append(S,rows) {
  const A=span(S.piv)
  for(const z of rows)A.push(z)
  return A
}
function timesK(v,k){return v.map(x=>mod(k*x))}
function quotient(A){
  const piv=[...A.piv].sort(([i],[j])=>i-j)
  const keep=Array.from(goal.keys()).filter(j=>!A.piv.has(j))
  return v=>{
    v=v.slice()
    for(const [j,row] of piv)if(v[j]){
      const c=5-v[j]
      for(let l=j;l<v.length;l++)v[l]=(v[l]+c*row[l])%5
    }
    return Uint8Array.from(keep,j=>v[j])
  }
}
function matrix(slot,m){return slot.flatMap(([i,a])=>m[i][a])}
function hit(S,v=goal){return !span(S.piv).push(v)}
const table=roots.map(r=>r.map(b=>Array.from({length:25},(_,j)=>narrow(label(b,indices(j,2))))))
const F=(i,a,x,y)=>table[i][a][mod(x)+5*mod(y)]
function solve(list,v) {
 const L=list.length, n=v.length
 const P=new Map(), ker=[]
 function enter(r,k){
   let a=new Uint8Array(n+L)
   a.set(r)
   if(k<L)a[n+k]=1
   for(let j=0;j<n;j++)if(a[j]){
     const row=P.get(j)
     if(!row){
       if(k===L)return null
       P.set(j,timesK(a,inv5[a[j]]))
       return
     }
     const c=5-a[j]
     for(let l=j;l<a.length;l++)a[l]=(a[l]+row[l]*c)%5
   }
   if(k===L)return timesK(a.slice(n),4)
   ker.push(a.slice(n))
 }
 list.forEach(enter)
 const sol=enter(v,L)
 if(!sol)return null
 return {sol,ker}
}
const unit=i=>[0,1,2].map(j=>Number(j===i))
const valL=(i,a,x,y)=>[0,1,2].map(j=>narrow(subtract(label(roots[i][a],[x,y,...unit(j)]),label(roots[i][a],[x,y]))))
const next=roots.map(r=>r.map(b=>differences(b,3,3).map(narrow)))
const quarters=roots.map((r,i)=>r.map((_,a)=>valL(i,a,0,0)))
const mix=[[1,0],[0,1]].map(([x,y])=>roots.map((r,i)=>r.map((_,a)=>valL(i,a,x,y).map((w,j)=>subtract(w,quarters[i][a][j])))))
const d9=columns.filter(j=>j<(2<<9)-32).length
const dirs2=[[0,1],...digits.map(x=>[1,x])]
const central=(i,a,x,y)=>add(add(F(i,a,x,y),F(i,a,-x,-y)),F(i,a,0,0),-2)
const moments=roots.map((r,i)=>r.map((_,a)=>dirs2.map(([x,y])=>central(i,a,x,y))))
const pairsAt=(l,n)=>[0,0,...indices(n,3)].map((a,i)=>[without(ids,[l])[i],a])
const powers=digits.slice(1)
function affineSetup(L) {
  const high=append(init,matrix(L,next))
  const drop=quotient(high)
  const keep=[...goal.keys()].filter(j=>!high.piv.has(j)&&j<d9).length
  const proj=matrix(L,quarters).map(drop)
  const mixed=mix.map(m=>matrix(L,m).map(drop))
  const low=proj.map(v=>v.slice(0,keep))
  const find=v=>solve(low,v.slice(0,keep))
  const skew=(v,count)=>{
    const rows=[]
    for(let i=0;i<3*count;i+=3)for(const factors of mixed){
      const sum=new Uint8Array(factors[0].length)
      for(let j=0;j<3;j++)addTo(sum,factors[i+j],v[i+j])
      rows.push(sum)
    }
    return rows
  }
  return {drop,proj,mixed,find,skew,rank:size(high)}
}
const polys=Array.from({length:625},(_,p)=>{
  const [b,c,e,f]=indices(p,4)
  return digits.map(t=>mod(b*t+c*t*t)+5*mod(e*t+f*t*t))
})
// ext10.mjs
const stats={}
function count(...k){stats[k]=(stats[k]||0)+1}
function check(l,stem,n) {
  const wide=digits.map(a=>[l,a])
  const L=[...stem,...wide]
  const W=append(init,matrix(L,H))
  const total=leads[l].reduce((z,b)=>add(z,b))
  if(!powers.some(k=>hit(W,add(goal,total,-k))))return
  assert(total.slice(0,columns.filter(j=>j<(2<<8)-32).length).every(x=>!x))
  const R=space(L.flatMap(([i,a])=>following[i][a][1]))
  assert.equal(size(R),15)
  for(const [i,a] of stem)for(const v of following[i][a][0])assert(R.push(v))
  for(const j of [0,1]){
    const f=following[l].map(z=>z[0][j])
    const z=subtract(f[1],f[0])
    assert(R.push(f[0]))
    assert(R.push(z))
    for(const t of digits)assert.deepEqual(f[t],add(f[0],z,t))
  }
  assert.equal(size(R),29)
  count('stem',l)
  const loose=quotient(append(init,matrix(L,Cseq)))
  const g=loose(goal)
  const tableQ=table[l].map(r=>r.map(loose))
  const candidates=[],unique=new Map()
  const key=v=>v.join('')
  const put=(v,m)=>{const a=key(v);if(!unique.has(a))unique.set(a,[]);unique.get(a).push(m)}
  for(const k of powers){
    put(timesK(g,k),[-1,0,0,k])
    for(const [i,[t,a]] of L.entries())for(const h of ids){
       const w=loose(moments[t][a][h])
       for(const c of powers)put(add(timesK(g,k),w,-c),[i,h,c,k])
    }
  }
  for(const [id,p] of polys.entries()){
    const v=p.map((t,a)=>tableQ[a][t]).reduce((a,b)=>add(a,b))
    const sol=unique.get(key(v));if(!sol)continue
    for(const [i,h,c,k] of sol)if(k===1||g.some(Boolean)) candidates.push([id,i,h,c,k])
  }
  if(!candidates.length)return
  assert(!g.some(Boolean))
  const {drop,proj,mixed,find,skew}=affineSetup(L)
  const G=drop(goal)
  const Z=table[l].map(r=>r.map(drop))
  for(const [id,i,h,c] of candidates){
    count('candidate',l,i<0?'same':i<5?'triple':'sext',h)
    const p=polys[id]
    const residual=new Uint8Array(G.length)
    for(let a=0;a<5;a++)addTo(residual,Z[a][p[a]],-1)
    if(i>=0)addTo(residual,drop(moments[L[i][0]][L[i][1]][h]),-c)
    const {sol,ker}=find(residual)
    assert.equal(ker.length,9)
    assert(ker.every(v=>v.slice(0,15).every(x=>!x)))
    const fixed=proj.map((v,j)=>{
      if(j<15)return v
      const u=p[Math.floor(j/3)-5]
      return addTo(addTo(v.slice(),mixed[0][j],u%5),mixed[1][j],Math.floor(u/5))
    })
    for(let j=0;j<fixed.length;j++)addTo(residual,fixed[j],-sol[j])
    const unknown=space(skew(sol,5))
    if(i>=0)for(let j=3*i;j<3*i+3;j++)unknown.push(add(timesK(mixed[0][j],dirs2[h][0]),mixed[1][j],dirs2[h][1]))
    for(const v of ker){
      const term=new Uint8Array(G.length)
      for(let j=15;j<v.length;j++)addTo(term,fixed[j],v[j])
      unknown.push(term)
    }
    for(const scale of powers)assert(span(unknown.piv).push(add(residual,G,scale)))
  }
}
for(const l of ids)for(let n=0;n<125;n++){
  if(l===0&&n===0)continue
  check(l,pairsAt(l,n),n)
}
assert.deepEqual(stats,{'stem,0':124,'stem,1':4,'stem,2':4,'stem,3':4,'stem,4':4,'stem,5':4,'candidate,0,same,0':2700,'candidate,0,sext,1':52400})
console.log('Six occupied directions at degree ten',stats)

for(const l of ids)for(const omitted of without(ids,[l]))for(let n=0;n<25;n++){
  const wide=digits.map(a=>[l,a])
  const occ=without(ids,[l,omitted])
  const stem=[0,0,...indices(n,2)].map((a,i)=>[occ[i],a])
  const L=[...stem,...wide]
  const W=append(init,matrix(L,H))
  const total=leads[l].reduce((z,b)=>add(z,b))
  if(!powers.some(k=>hit(W,add(goal,total,-k))))continue
  const R=space(L.flatMap(([i,a])=>following[i][a][1]))
  assert.equal(size(R),15)
  for(const [i,a] of stem)for(const v of following[i][a][0])assert(R.push(v))
  for(const j of [0,1]){
    const f=following[l].map(z=>z[0][j])
    const z=subtract(f[1],f[0])
    assert(R.push(f[0]))
    assert(R.push(z))
    for(const t of digits)assert.deepEqual(f[t],add(f[0],z,t))
  }
  assert.equal(size(R),27)
  assert.equal(l,0)
  count('five',l)
  const short=v=>v.slice(0,d9)
  const fspace=space(polys.map(p=>p.map((t,a)=>short(table[l][a][t])).reduce((a,b)=>add(a,b))))
  const U=append(fspace,matrix(L,Cseq).map(short))
  const Q=stem.map(([i,a])=>moments[i][a].map(short))
  for(let i=0;i<4;i++){
    const V=append(U,Q.filter((_,j)=>j!==i).flat())
    assert.equal(size(V)-size(U),9)
    count('rank',size(V)-size(U))
  }
}
assert.equal(stats['five,0'],125)
assert.equal(stats['rank,9'],500)
console.log('Five occupied directions reduced in 500 cases by rank nine')
