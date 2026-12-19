// UniformSpecial.mjs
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
const all=space([...dirs.flatMap(rows),...extra,T])
const columns=[...all.piv.keys()].sort((a,b)=>a-b)
const narrow=v=>Uint8Array.from(columns,j=>v[j])
const stored=roots.map((r,i)=>r.slice(0,i===0?5:1).map(b=>{
   const f=p=>narrow(label(b,p))
   const base=f([])
   const uv=range(5).map(j=>subtract(f(unit(5,j)),base))
   const B=differences(b,1,2).map(narrow)
   const C=differences(b,1,3).map(narrow)
   const vals=range(25).map(j=>f(indices(j,2)))
   return {base,uv,B,C,vals}
 }))
const project2=v=>Uint8Array.from(columns,j=>v[j])
const at=d=>columns.filter(j=>j+32<(2<<d)).length
const goal=project2(T), extra2=extra.map(project2)
const vals=stored.map((r,i)=>r.map((v,a)=>({...v,f:p=>project2(label(roots[i][a],p))})))
const slots=L=>L.map(([i,a,k])=>({i,a,k,...vals[i][a]}))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))
const stem=ids.slice(1).map(i=>vals[i][0])
const horiz=vals[0]
const elt=(r,x,y)=>r.vals[mod(x)+5*mod(y)]
const small=(v,d)=>v.slice(0,at(d))
const cube=range(25).map(i=>indices(i,2))
function diff(r,x,y){
 const v=elt(r,0,0),b=subtract(elt(r,x,y),v)
 function step(p,q){return subtract(subtract(elt(r,p+x,q+y),elt(r,p,q)),b)}
 return {b,rows:[[1,0],[0,1],[2,0],[0,2],[1,1]].map(([p,q])=>step(p,q))}
}
function both(r){return [...diff(r,1,0).rows,...diff(r,0,1).rows]}
const spanD=(rows,d)=>space(rows.map(v=>small(v,d)))
const high=r=>differences(roots[r.i][r.a],3,3).map(project2)
const pool=[...ids.slice(1).map(i=>[i,0,1]),...digits.map(a=>[0,a,1])]
const allr=slots(pool)
for(const r of allr){
  r.high=high(r)
  r.v0=r.uv.slice(2)
  r.mix=[[1,0],[0,1]].map(u=>range(3).map(j=>subtract(subtract(r.f([...u,...unit(3,j)]),r.f(u)),r.v0[j])))
}
const low=allr.slice(0,5),hi=allr.slice(5)
for(const r of allr){
 const F=([a,b,c])=>r.f([0,0,a,b,c])
 const g=F([0,0,0])
 r.qq=[]
 for(let i=0;i<3;i++)for(let j=i;j<3;j++){
   const h=unit(3,i),k=unit(3,j)
   r.qq.push(add(subtract(subtract(F(h.map((x,t)=>x+k[t])),F(h)),F(k)),g))
 }
}
const slots0=[...stem,...horiz]
const cut8=z=>small(z,8)
const S=space(slots0.flatMap(r=>r.uv.slice(2)).map(cut8))
assert.equal(size(S),15)
for(const j of [0,1]){
 const g=horiz.map(r=>cut8(r.uv[j]))
 const slope=subtract(g[1],g[0])
 for(const a of digits)assert.deepEqual(g[a],add(g[0],slope,a))
 let v=g[0]
 for(const r of stem)v=add(v,cut8(r.uv[j]))
 assert(!span(S.piv).push(v))
}
assert(!span(S.piv).push(cut8(horiz.map(r=>r.base).reduce((a,b)=>add(a,b)))))
assert.equal(size(append(S,slots0.flatMap(r=>r.uv.slice(0,2)).map(cut8))),27)

// Degree-eleven screening in the quotient by all changes after cubic labels.
const scales=[1,2,3,4],uniform=[]
for(const k of scales)for(const g of digits)uniform.push([0,0,k,0,2,g,3])
const K=space([...extra2,...[...stem,...horiz].flatMap(r=>r.B)])
const drop=quotient(K,goal.length)
const reduced=slots0.map(r=>({vals:r.vals.map(drop)})), reducedGoal=drop(goal)
for(const [d,e] of cube){
 const deltas=reduced.slice(0,5).map(r=>diff(r,d,e))
 const P=space(deltas.flatMap(t=>t.rows))
 const G=deltas.reduce((z,t)=>subtract(z,t.b),reducedGoal)
 for(const r of reduced){
   const q=quotient(append(P,both(r)),drop.n)
   const z=q(G)
   const tab=reduced.slice(5).map(r=>r.vals.map(q))
   const hits=[]
   for(const k of scales)for(const [p,q0] of cube)for(const [v,w] of cube){
     const rows=digits.map(a=>tab[a][mod(p*a+v*a*a-inv5[k]*d*(a**4))+5*mod(q0*a+w*a*a-inv5[k]*e*(a**4))])
     if(z.every((x,j)=>mod(k*(rows[0][j]+rows[1][j]+rows[2][j]+rows[3][j]+rows[4][j])-x)===0))hits.push([d,e,k,p,q0,v,w])
   }

   assert.deepEqual(hits,d||e?[]:uniform)
 }
}
console.log('All 10 slots force the same', uniform.length,'profiles and D = 0')
for(const [d,e,k,v,u,g,s] of uniform){
  const z=hi.reduce((z,h,a)=>add(z,elt(h,v*a+g*a*a,u*a+s*a*a),-k),goal)
  assert(drop(z).every(t=>!t))
}
const center=(r,x,y,a=0,b=0)=>add(add(elt(r,a+x,b+y),elt(r,a-x,b-y)),elt(r,a,b),-2)

const dirs2=[[0,1],...digits.map(t=>[1,t])]
for(const [i,r] of allr.entries()) for(const [x,y] of dirs2){
 const Q=center(r,x,y)
 const M=space([[1,0],[0,1]].map(([a,b])=>drop(subtract(center(r,x,y,a,b),Q))))
 assert.equal(!M.push(drop(Q)),i===5&&x===1&&y===0)
}
// Through degree ten, allow a variable displacement on the split horizontal slot.
function af10(list,z,other){
 const H=list.flatMap(r=>r.high)
 const R=spanD(H,9)
 const p=quotient(R,at(9));const q=v=>p(small(v,9))
 const V=list.flatMap(r=>r.v0)
 const sol=solve(V.map(q),q(z))
 if(!sol)return []
 const pp=quotient(spanD([...H,...extra2,...other],10),at(10));const t=v=>pp(small(v,10))
 const U=list.map(r=>r.mix.map(m=>m.map(t)))
 const hits=[]
 const picks=sol.ker.filter(v=>v.slice(0,15).some(Boolean))
 assert.equal(picks.length,3)
 const rest=sol.ker.filter(v=>!v.slice(0,15).some(Boolean))
 const linV=list.flatMap(r=>r.fix||r.v0).map(t)
 const initial=t(z)
 const base=space(rest.map(w=>comb(linV,w)))
 for(let j=0;j<125;j++){
  const w=add(sol.c,comb(picks,indices(j,3)))
  const rhs=subtract(initial,comb(linV,w))
  const A=append(base,U.flatMap((m,i)=>i>4?[]:m.map(rows=>comb(rows,w.slice(3*i,3*i+3)))))
  if(!A.push(rhs)){hits.push(j);assert.deepEqual([...w.slice(0,15)],range(15).map(i=>i%3?0:j))}
 }
 return hits
}
const H=[...extra2,...allr.flatMap(r=>r.C)]
const vv=[...low.flatMap(r=>r.qq.slice(0,3)),...hi[0].qq]
const r=hi[0]
const Q=add(add(elt(r,1,0),elt(r,-1,0)),r.base,-2)
const R=add(add(elt(r,2,0),elt(r,-2,0),-1),add(elt(r,1,0),elt(r,-1,0),-1),-2)

for(const [x,y,k,v,u,g,s] of uniform){
   const list=[...low]
   let z=goal
   for(const [a,h] of hi.entries()){
     const m=a*v+a*a*g,n=a*u+a*a*s
     z=add(z,elt(h,m,n),-k)
     list.push({...h,fix:h.v0.map((w,j)=>add(add(w,h.mix[0][j],m),h.mix[1][j],n))})
   }
   for(const c of digits){
      const hits=af10(list,add(z,Q,-c),c?hi[0].mix[0]:[])
      assert.deepEqual(hits,c?scales:[])
   }
}
console.log('The only surviving displacement is horizontal at label 0. Pair quartic sums are j e1, j nonzero.')
// Degree eleven. The two cubic coordinates of the first pair are translated to zero.
let checked=0
const A=quotient(spanD(H,10),at(10))
const proj=v=>A(small(v,10))
const D=space([...extra2,...vv,...allr.flatMap(r=>differences(roots[r.i][r.a],14,4).map(project2))])
const red=quotient(D,goal.length)
const ws=allr.map(r=>range(8).map(i=>{
 const h=(x,y)=>subtract(r.f([x,y,0,0,0,...unit(8,i)]),elt(r,x,y))
 const d=h(0,0)
 return [d,subtract(h(1,0),d),subtract(h(0,1),d)].map(red)
}))
const wsAt=(i,x,y)=>ws[i].map(([V,M,N])=>add(add(V,M,x),N,y))
for(const [x,y,k,v,u,g,s] of uniform){
 const Z=hi.reduce((z,h,a)=>add(z,elt(h,v*a+g*a*a,u*a+s*a*a),-k),goal)
 const vm=[...low.slice(1).flatMap(r=>r.mix.map(m=>m[0])),...hi.flatMap((h,a)=>h.v0.map((w,j)=>add(add(w,h.mix[0][j],a*v+a*a*g),h.mix[1][j],a*u+a*a*s))),...r.mix[0]]
 const sol10=vm.map(proj),vm2=vm.map(red)
 const fixed=space([red(R),...hi.flatMap((h,a)=>wsAt(5+a,v*a+g*a*a,u*a+s*a*a)),...ws[5].map(w=>w[1]),...wsAt(0,0,0)])
 for(const c of [1,2,3,4])for(const j of [1,2,3,4]){
   const rhs=low.reduce((z,h)=>add(z,h.v0[0],-j),add(Z,Q,-c))
   const sol=solve(sol10,proj(rhs))
   assert.equal(sol.ker.length,7)
   assert(sol.ker.slice(0,6).every(h=>h.slice(0,8).every(x=>!x)))
   const J=append(fixed,sol.ker.slice(0,6).map(h=>comb(vm2,h)))
   for(const a of digits){
      const U=add(sol.c,sol.ker[6],a)
      const V=span(J.piv)
      for(let i=1;i<5;i++)for(const w of wsAt(i,U[2*i-2]*inv5[j],U[2*i-1]*inv5[j]))V.push(w)
      const ok=!V.push(subtract(red(rhs),comb(vm2,U)))

      assert(!ok)
      checked++
   }
 }
}
assert.equal(checked,1600)
console.log('Excluded',checked,'final cases at degree eleven')
