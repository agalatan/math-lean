// Remaining.mjs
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
function* triple(){
 for(let n=0;n<125;n++){
   const [a,b,c]=indices(n,3)
   const q=digits.map(t=>mod(a+b*t+c*t*t)).concat(c)
   if(q.includes(0)||q.filter(x=>x===1||x===4).length!==3)continue
   for(let j=0;j<8;j++){
    const L=[]
    let mask=j
    for(const i of ids){
       const sq=q[i]===1||q[i]===4
       const options=digits.map(r=>digits.map(u=>mod(-(u**3)-q[i]*u-r))).filter(z=>z.filter(Boolean).length===(sq?2:3))
       assert.equal(options.length,sq?1:2)
       const weights=options[sq?0:mask%2]
       if(!sq)mask>>=1
       for(const u of digits)if(weights[u])L.push([i,u,weights[u]])
    }
    yield {L,q,n,j}
   }
 }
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
 const grid=range(25).map(j=>f(indices(j,2)))
 const B=differences(b,1,2).map(project2)
 const C=differences(b,1,3).map(project2)
 return {base,f,uv,vals:grid,B,C}
}))
const slots=L=>L.map(([i,a,k])=>({i,a,k,...vals[i][a]}))
const offset=R=>comb(R.map(r=>r.base),R.map(r=>r.k))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))

assert.equal(columns.length,382)
assert.deepEqual([at(8),at(9),at(10)],[51,101,198])
assert.deepEqual(gens.slice(6,14).map(g=>g[0]),Array(8).fill(4))
assert(gens.slice(14).every(g=>g[0]>=5))
// The 320 configurations with nonzero first moment.
function dim8(R){
 const m=at(8)
 const cut=v=>v.slice(0,m)
 const V=R.flatMap(r=>r.uv.slice(2))
 const U=R.flatMap(r=>r.uv.slice(0,2).map(v=>timesk(v,r.k)))
 const p=quotient(space(V.map(cut)),m)
 // set first u on the first two directions to zero
 const rm=[0,1,2*R.findIndex(r=>r.i===1)]
 rm.push(rm[2]+1)
 const pick=range(30).filter(i=>!rm.includes(i))
 const expand=c=>Uint8Array.from(range(30),i=>c[pick.indexOf(i)]||0)
 const sol=solve(pick.map(i=>p(cut(U[i]))),p(cut(subtract(goal,offset(R)))))
 assert(sol)
 assert.equal(sol.ker.length,8)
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
   for(let j=0;j<15;j++){
     const w=tables[j][u[2*j]+5*u[2*j+1]]
     for(let i=0;i<out.length;i++)out[i]+=w[i]
   }
   return out.map(k=>k%5)
 }
 const coeff=[[],[],[]]
 const f0=fun(c)
 function visit(a,lo,k){
    if(k){
      let v=z.slice()
      for(let mask=0;mask<1<<k;mask++){
        let e=c,s=1
        for(let l=0;l<k;l++)if(mask>>l&1)e=add(e,ker[a[l]]);else s=-s
        v=add(v,fun(e),s)
      }
      coeff[k].push(v)
    }
    if(k<2)for(let j=lo;j<ker.length;j++)visit([...a,j],j,k+1)
 }
 visit([],0,0)
 const S=space(coeff[2])
 assert.equal(size(B),149)
 assert.equal(size(S),10)
 const pp=quotient(S,p.n)
 const E=coeff[1].map(pp)
 const output=[]
 for(const k of [1,2,3,4]){
   const rhs=timesk(goal1,k)
   const sol=solve(E,pp(subtract(rhs,f0)))
   assert(sol)
   assert.equal(sol.ker.length,5)
   const first=add(c,comb(ker,sol.c))
   const moves=sol.ker.map(v=>comb(ker,v))
   function go(j,u){
     if(j===moves.length){
       const w=fun(u)
       if(w.every((t,i)=>t===rhs[i]))output.push([k,[...u]])
       return
     }
     for(let i=0;i<5;i++){
       go(j+1,u)
       if(i!==4)u=add(u,moves[j])
     }
   }
   go(0,first)
 }
 return output
}

let scans=0
for(const {L} of triple()){
 assert.equal(L.length,15)
 assert.deepEqual(test(slots(L),10),[])
 scans++
}
assert.equal(scans,320)
console.log('Nonzero first moment. 320 patterns, 4 scales, 3125 assignments each, no hits.')
const stem=ids.slice(1).map(i=>vals[i][0])
const horiz=vals[0]
const elt=(r,x,y)=>r.vals[mod(x)+5*mod(y)]
const vector=(v,j)=>v.map(t=>mod(t*j))
const small=(v,d)=>v.slice(0,at(d))
const cube=range(25).map(i=>indices(i,2))
function diff(r,x,y){
 const v=elt(r,0,0),b=subtract(elt(r,x,y),v)
 function step(p,q){return subtract(subtract(elt(r,p+x,q+y),elt(r,p,q)),b)}
 return {b,rows:[[1,0],[0,1],[2,0],[0,2],[1,1]].map(([p,q])=>step(p,q))}
}
function both(r){return [...diff(r,1,0).rows,...diff(r,0,1).rows]}
function split(d){
 const R=space([...stem.flatMap(r=>r.B),...extra2].map(z=>small(z,d)))
 const stats={},hits=[]
 for(const a of digits)for(const b of digits)if(a!==b){
   const S=append(R,[...horiz[a].B,...horiz[b].B,...both(horiz[a])].map(z=>small(z,d)))
   const q=quotient(S,at(d))
   const k=mod(b*inv5[mod(b-a)]),l=mod(1-k)
   for(const [x,y] of cube){
     const deltas=[...stem.map(r=>diff(r,x,y)),diff(horiz[a],k*x,k*y),diff(horiz[b],l*x,l*y)]
     const m=space(deltas.flatMap(t=>t.rows).map(z=>q(small(z,d))))
     const w=deltas.reduce((v,t)=>subtract(v,t.b),goal)
     const ok=!m.push(q(small(w,d)))
     if(ok)hits.push([a,b,x,y])
     const f=[a===0?'tri0':b===0?'pair0':mod(a+b)===0?'opp':'other',ok,x||y?'D':'zero']
     stats[f]=(stats[f]||0)+1
   }
 }
 console.log('Split at degree',d,'survivors',hits.length)
 return hits
}
function uniform(d){
 const R=space([...stem.flatMap(r=>r.B),...horiz.flatMap(r=>r.B),...extra2].map(z=>small(z,d)))
 const q=quotient(R,at(d))
 const stats={},hits=[]
 const P=v=>q(small(v,d))
 for(const [x,y] of cube){
   const deltas=stem.map(r=>diff(r,x,y))
   const m=space(deltas.flatMap(t=>t.rows).map(P))
   const w=deltas.reduce((v,t)=>subtract(v,t.b),goal)
   const nq=quotient(m,q.n),rhs=nq(P(w))
   const t=horiz.map(r=>r.vals.map(z=>nq(P(z))))
   for(const k of [1,2,3,4])for(const [v,u] of cube)for(const [r,s] of cube){
     const Z=digits.map(a=>t[a][mod(a*v+a*a*r-(a**4)*x*inv5[k])+5*mod(a*u+a*a*s-(a**4)*y*inv5[k])])
     if(rhs.every((e,j)=>(5-e+k*(Z[0][j]+Z[1][j]+Z[2][j]+Z[3][j]+Z[4][j]))%5===0)){
       hits.push([x,y,k,v,u,r,s])
       const key=[x,y]
       stats[key]=(stats[key]||0)+1
     }
   }
 }
 console.log('Uniform at degree',d,'survivors',hits.length)
 return hits
}
// The special quintuple is horizontal. The five nonhorizontal pairs
// all have label 0. Check the kernel through eight before using D.
function checkD(){
 const S=space([...stem,horiz[0]].flatMap(r=>r.uv.slice(2)).map(v=>small(v,8)))
 assert.equal(size(S),15)
 const means=[...stem,horiz[0]].flatMap(r=>r.uv.slice(0,2)).map(v=>small(v,8))
 const slopes=[0,1].map(j=>small(subtract(horiz[1].uv[j],horiz[0].uv[j]),8))
 for(const j of [0,1]){
    for(const a of digits)assert.deepEqual(small(horiz[a].uv[j],8),add(means[10+j],slopes[j],a))
    const z=means.filter((v,i)=>i%2===j).reduce((a,v)=>add(a,v))
    assert(!span(S.piv).push(z))
 }
 assert.equal(size(append(S,[...means,...slopes])),27)
 assert(horiz.map(r=>small(r.base,8)).reduce((a,v)=>add(a,v)).every(x=>x===0))
 for(const r of horiz)for(const j of [2,3,4])assert.deepEqual(small(r.uv[j],8),small(horiz[0].uv[j],8))
}
checkD()
const firstSplit=split(10),firstUniform=uniform(10)
const spe={split:split(11),uniform:uniform(11)}
assert.equal(firstSplit.length,144)
assert.equal(firstUniform.length,500)
assert.equal(spe.split.length,16)
assert(spe.split.every(([a,b,x,y])=>!x&&!y&&b!==0))
assert.equal(spe.uniform.length,20)
assert(spe.uniform.every(([x,y,k,v,u,r,s])=>!x&&!y&&v===0&&u===2&&s===3))
const spanD=(rows,d)=>space(rows.map(v=>small(v,d)))
const vec=(i,j,n)=>range(n).map(k=>k===j?i:0)
const high=r=>differences(roots[r.i][r.a],3,3).map(project2)
const pool=[...ids.slice(1).map(i=>[i,0,1]),...digits.map(a=>[0,a,1])]
const allr=slots(pool)
for(const r of allr){
  r.high=high(r)
  r.v0=r.uv.slice(2)
  r.mix=[[1,0],[0,1]].map(u=>range(3).map(j=>subtract(subtract(r.f([...u,...unit(3,j)]),r.f(u)),r.v0[j])))
}
const low=allr.slice(0,5),hi=allr.slice(5)

// Solve for all weighted quartic sums through nine. The first
// three free coordinates parametrize their projections on the
// nonhorizontal pairs. Varying any others leaves those pairs fixed.
function af10(list,z,other){
 const H=list.flatMap(r=>r.high)
 const R=spanD(H,9)
 const p=quotient(R,at(9));const q=v=>p(small(v,9))
 const V=list.flatMap(r=>r.v0)
 const sol=solve(V.map(q),q(z))
 assert(sol)
 assert.equal(sol.ker.length,list.length===7?3:12)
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
  const A=append(base,U.flatMap((m,i)=>i===5||list.length>7&&i>4?[]:m.map(rows=>comb(rows,w.slice(3*i,3*i+3)))))
  if(!A.push(rhs))hits.push([...w])
 }
 return hits
}
function special10(){
 const stats={}
 for(const [a,b] of spe.split){
   const list=[...low,hi[a],hi[b]]
   const R=spanD(list.flatMap(r=>[...r.high,...r.v0]),9)
   const f=(x,y)=>elt(hi[a],x,y)
   const Q=(x,y)=>add(add(f(x,y),f(-x,-y)),f(0,0),-2)
   for(const [x,y] of [[0,0],[0,1],...digits.map(t=>[1,t])]){
     if(span(R.piv).push(small(Q(x,y),9)))continue
     for(const c of x||y?[1,2,3,4]:[0]){
       const z=add(goal,Q(x,y),-c)
       const u=(x||y)?range(3).map(j=>add(timesk(hi[a].mix[0][j],x),hi[a].mix[1][j],y)):[]
       const L=[...list]
       const hits=af10(L,z,u)
       const key=['split',x,y,a===0,hits.length]
       stats[key]=(stats[key]||0)+1
       if(a===0&&x===1&&y===0&&c===mod(3*inv5[b])){
          const s=mod(-(inv5[b]**2))
          const expected=[1,2,3,4].map(j=>[j,j,j,j,j,mod(j-s),s].flatMap(h=>[h,0,0]))
          assert.deepEqual(hits,expected)
       }else assert.equal(hits.length,0)
     }
   }
 }
 for(const [x,y,k,v,u,r,s] of spe.uniform){
   const list=[...low]
   let z=goal
   for(const [a,h] of hi.entries()){
     const m=a*v+a*a*r, n=a*u+a*a*s
     z=add(z,elt(h,m,n),-k)
     list.push({...h,fix:h.v0.map((w,j)=>add(add(w,h.mix[0][j],m),h.mix[1][j],n))})
   }
   const hits=af10(list,z,[])
   const key=['uni',hits.length]
   stats[key]=(stats[key]||0)+1
   assert.equal(hits.length,0)
 }
 assert.deepEqual(stats,{'split,0,0,true,0':4,'split,1,0,true,0':12,
   'split,1,0,true,4':4,'split,0,0,false,0':12,'split,1,0,false,0':48,'uni,0':20})
 console.log('After quartic sums. Uniform 0, split 16.')
}
special10()

// A finite difference on two quartic generators is a polarization
// of the pure quadratic part. At a pair only the first three of
// the six columns are needed, since its difference is axial.
for(const r of allr){
 const F=([a,b,c])=>r.f([0,0,a,b,c])
 const g=F([0,0,0])
 r.qq=[]
 for(let i=0;i<3;i++)for(let j=i;j<3;j++){
   const h=unit(3,i),k=unit(3,j)
   r.qq.push(add(subtract(subtract(F(h.map((x,t)=>x+k[t])),F(h)),F(k)),g))
 }
}
for(const b of [1,2,3,4]){
 const a=0,c=mod(3*inv5[b]),s=mod(-(inv5[b]**2))
 const list=[...low,hi[a],hi[b]]
 const r=hi[0]
 const Q=add(add(elt(r,1,0),elt(r,-1,0)),r.base,-2)
 const H=[...extra2,...list.flatMap(r=>r.C)]
 for(const j of [1,2,3,4]){
   const w=[j,j,j,j,j,mod(j-s),s]
   const z=add(goal,Q,-c)
   const rhs=w.reduce((z,k,i)=>add(z,list[i].v0[0],-k),z)
   const vm= list.flatMap((r,i)=>i===5?r.mix[0]:r.mix.map(m=>timesk(m[0],w[i])))
   const vv=list.flatMap((r,i)=>i===5?r.qq:r.qq.slice(0,3))
   const S=space([...H,...vm,...vv])
   const A=quotient(spanD(H,10),at(10))
   const p=v=>A(small(v,10))
   const sol=solve(vm.map(p),p(rhs))
   assert.equal(size(S),239)
   assert.equal(S.push(rhs),b!==2)
   assert.equal(sol.ker.length,5)
if(b!==2)continue
   const D=space([...extra2,...vv,...list.flatMap(r=>differences(roots[r.i][r.a],14,4).map(project2))])
   const red=quotient(D,goal.length)
   const ws=list.map(r=>range(8).map(i=>{
     const h=(x,y)=>subtract(r.f([x,y,0,0,0,...unit(8,i)]),elt(r,x,y))
     const d=h(0,0)
     return [d,subtract(h(1,0),d),subtract(h(0,1),d)].map(red)
   }))
   const w2=ws[5].flatMap(([v,a])=>[v,a])
   const base=space(w2)
   let cnt=0,passed=0
   const staticR=red(rhs)
   const vm2=vm.map(red)
   for(let id=0;id<3125;id++){
     const x=add(sol.c,comb(sol.ker,indices(id,5)))
     if(x[0]||x[1])continue
     cnt++
     const z=subtract(staticR,comb(vm2,x))
     const U=span(base.piv)
     for(const i of [0,1,2,3,4,6]){
       const t=i===6?13:2*i
       for(const [V,M,N] of ws[i])U.push(add(add(V,M,x[t]),N,x[t+1]))
     }
     if(!U.push(z)){
       passed++

     }
   }
   assert.deepEqual([size(D),cnt,passed],[149,125,0])

 }
}
console.log('Rank 239 removes 12 of 16. The 4 remaining cases fail all 125 refinements each.')
