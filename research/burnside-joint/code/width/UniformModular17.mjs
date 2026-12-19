// UniformModular17.mjs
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
const extra=[...conjugate]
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
 const narrow=v=>Uint8Array.from(columns,j=>v[j])
 const stored=roots.map(r=>r.map(b=>{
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
const timesk=(v,k)=>v.map(t=>mod(t*k))
const vals=stored.map((r,i)=>r.map((v,a)=>({...v,f:p=>project2(label(roots[i][a],p))})))
const slots=L=>L.map(([i,a,k])=>({i,a,k,...vals[i][a]}))
const offset=R=>comb(R.map(r=>r.base),R.map(r=>r.k))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))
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

// Six occupied marks with a uniform line. Vanishing of the common
// cubic sum follows from the entire degree-eleven affine projection.
const scales=[1,2,3,4]
{
const linU=(r,x,y)=>add(timesk(subtract(elt(r,1,0),r.base),x),subtract(elt(r,0,1),r.base),y)
for(const i of ids){
 const others=without(ids,[i])
 const hi=vals[i]
 const u0=comb(hi.map(r=>r.base),[1,1,1,1,1])
 const uniform=hi.flatMap(r=>[...r.B,...both(r)])
 const init=space([...extra2,...uniform])
 for(const z of [[1,0],[0,1]])for(const p of [1,2])init.push(comb(hi.map(r=>linU(r,...z)),digits.map(a=>a**p)))
 function test(P,L,id){
   const M=append(P,L.flatMap(([r])=>[...r.B,...both(r)]))
   const t=[[1,0],[0,1]].map(([x,y])=>L.reduce((z,[r,c])=>add(z,linU(r,x,y),c),new Uint8Array(goal.length)))
   for(const [j,z] of [[1,0],[0,1]].entries())for(const [a,r] of hi.entries())t[j]=add(t[j],linU(r,...z),-(a**4))
   const q=quotient(M,goal.length),g=q(goal),w=q(u0),k=t.map(q)
   for(const [x,y] of cube)for(const h of scales)if(!add(add(add(g,w,-h),k[0],-x),k[1],-y).some(Boolean))assert(!x&&!y)
 }
 test(init,others.map(t=>[vals[t][0],1]),'same')
 for(const t of others){
    const L=without(others,[t]).map(t=>[vals[t][0],1])
    const P=append(init,L.flatMap(([r])=>[...r.B,...both(r)]))
    for(const a of digits)for(const b of digits)if(a<b){
      const c=mod(b*inv5[b-a]),d=mod(1-c)
      test(P,[...L,[vals[t][a],c],[vals[t][b],d]],t===0?'shorz':'sother')
    }
 }

}
console.log('Forced c=0 on all six marks')
}
// Construct degree-ten data in the same pivot coordinates.
const goal11=goal,quotient11=quotient

{
 const goal=small(goal11,10)
 const narrow=v=>small(project2(v),10)
 const addTo=(v,w,k=1)=>{
   for(let j=0;j<v.length;j++)v[j]=mod(v[j]+k*w[j])
   return v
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
function hit(S,v=goal){return !span(S.piv).push(v)}
const table=roots.map(r=>r.map(b=>Array.from({length:25},(_,j)=>narrow(label(b,indices(j,2))))))
const F=(i,a,x,y)=>table[i][a][mod(x)+5*mod(y)]
const unit=i=>[0,1,2].map(j=>Number(j===i))
const valL=(i,a,x,y)=>[0,1,2].map(j=>narrow(subtract(label(roots[i][a],[x,y,...unit(j)]),label(roots[i][a],[x,y]))))
const next=roots.map(r=>r.map(b=>differences(b,3,3).map(narrow)))
const quarters=roots.map((r,i)=>r.map((_,a)=>valL(i,a,0,0)))
const mix=[[1,0],[0,1]].map(([x,y])=>roots.map((r,i)=>r.map((_,a)=>valL(i,a,x,y).map((w,j)=>subtract(w,quarters[i][a][j])))))
const d9=columns.filter(j=>j<(2<<9)-32).length
const dirs2=[[0,1],...digits.map(x=>[1,x])]
const central=(i,a,x,y)=>add(add(F(i,a,x,y),F(i,a,-x,-y)),F(i,a,0,0),-2)
const moments=roots.map((r,i)=>r.map((_,a)=>dirs2.map(([x,y])=>central(i,a,x,y))))
const powers=digits.slice(1)
const polys=Array.from({length:625},(_,p)=>{
  const [b,c,e,f]=indices(p,4)
  return digits.map(t=>mod(b*t+c*t*t)+5*mod(e*t+f*t*t))
})

const diffBySlot=roots.map((r,i)=>r.map((_,a)=>quarters[i][a].map((w,j)=>subtract(w,quarters[i][0][j]))))
const cube=table.map((r,i)=>polys.map(p=>p.map((t,a)=>r[a][t]).reduce((a,b)=>add(a,b))))
const M=(i,a=0)=>mix.flatMap(m=>m[i][a])
const unrestricted=i=>[...cube[i],...M(i),...diffBySlot[i].flat(),...moments[i].flat()]
const compress=rows=>[...space(rows).piv.values()]
const allC=compress(next.flat(2))
const any=dirs.map((_,i)=>compress(unrestricted(i)))
const k0=dirs.map((_,i)=>compress([...moments[i][0],...M(i)]))
const ka=dirs.map((_,i)=>compress([...moments[i].flat(),...M(i),...diffBySlot[i].flat()]))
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

// Nonzero quartic sum. Test all projective directions using the
// unrestricted higher tails, then refine at the surviving e1.
const Vaxes=[[0,0,1],...digits.map(t=>[0,1,t]),...digits.flatMap(t=>digits.map(u=>[1,t,u]))]
const weighted=(rows,k)=>add(add(timesK(rows[0],k[0]),rows[1],k[1]),rows[2],k[2])
for(const i of ids){
 const S=space([...allC,...any[i]])
 const others=without(ids,[i])
 for(const z of Vaxes){
   const b=ids.map(t=>weighted(quarters[t][0],z)).reduce((a,b)=>add(a,b))
   const H=append(S,[b,...others.flatMap(t=>[...mix.map(m=>weighted(m[t][0],z)),...diffBySlot[t].map(v=>weighted(v,z))])])
   if(hit(H))assert(i===0&&z.join('')==='100')
   for(const j of others){
     const A=append(H,ka[j])
     if(hit(A))assert((!i||!j)&&z.join('')==='100')
     for(const g of others)if(g>j){
       const R=append(H,[...k0[j],...k0[g]])
       if(hit(R))assert((!i||!j||!g)&&z.join('')==='100')
     }
   }
 }
}
const mix1=i=>mix.map(m=>m[i][0][0])
function test(S,b){
  const k=powers.filter(j=>hit(S,add(goal,b,-j)))
  return k.length
}
for(const i of ids){
 const others=without(ids,[i])
 const S=space([...next[i].flat(),...any[i],...others.flatMap(mix1)])
 for(let n=0;n<125;n++){
   const a=[0,0,...indices(n,3)]
   const L=others.map((j,b)=>[j,a[b]])
   const W=append(S,L.flatMap(([t,a])=>next[t][a]))
   const b=L.reduce((v,[t,a])=>add(v,quarters[t][a][0]),quarters[i][0][0])
   const y=test(W,b)
   if(y)assert(!i&&!n)
   for(let j=0;j<5;j++){
     const [t,c]=L[j]
     if(i&&t)continue
     const A=append(W,[...moments[t][c],...M(t)])
     const u=test(A,b)
     if(u)assert(!i&&!n)
     for(const [g,d] of L)if(g!==t&&(t<g||i)){
       const B=append(A,[...moments[g][d],...M(g)])
       const u=test(B,b)
       if(u)assert(!i&&!n)
     }

   }
 }
}
// A split nonuniform line, with the other four single labels
// normalized at their first two marks.
const GG=[]
for(const i of ids){
 const others=without(ids,[i])
 const S=space([...next[i].flat(),...any[i],...others.flatMap(mix1)])
 for(const t of others){
   if(i&&t)continue
   const O=without(others,[t])
   for(let n=0;n<25;n++){
     const a=[0,0,...indices(n,2)]
     const L=O.map((j,b)=>[j,a[b]])
     const W=append(S,[...L.flatMap(([t,a])=>next[t][a]),...M(t)])
     const b=L.reduce((v,[t,a])=>add(v,quarters[t][a][0]),quarters[i][0][0])
     for(const c of digits)for(const e of digits)if(c<e){
       const B=append(W,[...next[t][e],...next[t][c],...quarters[t][e].map((v,j)=>subtract(v,quarters[t][c][j]))])
       const u=powers.filter(k=>hit(B,add(goal,add(b,quarters[t][c][0]),-k)))
       if(u.length)GG.push([i,t,n,c,e,u.join('')])
     }
   }
 }
}

assert.equal(GG.length,50)
for(const [i,t,n,a,b] of GG){
 assert(!n)
 assert(i===0?a===0:t===0&&a!==0)
}
console.log('Unsplit stem horizontal and zero. Split stems',GG.length)
// Split lines have one cancelling pair at each label, so no additional
// pure quadratic terms. Select the possible uniform profiles at eleven.
const P=[]
for(const i of ids)for(const t of without(ids,[i])){
 if(i&&t)continue
 const hi=vals[i]
 const st=without(ids,[i,t]).map(j=>vals[j][0])
 const S=space([...extra2,...[...st,...hi].flatMap(r=>r.B)])
 for(const a of digits)for(const b of digits)if(a<b&&((i===0)===(a===0))){
    const L=[...st,vals[t][a],vals[t][b]]
    const A=append(S,[vals[t][a],vals[t][b]].flatMap(r=>r.B))
    const q=quotient11(A,goal11.length),g=q(goal11)
    const tab=hi.map(r=>r.vals.map(q))
    const hits=[]
    for(let id=0;id<625;id++){
      const [x,y,z,h]=indices(id,4)
      const u=digits.map(a=>tab[a][mod(x*a+z*a*a)+5*mod(y*a+h*a*a)]).reduce((a,b)=>add(a,b))
      for(const k of scales)if(!add(g,u,-k).some(Boolean))hits.push([id,k])
    }
    assert.equal(hits.length,36)
    if(hits.length)P.push([i,t,a,b,hits])
 }
}

assert.equal(P.length,50)
// For each split list determine the pair quartic sums from degree nine.
let splitChecks=0
for(const [i,t,a,b,hits] of P){
 const others=without(ids,[i,t])
 const L=[...others.map(j=>[j,0]),[t,a],[t,b],...digits.map(v=>[i,v])]
 const D=space(L.flatMap(([j,r])=>next[j][r]))
 const q=quotient(D),g=q(goal)
 const V=L.flatMap(([j,r])=>quarters[j][r]).map(q)
 const V9=V.map(v=>v.slice(0,V[0].length-[...goal.keys()].filter(j=>!D.piv.has(j)&&j>=d9).length))
 const M=mix.map(m=>L.flatMap(([j,r])=>m[j][r]).map(q))
 const tab=table[i].map(r=>r.map(q))
 for(const [id,k] of hits){
    const [x,y,z,h]=indices(id,4)
    const p=digits.map(a=>mod(x*a+z*a*a)+5*mod(y*a+h*a*a))
    const f=add(g,p.map((t,a)=>tab[a][t]).reduce((a,b)=>add(a,b)),-k)
    const U=solve(V9,f.slice(0,V9[0].length));assert(U)
    const {sol}=U;const ker=[...space(U.ker).piv.values()]
    const moving=ker.filter(v=>v.slice(0,18).some(Boolean))
    const fixed=ker.filter(v=>!v.slice(0,18).some(Boolean))
    assert.equal(moving.length,3)
    const linearV=V.map((w,j)=>j<18?w:add(add(w,M[0][j],p[Math.floor(j/3)-6]%5),M[1][j],Math.floor(p[Math.floor(j/3)-6]/5)))
    const comb=(rows,C)=>C.reduce((s,t,j)=>addTo(s,rows[j],t),new Uint8Array(g.length))
    const T=space(fixed.map(v=>comb(linearV,v)))
    for(const j of powers){
      const h=solve(moving.map(v=>v.slice(0,3)),subtract(Uint8Array.from([j,0,0]),sol.slice(0,3)))
      assert.equal(h.ker.length,0)
      const w=add(sol,comb2(moving,h.sol))
      const A=append(T,Array.from({length:6},(_,m)=>M.map(t=>comb(t.slice(3*m,3*m+3),w.slice(3*m,3*m+3)))).flat())
      const ok=hit(A,subtract(f,comb(linearV,w)))
      assert(!ok)
      splitChecks++
    }
 }
}
function comb2(rows,C){return C.reduce((s,t,j)=>addTo(s,rows[j],t),new Uint8Array(rows[0].length))}

assert.equal(splitChecks,7200)
console.log('Split exclusions',splitChecks)
// For the exceptional unsplit stem the profile and displacement
// restrictions below are established by the subsequent degree-eleven test.
// First rule out arbitrary mixed terms on a nonuniform quadruple
// and zero-covariance uniform terms in directions other than e1.
const i=0,others=ids.slice(1)
const S=space([...next[i].flat(),...others.flatMap(t=>next[t][0]),...others.flatMap(mix1)])
const b=ids.map(t=>quarters[t][0][0]).reduce((a,b)=>add(a,b))
for(const [id,p] of polys.entries()){
 const [u,g,v,w]=indices(id,4)
 if(u||v!==2||w!==3)continue
 const A=append(S,diffBySlot[0].flatMap((r,a)=>r.map((v,j)=>add(add(v,mix[0][0][0][j],p[a]%5),mix[1][0][0][j],Math.floor(p[a]/5)))))
 for(const k of powers){
   const z=add(goal,cube[0][id],-k)

   for(const t of ids){
      const U=append(A,M(t))
      const R=append(A,[0,1,2].map(j=>add(timesK(mix[0][0][0][j],dirs2[t][0]),mix[1][0][0][j],dirs2[t][1])))
      for(const j of powers){
        if(t!==0)assert(!hit(U,add(z,b,-j)))
        if(t!==1)assert(!hit(R,add(z,b,-j)))
      }
   }
 }
}
}
// Exceptional stem. Test all 55 placements of two additional roots.
{
const L=[...stem,...horiz]
const K=space([...extra2,...L.flatMap(r=>r.B)])
const drop=quotient(K,goal.length),g=drop(goal)
const red=L.map(r=>({vals:r.vals.map(drop)})),uni=red.slice(5)
const Us=range(625).map(i=>{
 const [x,y,z,t]=indices(i,4)
 return uni.map((r,a)=>elt(r,x*a+z*a*a,y*a+t*a*a)).reduce((a,b)=>add(a,b))
})
for(let u=0;u<10;u++)for(let v=u;v<10;v++){
 const A=space([...both(red[u]),...both(red[v])])
 const q=quotient(A,drop.n),z=q(g)
 const hits=[]
 for(let id=0;id<625;id++){
   const h=q(Us[id])
   for(const k of scales)if(!add(z,h,-k).some(Boolean))hits.push([id,k])
 }

 assert.deepEqual(hits,digits.flatMap(x=>scales.map(k=>[385+25*x,k])))
}
for(const x of digits)for(const k of scales)assert(!add(g,Us[385+25*x],-k).some(Boolean))
const center=(r,x,y,a=0,b=0)=>add(add(elt(r,a+x,b+y),elt(r,a-x,b-y)),elt(r,a,b),-2)
const cols=red.map(r=>[[1,0],[1,1],[0,1]].map(([x,y])=>center(r,x,y)))
const cubic=red.map((r,j)=>[[1,0],[1,1],[0,1]].flatMap(([x,y],i)=>[[1,0],[0,1]].map(([a,b])=>subtract(center(r,x,y,a,b),cols[j][i]))))
for(let u=0;u<10;u++)for(let v=u;v<10;v++){
 const A=space([...cubic[u],...cubic[v]])
 const q=quotient(A,drop.n)
 const P=solve((u===v?cols[u]:[...cols[u],...cols[v]]).map(q),new Uint8Array(q.n))

 for(const w of P.ker){
   const q=u===v?[u]:[u,v]
   let sum=0
   for(const [j,t] of q.entries()){
     if(t<5)assert.equal(w[3*j],0)
     else sum+=(t-5)*w[3*j]
     assert(!w[3*j+1]&&!w[3*j+2])
   }
   assert.equal(mod(sum),0)
 }
}
console.log('All 55 locations restrict displacement to e1 on the uniform line')
}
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
const uniform=[]
for(const k of scales)for(const g of digits)uniform.push([0,0,k,0,2,g,3])
const H=[...extra2,...allr.flatMap(r=>r.C)]
const vv=[...low.flatMap(r=>r.qq.slice(0,3)),...hi[0].qq]
const r=hi[0]
const Q=add(add(elt(r,1,0),elt(r,-1,0)),r.base,-2)
const R=add(add(elt(r,2,0),elt(r,-2,0),-1),add(elt(r,1,0),elt(r,-1,0),-1),-2)

let checked=0,hits=[]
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
 const delta=hi[1].mix[0].map((x,j)=>subtract(x,hi[0].mix[0][j]))
 const C=hi.map((h,a)=>{const xx=a*v+a*a*g,yy=a*u+a*a*s;return add(add(elt(h,xx+1,yy),elt(h,xx-1,yy)),elt(h,xx,yy),-2)})
 const q2=add(add(C[1],C[4]),C[0],-2)
 const fixed=space([red(R),red(q2),...delta.map(red),...hi.flatMap((h,a)=>wsAt(5+a,v*a+g*a*a,u*a+s*a*a)),...ws[5].map(w=>w[1]),...wsAt(0,0,0)])
 for(const c of digits)for(const j of [1,2,3,4]){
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

      if(ok)hits.push([k,g,c,j,a])
      checked++
   }
 }
}

assert.equal(checked,2000)
assert.equal(hits.length,0)
console.log('Final degree-eleven exclusions',checked)
