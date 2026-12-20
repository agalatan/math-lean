// Quartic17.mjs
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
// Adapted from research/burnside-joint/code/Support.mjs at b7f4678.
const degree=10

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

const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let n=2; n<=degree-4; n++){
  const S=span()
  for(let m=0;m<(1<<(n-2));m++){
    let w=comm('x','y')
    for(let i=0;i<n-2;i++) w=comm(w, m>>i&1?'y':'x')
    const a=series(w,rootCap)
    if(S.push(a.slice(1<<n,2<<n)))gens.push([n-1,a])
  }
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

const d='xYxyXYXy'
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
assert(target.slice(0,1024).every(x=>!x)&&target.some(x=>x))
const ids=[0,1,2,3,4,5], digits=ids.slice(0,5)
function add(a,b,k=1){
  const v=new Uint8Array(a.length)
  const t=mod(k)
  for(let i=0;i<v.length;i++)v[i]=(a[i]+t*b[i])%5
  return v
}
const sub=(v,w)=>add(v,w,-1)
function basis(rows,init){
  const S=span(init?.piv)
  for(const v of rows)S.push(v)
  return S
}
const product=(a,j)=>times(a,gens[j][1],rootCap)
const slots=dirs.map(s=>{
  let r=series(s,rootCap)
  return digits.map(a=>{
    const f=log5(r)
    const single=gens.map((_,j)=>sub(log5(product(r,j)),f))
    const mixed=(i,j)=>sub(sub(sub(log5(product(product(r,i),j)),f),single[i]),single[j])
    const Q=[mixed(1,1),mixed(1,2),mixed(2,2)]
    const E=[1,2].flatMap(i=>[3,4,5].map(j=>mixed(i,j)))
    r=product(r,0)
    return {f,v:single.slice(3,6),w:single.slice(6,14),h:single.slice(14),Q,E}
  })
})
const lead8=v=>v.slice(0,512-32)
const quartic=slots.map(r=>r[0].v.map(lead8))
assert.equal(basis(quartic.flat()).piv.size,15)
for(let i=0;i<6;i++)for(const t of slots[i])assert.deepEqual(t.v.map(lead8),quartic[i])
for(let j=0;j<3;j++)assert(quartic.map(v=>v[j]).reduce((a,b)=>add(a,b)).every(k=>!k))
// The degree-six columns are independent of all earlier labels. They absorb ordering terms.
const H=basis(slots.map(r=>r[0].h).flat())
for(const t of slots.flat())for(const h of t.h)assert(!H.push(h))
for(const a of dirs)for(const b of dirs){
  const x=fifth(series(a,rootCap)),y=fifth(series(b,rootCap))
  assert(!H.push(project(sub(times(x,y),times(y,x)))))
}
const zero=fifth(series(comm('x','y'),rootCap))
if(process.argv.includes('--allow-zero'))H.push(project(zero))
// Reduce modulo H and project onto independent coordinates.
function reduce(row){
  const v=row.slice()
  for(let j=0;j<v.length;j++)if(v[j]){
    const r=H.piv.get(j)
    if(!r)continue
    const a=5-v[j]
    for(let i=j;i<v.length;i++)v[i]=(v[i]+a*r[i])%5
  }
  return v
}
const direct=project(target)
const pool=[direct,...slots.flatMap(r=>r.flatMap(t=>[...t.v,...t.w,...t.Q,...t.E]))]
const reduced=new Map(pool.map(row=>[row,reduce(row)]))
const pivots=[...basis(reduced.values()).piv.keys()].sort((a,b)=>a-b)
const proj=v=>Uint8Array.from(pivots,i=>reduced.get(v)[i])
const T=proj(direct)
const M=slots.map(r=>r.map(t=>({v:t.v.map(proj),w:t.w.map(proj),Q:t.Q.map(proj),E:t.E.map(proj)})))
function choices(n,k,b=0){
  if(k===0)return [[]]
  const out=[]
  for(let j=b;j<=n-k;j++)for(const s of choices(n,k-1,j+1))out.push([j,...s])
  return out
}
let cases=0,passed=0,tests=0,left=0
for(const doubled of [-1,...ids]){
  const other=ids.filter(i=>i!==doubled)
  const n=other.length
  const masks=choices(n+(doubled<0?0:2),doubled<0?5:3)
  function sweep(axes,S){
    const j=axes.length
    if(j<n){
      for(const a of j<2?[0]:digits){
        const t=M[other[j]][a]
        sweep(axes.concat([t]),basis([...t.w,...t.Q,...t.E],S))
      }
      return
    }
    for(const a of doubled<0?[0]:digits)for(const b of doubled<0?[1]:digits)if(a<b){
      cases++
      const pair=doubled<0?[]:[M[doubled][a],M[doubled][b]]
      const difference=doubled<0?[]:pair[0].v.map((v,k)=>sub(v,pair[1].v[k]))
      const extra=[...difference,...pair.flatMap(t=>[...t.w,...t.E])]
      if(basis([...extra,...pair.flatMap(t=>t.Q)],S).push(T))continue
      passed++
      const R=basis([...axes.flatMap(t=>t.w),...extra])
      const all=axes.concat(pair)
      for(const mask of masks){
        tests++
        if(!basis(mask.flatMap(i=>[...all[i].Q,...all[i].E]),R).push(T))left++
      }
    }
  }
  sweep([],span())
  console.log({doubled,cases,passed,tests,left})
}
assert.equal(cases,8125)
assert.equal(passed,1208)
assert.equal(tests,42280)
assert.equal(left,0)
console.log('PASS for all 6 or 7 zero-weight slots on six directions with zero slot cubic means and total quartic mean.')
