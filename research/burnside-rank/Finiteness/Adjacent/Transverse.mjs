// codex-2f29. Rank routines follow codex-8e3d, FourTransverse.mjs.
import assert from "node:assert/strict"
const dir=process.argv[2]+"/research"
const {a,h:b,basis,bracket,first,mul,pow,inv}=await import(dir+"/burnside-pentagon/collect.mjs")
const {subgroup,derived}=await import(dir+"/burnside-factors/FifthCharacter.mjs")
const I=[0,1,2,3,4], mod=x=>((x%5)+5)%5
const scale=(v,q)=>v.map(x=>mod(q*x))
const add=(...vs)=>vs[0].map((_,i)=>mod(vs.reduce((s,v)=>s+v[i],0)))
const det=([x,y],[z,w])=>mod(x*w-y*z)
const shift=(v,i)=>v.slice(i).concat(v.slice(0,i))
const words=n=>Array.from({length:5**n},(_,k)=>
  Array.from({length:n},(_,i)=>Math.floor(k/5**i)%5))
function insert(bank,row) {
  for(let i=0;i<row.length;i++) if(row[i]) {
    if(bank.has(i)) row=add(row,scale(bank.get(i),-row[i]))
    else {
      bank.set(i,scale(row,[0,1,3,2,4][row[i]]))
      return
    }
  }
}
function rank(rows) {
  const b=new Map()
  for(const v of rows)insert(b,v)
  return b.size
}

const lo=[0,1,3,4,6,9,11,15,19,23,29,32,34,35]
const mark=([x,y])=>mul(pow(a,x),pow(b,y))
const U=(p,d)=>mul(p,inv(d),inv(p),inv(d),inv(p),d,inv(p),d,p,d,p,inv(d))
function val(xs,name) {
  let [x,y,z]=xs,p=mul(inv(x),y),q=mul(inv(y),z)
  if(name=='B'){p=mul(inv(y),x);q=mul(inv(x),p,x)}
  let d=mul(inv(p),q),u=U(p,d),w=mul(p,inv(q),p)
  return name==='T'?bracket(bracket(u,x),u):bracket(u,w)
}
let layer=subgroup([a,b])
for(const from of lo.slice(1)){
  assert.deepEqual(layer.map(first).sort((j,k)=>j-k),
    Array.from({length:35-from},(_,j)=>j+from))
  layer=derived(layer,[a,b])
}
assert.equal(first(U(a,b)),6)
assert.equal(first(U(mul(inv(b),a),bracket(mul(inv(b),a),a))),11)
assert.equal(first(val([a,b,a],"B")),19)
const read=s=>I.map(i=>[Number(s[2*i]),Number(s[2*i+1])])
function vals(xs,tag){
  const u=ys=>{
    const [x,y,z]=ys,p=mul(inv(x),y),q=mul(inv(y),z)
    return U(p,mul(inv(p),q))
  }
  if(typeof tag==='number')return bracket(u(shift(xs,mod(tag))),u(xs))
  return val(xs,tag)
}
function differences(x,tag,n){
  const xs=x.map(mark)
  const L=I.map(i=>{
    const g=vals(shift(xs,i),tag)
    assert(first(g)===-1||first(g)>=lo[n])
    return Array.from(g.slice(lo[n],lo[n+1]))
  })
  return I.map(i=>add(L[(i+1)%5],scale(L[i],-1)))
}
const cases=[
  ['T',9,['1001000000','1001000010','1001000001']],
  ['A',5,['1001000000','1001000010','1001000101']],
  ['B',8,['1001000000','1001000010','1001000100']],
  [1,8,['1001000000','1001000020','1001000002']],
  [2,8,['1001000001','1001000011','1001000012']]
]
for(const [name,n,tests] of cases){
 for(const tag of typeof name==='number'?[name,-name]:[name]){
  let good=words(5).filter(w=>!mod(w.reduce((s,t)=>s+t,0)))
  let counts=[]
  for(const s of tests){
    const x=read(s),D=differences(x,tag,n)
    const zeros=I.filter(i=>!D[i].some(Boolean))
    assert(zeros.length>=2&&zeros.length<5)
    good=good.filter(w=>rank(zeros.map(i=>add(...shift(x,i).map((v,j)=>scale(v,w[j])))))<2)
    counts.push(good.length)
  }
  assert.deepEqual(good,I.map(j=>I.map(()=>j)))
  console.log('linear',tag,counts)
 }
}
function areas(x){
  return [1,2].map(j=>mod(I.reduce((s,i)=>s+det(x[i],x[(i+j)%5]),0)))
}
const lifts=(i,v)=>mul(...v.map((c,r)=>pow(basis(i+r),c)))
const Q=[[6,7],[6,8],[7,8]].map(([i,j])=>Array.from(bracket(basis(i),basis(j)).slice(19,23)))
assert.equal(rank(Q),3)
function target(tag,n,s='1001022324',zeroSum=true){
  const x=read(s)
  if(zeroSum)assert.deepEqual(add(...x),[0,0])
  assert.deepEqual(areas(x),s==='1001001034'?[1,2]:[0,0])
  const D=differences(x,tag,n)
  assert.equal(rank(D),({5:2,8:3,9:4})[n])
  if(n===8)assert.equal(rank([...D,...Q]),3)
  console.log('target',tag,s,'rank',rank(D),D.map(x=>x.join('')))
  return D
}
const D9=target('T',9),D5=target('A',5)
target('B',8)
for(const j of [2,-2])target(j,8)
for(const j of [1,-1]){
  target(j,8,'1001001034')
  target(j,8,'1001202300',false)
}
function degrees(k){return Array.from({length:lo[k+1]-lo[k]},(_,i)=>lo[k]+i)}
function ad(p,m,n){
  return degrees(m).map(j=>Array.from(bracket(p,basis(j)).slice(lo[n],lo[n+1])))
}
assert.equal(rank(ad(basis(3),1,3)),2)
const directions=k=>words(degrees(k).length).filter(v=>v.find(x=>x)===1)
let exceptional=0,liftsChecked=0
for(const [n,D] of [[5,D5],[8,Q],[9,D9]]){
 for(let k=3;k<=n-2;k++){
  let max=0,large=0
  for(const v of directions(k)){
    const p=lifts(lo[k],v)
    const end=ad(p,n-k,n)
    let upper=rank(end)
    for(let i=2;i<n-k;i++){
      upper+=degrees(i).length-rank(ad(p,i,k+i))-(i===k?1:0)
    }
    max=Math.max(max,upper)
    if(rank([...end,...D])>upper)continue
    ++large
    assert(n===8&&k===4)
    const kern=directions(3).filter(w=>{
      const c=bracket(p,lifts(4,w))
      return first(c)===-1||first(c)>=19
    })
    assert.equal(kern.length,1)
    ++exceptional
    for(const t of words(2)){
      const pp=mul(p,lifts(9,t))
      const c=bracket(pp,lifts(4,kern[0]))
      const span=[...end,Array.from(c.slice(19,23))]
      assert(rank([...span,...D])>rank(span))
      ++liftsChecked
    }
  }
  console.log('degree',n,'leading',k,'upper',max,'requiring lift',large)
 }
}
assert.equal(exceptional,6)
assert.equal(liftsChecked,150)
console.log('all 150 exceptional fifth-layer lifts excluded')
