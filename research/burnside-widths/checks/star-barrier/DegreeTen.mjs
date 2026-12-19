// DegreeTen.mjs
// Run with node DegreeTen.mjs. Arithmetic is in the Magnus algebra over F_5.
import assert from 'node:assert/strict'
const N=2048
// The word with bit string w has index 1w, with h = 0 and t = 1.
function letter(i) {
  const x = new Uint8Array(N)
  x[1] = 1
  if (i) x[i] = 1
  return x
}
const H = letter(2), T = letter(3), one = letter()
function mul(x,y) {
  const r = one.slice()
  for (let i=2;i<N;i++) {
    let a=0
    for (let j=1;j<=i;j*=2) a+=x[i/j|0]*y[j+i%j]
    r[i]=a%5
  }
  return r
}
function pow(x,n) {
  n = ((n%25)+25)%25
  let r = one
  while (n) {
    if (n&1) r = mul(r,x)
    x = mul(x,x)
    n >>= 1
  }
  return r
}
const prod = (...x) => x.reduce(mul,one)
const comm = (x,y) => prod(pow(x,-1),pow(y,-1),x,y)
const sub = (x,y,a=1) => x.map((z,i)=>(z+25-a*y[i])%5)
const fifth = x => pow(x,5)
function target(n) {
  let g = H, r = g
  for (let i=0;i<4;i++) {
    g = pow(prod(g,pow(T,-1),g,T),n)
    r = mul(r,g)
  }
  return r
}
// Row echelon reduction, length n = 2^(1+maxDegree), ignoring the constant.
function span(vectors,n=N) {
  const table=new Map()
  function reduce(word,add=false) {
    const a=word.slice(0,n)
    for (let j=2;j<n;j++) {
      const z=a[j]
      if (!z) continue
      if (!table.has(j)) {
        if (add) {
          const q=z**3%5
          for (let i=j;i<n;i++) a[i]=a[i]*q%5
          table.set(j,a)
        }
        return false
      }
      const b=table.get(j)
      for (let i=j;i<n;i++) a[i]=(a[i]+25-z*b[i])%5
    }
    return true
  }
  for(const a of vectors) reduce(a,true)
  return [table.size,reduce]
}
const C=comm(H,T), A=comm(C,H), B=comm(C,T)
const U=comm(A,H), V=comm(A,T), W=comm(B,T)
const L5=[comm(U,H),comm(U,T),comm(V,T),comm(W,T),comm(A,C),comm(B,C)]
const L6=L5.flatMap(a=>[comm(a,H),comm(a,T)])
assert.equal(span(L5,64)[0],6)
assert.equal(span(L6,128)[0],9)
const generators=[C,A,B,U,V,W,...L5,fifth(H),fifth(T),...L6]
const costs=generators.map((_,i)=>i===0?1:i<3?2:i<6?3:i<14?4:5)
// Each index list represents the Newton monomial with those multiplicities.
const mono=[]
function enumerate(c=5,p=[],j=0) {
  if (p.length) mono.push(p)
  for (let i=j;i<costs.length;i++)
    if (c>=costs[i] && p.length<4) enumerate(c-costs[i],p.concat(i),i)
}
enumerate()
assert.equal(mono.length,61)
function columns(g) {
  return mono.map(m=>{
    let b=new Uint8Array(N)
    for (let z=0;z<(1<<m.length);z++) {
      let a=g,d=1
      for(let i=0;i<m.length;i++) {
        if ((z>>i)&1) a=mul(a,generators[m[i]])
        else d*=-1
      }
      b=sub(b,fifth(a),5-d)
    }
    return b
  })
}
const dir=[H,mul(H,pow(T,2)),T,mul(H,T),mul(H,pow(T,3)),mul(H,pow(T,4))]
const base=prod(fifth(dir[1]),pow(T,15))
const targets=[3,8,13,18,23].map(n=>sub(target(n),base))
assert.equal(span(dir.map(fifth),64)[0],6)
for(const v of targets) assert(!v.slice(0,64).some(x=>x))
const cols=dir.map(columns), indices=[0,3,4,5]
const allCols=ii=>ii.flatMap(j=>cols[j])
const only=(j,k)=>cols[j][mono.findIndex(m=>m.length===k&&m.every(i=>i===0))]
const nonPure=j=>cols[j].filter((_,k)=>mono[k].some(i=>i!==0))
const required=[...allCols([1,2]),fifth(C)]
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++) {
  const other=[indices[i],indices[j]]
  const [rank,inSpace]=span([...required,...allCols(other)])
  assert.equal(rank,180)
  for(const w of targets)assert(!inSpace(w))
  console.log('Other directions',other,'rank',rank,'augmented 181 for all uniform choices')
}
for(const missing of indices) {
  const extra=indices.filter(i=>i!==missing)
  const [r6]=span([1,2,...extra].map(j=>only(j,1)),128)
  assert.equal(r6,5)
  for (const w of targets) assert(!sub(w,only(1,1)).slice(0,128).some(x=>x))
  const rest=[...required,...extra.flatMap(nonPure)]
  const [r7,fits7]=span(rest,256)
  assert.equal(r7,14)
  for (const w of targets) assert(fits7(w))
  for (const j of extra) assert(!fits7(only(j,2)))
  const [r0,withoutZero]=span(rest.filter(x=>x!==required.at(-1)))
  assert.equal(r0,185)
  assert(targets.every(w=>!withoutZero(w)))
  const [rank,contains]=span(rest)
  assert.equal(rank,186)
  assert.deepEqual(targets.map(x=>contains(x)),[false,false,true,false,false])
  // Only exponent 13 survives, requiring a zero-direction root, leaving
  // exactly two roots in each extra direction. Compare their coordinates.
  const sp=j=>[...required,...extra.flatMap(i=>cols[i].filter((_,k)=>mono[k].some(x=>x>=j)))]
  const [r8,at8]=span(sp(3),512)
  assert.equal(r8,29)
  assert(at8(targets[2]))
  // Both of the preceding full-rank lower systems (14 and 29 columns)
  // admit a solution using just the required directions X and T.
  const [rXT,xt]=span(required,512)
  assert.equal(rXT,20)
  assert(xt(targets[2]))
  const [r10,at10]=span(sp(6))
  assert.equal(r10,145)
  assert(!at10(targets[2]))
  console.log('Other directions',extra,'ranks',r6,r7,r0,rank,r8,rXT,r10)
}
console.log('At least ten roots for every uniform exponent congruent to 3 modulo 5.')
