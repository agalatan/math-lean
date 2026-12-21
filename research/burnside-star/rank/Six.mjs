// codex-8e3d. Research only. Run with Node.js 20+. No dependencies.
// The coset method and norm list follow burnside-widths/checks/engel-lie/rewriting/verify-index.mjs.
import assert from "node:assert/strict"

const five = [0,1,2,3,4], letters = [1,-1,2,-2,3,-3,4,-4,5,-5]
const mod = i => (i%5+5)%5

// Quotient of Y onto UT_3(F_5). Check the wreath product norms.
const E = [0,0,0], marks = [[1,0,0],[0,1,0],E,[0,4,0],[4,0,0]]
const mul = ([i,j,k],[r,s,t]) => [mod(i+r),mod(j+s),mod(k+t+i*s)]
const shifts = five.map(i => five.map(j => marks[mod(i+j)]))
function check(g) {
  for (const k of five) for (const j of five) {
    assert.deepEqual(five.map(i => g[mod(j+k*i)]).reduce(mul,E), E)
  }
}
for (const x of shifts) {
  check(x)
  for (const y of shifts) check(five.map(i => mul(x[i],y[i])))
}

// Upper bound by scanning right cosets. A label guides the choice of a
// new representative. No pair of existing vertices is merged.
const rels = []
function norm(word,k) {
  rels.push(five.flatMap(i => word.map(d => Math.sign(d)*(1+mod(Math.abs(d)-1+i*k)))))
}
for (const i of five) norm([i+1],0)
for (const k of five) {
  if (k) { norm([1],k); norm([1,1],k) }
  for (const d of [2,3,4,5]) { norm([1,d],k); norm([1,-d],k) }
}
function dest(i,d) {
  const x = [i%5,Math.floor(i/5)%5,Math.floor(i/25)]
  const [a,b,c] = mul(x,marks[Math.abs(d)-1].map(u => u*Math.sign(d)))
  return a+5*b+25*c
}
const rows = Array.from({length:125}, () => new Map())
function edge(i,d,j) {
  assert.equal(dest(i,d),j)
  assert(!rows[i].has(d) && !rows[j].has(-d))
  rows[i].set(d,j)
  rows[j].set(-d,i)
}
for (const i of five) edge(5*i,2,5*mod(i+1))
for (const i of [4,0,1]) {
  edge(5*i,3,5*i)
  edge(5*mod(i+1),4,5*i)
}
const seen = new Set([0,5,10,15,20])
for (const i of seen) for (const d of letters) {
  const j = dest(i,d)
  if (!seen.has(j)) { seen.add(j); edge(i,d,j) }
}
assert.equal(seen.size,125)
const counts = []
for (;;) {
  let changed = false
  for (let base=0; base<125; base++) for (const w of rels) {
    let i=base, j=base, l=0, r=w.length-1
    while (l<=r && rows[i].has(w[l])) i=rows[i].get(w[l++])
    if (l>r) { assert.equal(i,base); continue }
    while (l<r && rows[j].has(-w[r])) j=rows[j].get(-w[r--])
    if (l===r) { edge(i,w[l],j); changed=true }
  }
  counts.push(rows.reduce((n,row) => n+row.size,0)/2)
  if (!changed) break
}
assert.deepEqual(counts,[160,194,228,303,625,625])
console.log("Index 125 in Y, 625 in B. Positive edge counts", counts)

// Abelianization lower bound. Keep g-1 in the degree-nine Magnus algebra.
// A word has index binary 1<word> minus one, with a,b encoded by 0,1.
const D=9, M=2**(D+1)-1, zero=()=>new Uint8Array(M)
const deg=Uint8Array.from({length:M}, (_,i)=>Math.floor(Math.log2(i+1)))
function tensor(p,q) {
  const v=zero()
  for (let i=1;i<M;i++) if (p[i]) {
    const cap=2**(D-deg[i]+1)-1
    for (let j=1;j<cap;j++) if (q[j]) {
      const k=i*2**deg[j]+j
      v[k]=(v[k]+p[i]*q[j])%5
    }
  }
  return v
}
function times(p,q) {
  const v=tensor(p,q)
  for (let i=1;i<M;i++) v[i]=(v[i]+p[i]+q[i])%5
  return v
}
function inverse(p) {
  let v=zero()
  for (let n=0;n<D;n++) {
    v=tensor(p,v)
    for (let j=1;j<M;j++) v[j]=(10-p[j]-v[j])%5
  }
  return v
}
const power=(p,k)=>Array(Math.abs(k)).fill(k<0?inverse(p):p).reduce(times,zero())
const ad=(g,v)=>times(times(g,v),inverse(g))
const a=zero(), b=zero()
a[1]=b[2]=1
const t=five.map(i=>ad(power(a,-i),b))
const G=[-1,0,1].flatMap(j=>[t[2],times(t[1],t[3])].map(v=>ad(power(t[1],j),v)))
const piv=[], queue=[]
function insert(row) {
  for (let i=1;i<M;i++) if (row[i]) {
    if (!piv[i]) {
      const k=[0,1,3,2,4][row[i]]
      for (let j=i;j<M;j++) row[j]=row[j]*k%5
      piv[i]=row
      queue.push(row)
      return true
    }
    const k=5-row[i]
    for (let j=i;j<M;j++) row[j]=(row[j]+k*piv[i][j])%5
  }
  return false
}
const words=[zero()]
for (let i=0;i<2**D-1;i++) for (const g of [a,b]) {
  const v=times(words[i],g)
  words.push(v)
  insert(power(v,5))
}
assert.equal(words.length,M)
const fifthRank=queue.length, fifthRows=queue.slice()
const marksH=five.map(i=>[
  power(t[1],i),power(t[2],i-1),inverse(t[3]),power(t[2],3-i),power(t[1],-i-1)
].reduce(times,zero()))
assert(!insert(five.map(j=>marksH[2*j%5]).reduce(times,zero())))
for (const u of G) for (const v of G) insert(tensor(u,v))
for (const row of queue) for (const v of G) insert(tensor(row,v))
const before=queue.length
for (const v of G) assert(insert(v.slice()))
assert.deepEqual([fifthRank,before,queue.length],[101,358,364])
console.log("Fifth-power rank, augmented span, with six marks", fifthRank,before,queue.length)

// Shift orbit S_i. Test its class-two image using the same fifth-power rows.
piv.length=0
queue.length=0
for (const row of fifthRows) insert(row.slice())
const plus=(p,q,k=1)=>p.map((x,j)=>(x+k*q[j])%5)
const bracket=(p,q)=>plus(tensor(p,q),tensor(q,p),4)
const logs=marksH.map(g=>{
  assert(!g.some((u,j)=>u && deg[j]<3))
  const square=tensor(g,g)
  return plus(plus(g,square,2),tensor(square,g),2) // -1/2 = 1/3 = 2
})
const pairs=[]
for (let i=0;i<5;i++) for (let j=i+1;j<5;j++) pairs.push(bracket(logs[i],logs[j]))
for (const l of logs) for (const p of pairs) insert(bracket(l,p))
const baseCount=queue.length
for (const p of pairs) insert(p.slice())
const pairCount=queue.length
for (const l of logs) insert(l.slice())
assert.deepEqual([baseCount,pairCount,queue.length],[101,105,109])
console.log("Fifth-power and triple span, with pairs, with marks",baseCount,pairCount,queue.length)

// Literal J2, up to conjugation in C5*C5. A,B are inverse letters.
const literal="aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
const flip=c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()
const rev=s=>Array.from(s,flip).reverse().join("")
const pword=(s,n)=>(n<0?rev(s):s).repeat(Math.abs(n))
const adj=(g,s)=>g+s+rev(g)
function reduced(s) {
  const r=[]
  for (const c of s) {
    if (r.at(-1)===flip(c)) r.pop()
    else if (r.at(-1)===c && r.at(-2)===c) r.splice(-2,2,flip(c),flip(c))
    else r.push(c)
  }
  return r.join("")
}
const [y,z,u]=[1,2,3].map(i=>adj(pword("a",-i),"b"))
const S=five.map(i=>pword(y,i)+pword(z,i-1)+rev(u)+pword(z,3-i)+pword(y,-i-1))
assert.equal(reduced(adj(rev("baBBabba"+S[3]),literal)),reduced(five.map(i=>S[2*i%5]).join("")))
function area(k) {
  const seq=five.map(i=>five.slice(0,4).map(j=>i*k%5===4?-1:Number(i*k%5===j)))
  const out=[]
  for (let r=0;r<4;r++) for (let s=r+1;s<4;s++) {
    let v=0
    for (let i=0;i<5;i++) for (let j=i+1;j<5;j++) v+=seq[i][r]*seq[j][s]-seq[i][s]*seq[j][r]
    out.push(v)
  }
  return out
}
assert.deepEqual(area(1),[1,1,1,1,1,1])
assert.deepEqual(area(2),[-1,1,-1,1,1,-1])
assert.deepEqual(area(3),area(2).map(x=>-x))
assert.deepEqual(area(4),area(1).map(x=>-x))
// This only checks the proposed images against the two known relations.
// Whether these images give a homomorphism on H remains open.
const proposed=[marks[0],marks[1],E,E,[4,4,0]]
const image=k=>five.map(i=>proposed[i*k%5]).reduce(mul,E)
assert.deepEqual(image(1),E)
assert.deepEqual(image(3),E)
assert.deepEqual(image(2),[0,0,4])
assert.deepEqual(image(4),[0,0,4])
console.log("Literal J2, the four wedge rows and the proposed images verified.")
