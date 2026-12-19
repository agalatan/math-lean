// Burnside-Nielsen/Overlap.mjs
// Run with Node.js. All entries use exact arithmetic modulo five.
import assert from 'node:assert/strict'

// Binary indices encode monomials, with 1 the constant and the digits
// after the leading 1 denoting X and Y. Index 0 is unused.
const unit = () => Array.from({length:32},(_,i)=>+(i===1))
const x=unit(), y=unit()
x[2]=y[3]=1
const key = v => v.join('')
function mul(u,v) {
  const z = Array(32).fill(0)
  for (let d=1;d<32;d*=2)
    for (let i=1;i*d<32;i++) if (u[i])
      for (let j=d;j<2*d;j++) z[(i-1)*d+j]+=u[i]*v[j]
  return z.map(n=>n%5)
}
function pow(z,k) {
  let v=unit()
  for (let i=0;i<k;i++) v=mul(v,z)
  return v
}
const c=[x,y,pow(x,4),pow(y,4)].reduce(mul)
function orbit() {
  const queue=[[x,y]],seen=new Set(),out=new Map()
  for (const [u,v] of queue) {
    const k=key(u)+key(v)
    if (seen.has(k)) continue
    seen.add(k)
    out.set(key(u),u)
    queue.push([u,mul(v,u)],[mul(u,pow(v,4)),v])
  }
  assert.equal(seen.size,600)
  return [...out.values()]
}
const omega=orbit()
assert.equal(omega.length,120)
function support(powers) {
  const out=new Map()
  for (const g of omega) for (const d of powers) for (let k=0;k<5;k++) {
    const w=mul(pow(g,d),pow(c,k))
    out.set(key(w),w)
  }
  return out
}
assert.equal(support([1]).size,600)
const target=support([2,3])
assert.equal(target.size,1200)

// Under substitution x -> u, y -> v, rows[b] is the image of monomial b.
function substitution(u,v) {
  const X=u.slice(), Y=v.slice()
  X[1]=Y[1]=0
  const rows=[null,unit(),X,Y]
  for (let i=4;i<32;i++) rows.push(mul(rows[i>>1],rows[2+(i&1)]))
  return w=>{
    const z=Array(32).fill(0)
    for (let i=1;i<32;i++) if (w[i])
      for (let j=1<<(31-Math.clz32(i));j<32;j++) z[j]+=rows[i][j]*w[i]
    return z.map(n=>n%5)
  }
}

// The source pair can be normalized to (x c^k, t c^k), with t not
// parallel to x. Take representatives modulo the action a=(x,yx).
const a=substitution(x,mul(y,x)), reps=[], used=new Set()
for (let t of omega) if (t[3]!==0 && !used.has(key(t))) {
  reps.push(t)
  for (let i=0;i<5;i++) {
    used.add(key(t))
    t=a(t)
  }
}
assert.equal(reps.length,20)
assert.equal(used.size,100)

// Recover the original x and y as truncated polynomials in the
// normalized pair. The two asserted equalities certify the result.
function recover(t,ck) {
  const inv=[0,1,3,2,4][t[3]]
  const first=mul(x,ck),second=mul(t,ck)
  let u=unit(),v=unit()
  for (let j=0;j<4;j++) {
    const f=substitution(u,v)
    const dx=f(first).map((w,i)=>x[i]-w)
    const dy=f(second).map((w,i)=>y[i]-w)
    u=u.map((w,i)=>(w+5+dx[i])%5)
    v=v.map((w,i)=>(w+100+inv*(dy[i]-t[2]*dx[i]))%5)
  }
  const undo=substitution(u,v)
  assert.deepEqual(undo(first),x)
  assert.deepEqual(undo(second),y)
  return undo
}

// For each independent source pair, test all normalized target pairs.
// Inversion exchanges shifts 0 and 4, and 1 and 3.
for (const k of [0,1,2]) {
  const ck=pow(c,k)
  let checked=0,maximum=0
  for (const t of reps) {
    const undo=recover(t,ck)
    const list=omega.map(w=>undo(mul(w,ck)))
    for (let i=0;i<5;i++) {
      const u=mul(pow(x,2),pow(c,i))
      for (const v of target.values()) if (v[2]===0 && v[3]!==0) {
        const f=substitution(u,v)
        let n=0
        for (const g of list) if (target.has(key(f(g)))) n++
        maximum=Math.max(maximum,n)
        checked++
      }
    }
  }
  assert.equal(checked,20000)
  assert.equal(maximum,20)
  console.log({k,checked,maximum})
}
