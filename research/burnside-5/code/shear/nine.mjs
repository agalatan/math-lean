// codex-8e3d, #125. Nine norms over F_5. Uses X=log(x), Y=log(y).
// No N_y and no assumption on products of more than eight runs.
import assert from "node:assert/strict"

const runs = w => (w.match(/X+|Y+/g) || []).length
const dead = w => /XXXX|YYYYY/.test(w)
const words = []
function extend(w) {
  if (dead(w) || runs(w)>8) return
  words.push(w)
  extend(w+'X')
  extend(w+'Y')
}
extend('')
words.sort((v,w)=>runs(v)-runs(w) || v.length-w.length || (v>w)-(v<w))
const n = words.length
assert.equal(n,58436)
const ids = new Map(words.map((w,i)=>[w,i])), degree = words.map(runs)
const move = [w=>'X'+w,w=>'Y'+w,w=>w+'X',w=>w+'Y'].map(op=>words.map(w=>{
  const z = op(w)
  if (dead(z)) return -1
  return ids.get(z) ?? -2
}))

// A pivot at i expresses label i using lower labels. Descending
// elimination uses no truncation. The bit sets index the active columns.
const rows = new Array(n), queue = []
const c = new Uint8Array(n), bits = new Uint32Array((n+31)>>5)
let top = -1
function add(i,t) {
  assert.notEqual(i,-2)
  if (i===-1) return
  c[i]=(c[i]+t)%5
  bits[i>>5] |= 1<<(i&31)
  top=Math.max(top,i>>5)
}
function pop() {
  while (top>=0 && !bits[top]) --top
  if (top<0) return -1
  const b = 31-Math.clz32(bits[top])
  bits[top]^=1<<b
  return (top<<5)+b
}
function insert() {
  let i, pivot=-1, coeff=0
  const out=[]
  while ((i=pop())>=0) {
    const t=c[i]
    c[i]=0
    if (!t) continue
    if (pivot<0 && rows[i]) {
      const row=rows[i]
      for (let j=2;j<row.length;j+=2) add(row[j],(5-t)*row[j+1])
      continue
    }
    if (pivot<0) {
      pivot=i
      coeff=[0,1,3,2,4][t]
    }
    out.push(i,t*coeff%5)
  }
  if (pivot<0) return
  rows[pivot]=out
  if (degree[pivot]<8) queue.push(out)
}

// Center the mixed norm at exponent zero. In the truncated
// exponential, the inverse factorials in F_5 are 1,1,3,1,4.
const factorialInv = [1,1,3,1,4]
function norm(start) {
  const sums = new Map()
  for (const e of [-2,-1,0,1,2]) {
    let v = new Map([[0,1]])
    for (let k=0;k<2*Math.abs(e);++k) {
      const side = (start+k+(e<0?1:0))%2, act=move[2+side]
      const u = new Map()
      for (const [i,t] of v) {
        let j=i
        for (let d=0;d<=3+side && j!==-1;++d) {
          assert(j>=0)
          const b = factorialInv[d]*(e<0?4:1)**d
          u.set(j,((u.get(j) || 0)+b*t)%5)
          if (d<3+side) j=act[j]
        }
      }
      v=u
    }
    for (const [i,t] of v) sums.set(i,((sums.get(i) || 0)+t)%5)
  }
  // Project to simultaneous characters of independent scalings of X,Y.
  const parts=Array.from({length:16},()=>[])
  for (const [i,t] of sums) if (t) {
    const x=(words[i].match(/X/g)||[]).length, y=words[i].length-x
    parts[4*(x%4)+y%4].push([i,t])
  }
  for(const part of parts) {
    for(const [i,t] of part) add(i,t)
    insert()
  }
}
norm(0)
norm(1)
for (const row of queue) for (const act of move) {
  for (let j=0;j<row.length;j+=2) add(act[row[j]],row[j+1])
  insert()
}
const free=Array(9).fill(0)
for (let i=0;i<n;++i) if (!rows[i]) ++free[degree[i]]
console.log("free labels by runs",free)
assert.deepEqual(free,[1,7,24,62,119,63,6,0,20736])
assert.equal(free.slice(0,7).reduce((a,b)=>a+b),282)
console.log("stable span through six runs, dimension at most 282")
