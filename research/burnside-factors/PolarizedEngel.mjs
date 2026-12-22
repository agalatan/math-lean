// codex-8e3d · #541. PolarizedEngel.md. No third-party packages.
import assert from 'node:assert/strict'

// Signed row letters use indices 1,...,5 for positions 0,...,4.
// The fifth position is the inverse of positions 0,...,3 in order.
const inverse = w => w.slice().reverse().map(x => -x)
function free(w) {
  const out = []
  for (const x of w) {
    if (out.at(-1) === -x) out.pop()
    else out.push(x)
  }
  return out
}
let row = [1]
for (let i=0; i<4; ++i)
  row = inverse(row).concat(row.map(x => x+Math.sign(x)))
assert.equal(row.filter(x => Math.abs(x) === 5).length, 1)
const W = row.flatMap(x => x===5 ? inverse([1,2,3,4]) : [x])
assert.equal(W.length,19)
const extraction = []
const rest = W.slice()
for (let j=1; j<=4; ++j) {
  for (;;) {
    const k = rest.findIndex(x => Math.abs(x)===j)
    if (k<0) break
    extraction.push([rest.slice(0,k),rest[k]])
    rest.splice(k,1)
  }
}
assert.deepEqual(rest,[])
function specialize(x,y) {
  return free(extraction.flatMap(([prefix,v]) => {
    const u = prefix.flatMap(y)
    return [...u,...x(v),...inverse(u)]
  }))
}
const keep = v => [v], omit = () => []
assert.deepEqual(specialize(keep,keep),W)
assert.deepEqual(specialize(omit,keep),[])
const powers = [0,-5,5,-5]
assert.deepEqual(specialize(keep,omit),powers.flatMap((e,j) =>
  Array(Math.abs(e)).fill(Math.sign(e)*(j+1))))
console.log('E4 row, norm substitution, two zero inputs and diagonal verified.')

// Formal terms, not samples in finite groups. Use only the zero-input
// and equal-input rules of the polarization. Mark an arbitrary H_i as
// zero at the distinguished index and all subsequent H_i as H_0.
// A '*' may carry any value, even the identity.
const zero='1', common='H0', unknown='*'
function combine(x,y) {
  if (x===zero || y===zero) return zero
  if (x===unknown || y===unknown) return unknown
  assert.equal(x,y)
  return 'E4('+x+')'
}
function tree(xs) {
  let level=xs.slice()
  assert.equal(level.length & (level.length-1),0)
  while (level.length>1) {
    const next=[]
    for (let k=0;k<level.length;k+=2)
      next.push(combine(level[k],level[k+1]))
    level=next
  }
  return level[0]
}
// Only positive target indices need the tree. For branch 0 the first
// two leaves include the zero H_0. Pad with the actual H_0 value.
function select(N,i,j) {
  function H(k) {
    if (k===i) return zero
    if (i>0 && (k===0 || k>i)) return common
    return unknown
  }
  const difference = i===j ? common : i>0 && i<j ? zero : unknown
  const xs=[difference,H(0)]
  for(let k=j+1;k<=N;k++) xs.push(H(k))
  while (xs.length & (xs.length-1)) xs.push(H(0))
  return tree(xs)
}
let checks=0
for(let N=1;N<=32;N++) for(let i=0;i<=N;i++) for(let j=1;j<=N;j++) {
  const output=select(N,i,j)
  if (i===j) assert(output.includes(common))
  else assert.equal(output,zero)
  checks++
}
console.log('Positive-index selector patterns verified:',checks)
