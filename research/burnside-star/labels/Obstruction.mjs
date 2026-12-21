// codex-2f29. Exact obstruction to local charge splits. See Obstruction.md.
// Run with node Obstruction.mjs. No imports from the disk calculations.
import assert from 'node:assert/strict'

const Dp = [1,1,1,1], Dm = [1,-1,1,-1]
const Cp = [2,1,2,1], Cm = [2,-1,2,-1]
const Q = [1,1,-1,-1], R = [1,-1,-1,1]
const neg = f => f.map(x => -x)
const reverse = ([a,b,c,d]) => [a,d,c,b]
const shift = (f,n) => f.map((_,j) => f[(j+n+4)%4])
const rows = [
  [2,0,[Dp,Q,neg(Cp)],[3,2,2]],
  [2,0,[Dm,neg(Cm),Q],[2,2,3]],
  [2,0,[Q,Cm,Cp],[2,2,2]],
  [2,1,[Dm,neg(Cm),Q],[2,2,3]],
  [1,1,[R,Dp,Q,Cm],[3,3,2,2]]
]

// The vertex type is 0 for t, 1 for c. At type c interchange the
// coordinates to read the ordered (t,c) exponents of a decagon.
function weight(v,[x,y,z,w]) {
  if (x===z && y===w) {
    const [a,b] = v===0 ? [x,y] : [y,x]
    assert(Math.abs(a)===2 && Math.abs(b)===1 ||
           Math.abs(a)===1 && Math.abs(b)===1 ||
           Math.abs(a)===1 && a*b===-2)
    return 4
  }
  assert(Math.abs(x)===1 && Math.abs(y)===1 && x===-z && y===-w)
  return 2
}

const edges = new Map()
const counts = new Map()
const opposite = key => {
  const [v,f,g,n] = JSON.parse(key)
  return JSON.stringify([(v+n)%2,shift(g,-n),shift(f,n),n])
}
let vertices = 0, incidences = 0, total = 0
function vertex(m,v,faces,lengths) {
  vertices += m
  assert.equal(faces.length,lengths.length)
  assert(faces.reduce((s,f) => s+f[0],0)%5===0)
  for (const [j,f] of faces.entries()) {
    const g = faces[(j+1)%faces.length], n = lengths[j]
    const wf = weight(v,f), wg = weight(v,g)
    assert(n>=1 && n<=(wf+wg===8 ? 2 : 4))
    for (let h=1; h<n; h++) assert.equal(f[h]+g[4-h],0)
    const key = JSON.stringify([v,f,g,n])
    counts.set(key,(counts.get(key)??0)+m)
    // Each face traverses the arc in its own direction. Count the
    // directed edges just on f. Their partners count the other side.
    for (let h=0; h<n; h++) {
      const phase = JSON.stringify([(v+h)%2,shift(f,h)])
      edges.set(phase,(edges.get(phase)??0)+m)
    }
    incidences += m
    total += m*(40-n*(wf+wg))/2
  }
}

for (const [m,v,faces,lens] of rows) {
  for (const fs of [faces,faces.map(neg)]) {
    vertex(m,v,fs,lens)
    vertex(m,v,[fs[0],...fs.slice(1).reverse()].map(reverse),lens.slice().reverse())
  }
}

for (const [key,m] of counts) {
  assert.equal(opposite(opposite(key)),key)
  assert.equal(counts.get(opposite(key)),m,key)
}
assert.equal(vertices,36)
assert.equal(incidences,112)
assert.equal(total,1408)
assert(total<40*vertices)
console.log(vertices,'vertex tests,',incidences/2,'paired arcs, budget',total,
  '<',40*vertices,'required, deficit',40*vertices-total)

// The phases of every oriented face occur with equal multiplicity.
let decagon = 0, commutator = 0
for (const [phase,m] of edges) {
  const [v,f] = JSON.parse(phase)
  assert.equal(edges.get(JSON.stringify([1-v,shift(f,1)])),m)
  if (weight(v,f)===4) decagon += m
  else commutator += m
}
assert.equal(decagon,160)
assert.equal(commutator,96)
assert.equal(40*incidences/2 - 4*decagon - 2*commutator,total)
console.log(decagon,'decagon edges and',commutator,'commutator edges, phase counts balanced')
