// research/burnside-factors/Surface.mjs
// codex-2127 · #408
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const note = readFileSync(new URL('./Triangle.md', import.meta.url), 'utf8')
const markings = [...note.matchAll(/^([JF]) +p = ([abAB]+)\n +q = ([abAB]+)$/gm)]
assert.equal(markings.length, 2)
const runs = w => w.match(/a+|b+|A+|B+/g)

// Indices from 1, children 2i and 2i+1 append X,Y respectively.
function append(f, letter) {
  const offset = letter === 'b' ? 1 : 0
  for (let i = f.length / 2 - 1; i; i--) {
    const target = 2*i + offset
    f[target] = (f[target] + f[i]) % 5
  }
}

function inspect() {
  const counts = new Map(), rows = []
  for (const [,name,p,q] of markings) for (const swap of [false,true]) {
    for (let a=1; a<=4; a++) for (let b=1; b<=4; b++) {
      const letter = swap ? { a:'b', b:'a' } : { a:'a', b:'b' }
      const exponent = { a, b, A:5-a, B:5-b }
      function walk(f, root, log) {
        for (const r of runs(root)) {
          const color = letter[r[0].toLowerCase()]
          log(color + f.join(''))
          for (let i=0; i<(exponent[r[0]]*r.length)%5; i++) append(f,color)
          log(color + f.join(''))
        }
      }
      const unit = () => Object.assign(Array(32).fill(0), { 1:1 })
      const pos = unit()
      const segments = []
      for (let j=0; j<10; j++) {
        const root = j%2 ? q : p
        const alt = unit()
        for (let i=0; i<j%5; i++) walk(alt,root,() => {})
        assert.deepEqual(pos,alt)
        const keys = []
        walk(pos,root,key => {
          keys.push(key)
          counts.set(key,(counts.get(key) ?? 0)+1)
        })
        segments.push(keys)
      }
      assert.deepEqual(pos,unit())
      rows.push({ name,segments })
    }
  }
  assert.equal(rows.length,64)
  const expected = {
    J:[16,18,29,18,25,18,29,18,21,12],
    F:[2,51,12,51,4,43,8,43,12,42],
  }
  for (const { name,segments } of rows) {
    const singles = segments.map(keys => keys.filter(key => counts.get(key) === 1).length)
    assert.deepEqual(singles,expected[name])
  }
}

const invert = c => c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()
const inv = w => [...w].reverse().map(invert).join('')
const cm = (u,v) => u + v + inv(u) + inv(v)
function free(w) {
  let out = ''
  for (const c of w) out = out.endsWith(invert(c)) ? out.slice(0,-1) : out + c
  return out
}

function replay() {
  // Here p and q are formal free generators.
  const abc = [...'abcde'].map((_,i) => 'p'.repeat(i) + 'q' + 'P'.repeat(i+1))
  abc.push('ppppp')
  const expand = w => [...w].map(c => {
    const x = abc['abcdef'.indexOf(c.toLowerCase())]
    return c === c.toLowerCase() ? x : inv(x)
  }).join('')
  const surface = 'bdfaceFEDCBA'
  assert.equal(free(expand(surface)),free('pq'.repeat(5)+'PPPPPQQQQQ'))
  const w = 'ceFEDCdf'
  const pairs = [['bdf'+inv(w),w+'a'], ['c','eFED'], ['e','F']]
  assert.equal(free(pairs.map(([x,y]) => cm(x,y)).join('')),surface)
  // Determinant of the exterior coefficient matrix in a,b,c,d,e,f.
  const vectors = pairs.map(pair => pair.map(w =>
    [...'abcdef'].map(c => w.split(c).length - w.split(invert(c)).length)))
  const indices = [0,1,2,3,4,5]
  const matrix = indices.map(i => indices.map(j => vectors.reduce(
    (s,[x,y]) => s+x[i]*y[j]-x[j]*y[i],0)))
  function det(m) {
    if (!m.length) return 1
    return m[0].reduce((s,c,i) => s+(-1)**i*c*
      det(m.slice(1).map(r => r.filter((_,j) => j !== i))),0)
  }
  assert.equal(det(matrix),1)
}

inspect()
replay()
console.log('64 markings, 640 segment counts, free surface identity and determinant one checked')
