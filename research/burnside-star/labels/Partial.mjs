// codex-2f29. Standalone check for Partial.md. Run with node Partial.mjs.
// The disk argument uses PowerFour §§1–3 of math-lean PR #221.
import assert from 'node:assert/strict'

const mod = n => (n % 5 + 5) % 5
const units = [-2, -1, 1, 2]

// omit = ±1 leaves out the decagon (t c^omit)^5 in the k=0 test.
function verifier(comm,omit=0,onePair=false) {
  // Use the four consecutive turns themselves, starting at the current corner.
  // D has period two. N flips the current label. P flips the other label. Q flips both.
  const turns = []
  for (const x of units) for (const y of units) {
    if (!omit || x*y!==omit) turns.push([x,y,x,y])
    if (omit || onePair) {
      if (Math.abs(x)===1 && Math.abs(y)===1) {
        turns.push([x,y,-x,y],[x,y,x,-y],[x,y,-x,-y])
      }
    } else if (!comm || Math.abs(x)===Math.abs(y)) {
      turns.push([x,y,-x,y], [x,y,x,-y])
      if (comm) turns.push([x,y,-x,-y])
    }
  }
  const indices = turns.map((_,i) => i)
  const ids = new Map(turns.map((w,i) => [w.join(),i]))
  const count = onePair ? 28 : omit ? 26 : comm ? 40 : 48
  assert.equal(ids.size, count)
  const shift = (i,n) => ids.get(turns[i].map((_,j) => turns[i][(j+n+4)%4]).join())
  const next = indices.map(i => shift(i,1))
  assert.deepEqual(next.slice().sort((i,j) => i-j), indices)
  const x = turns.map(w => w[0])
  const kind = turns.map(([a,b,c,d]) => a!==c && b!==d ? 'Q' : a!==c ? 'N' : b!==d ? 'P' : 'D')
  const weight = kind.map(k => k==='D' ? 4 : 2)

  // In the length-one rows both preceding turns equal the following turns.
  // Thus exchanging i and j accounts for reversal of the orientation too.
  function credit(i,j,n) {
    // This special credit uses the *other* label of g and no x_i=2x_j test.
    if (omit && n===2 && kind[i]==='Q' && kind[j]==='D' &&
        Math.abs(x[j])===2 && x[i]===omit*turns[j][1]) return 3
    if (mod(x[i]-2*x[j])) return 0
    if (n===1 && kind[j]==='D' && turns[i][3]===turns[j][3]) {
      if (kind[i]==='D') return 2
      if (kind[i]==='N') return 3
    }
    if (n===2 && kind[i]==='N' && kind[j]==='P') return 2
    if (comm && n===2 && kind[j]==='D' && Math.abs(x[j])!==Math.abs(turns[j][1])) {
      if (kind[i]==='N') return 2
      if (kind[i]==='Q') return 3
    }
    return 0
  }
  const bonus = (i,j,n) => credit(i,j,n) + credit(j,i,n)
  const total = (i,j,n) => 40 - n*(weight[i]+weight[j])
  function endpoint(i,j,n,pole) {
    const special = n===3 && ((kind[i]==='D' && kind[j]==='Q') ||
                              (kind[j]==='D' && kind[i]==='Q'))
    return total(i,j,n)/2 + (special ? 3*pole : 0) + bonus(i,j,n) - bonus(shift(j,-n),shift(i,n),n)
  }
  const atPole = pole => indices.map(i => indices.map(j => {
    let min = Infinity
    const limit = kind[i]==='D' && kind[j]==='D' ? 2 : 4
    for (let n=1; n<=limit; n++) {
      // At every internal corner the two face traversals are opposite.
      if (n>1 && turns[i][n-1] + turns[j][5-n] !== 0) break
      const cost = endpoint(i,j,n,pole)
      assert(cost >= 8)
      assert.equal(cost + endpoint(shift(j,-n),shift(i,n),n,n%2 ? -pole : pole), total(i,j,n))
      min = Math.min(min,cost)
    }
    return min
  }))

  // Enumerate every chain of 0 through 3 interior arcs. At larger valence
  // each arc already costs 8, giving a uniform lower bound of 32.
  const lower = indices.map(() => indices.map(() => Array(5).fill(32)))
  // For mixed decagons in the commutator test the choice of relative
  // sign is fixed separately at magnitudes (1,2) and (2,1) of (current,other).
  // With either generator current, four bits enumerate those two choices.
  const allowed = turns.map(([a,b],i) => {
    if (!comm || kind[i]!=='D' || Math.abs(a)===Math.abs(b)) return 15
    const bit = Math.abs(a)===1 ? 1 : 2
    return [0,1,2,3].reduce((mask,m) =>
      mask | (Boolean(m & bit)===(a*b>0) ? (1<<m) : 0), 0)
  })
  // A length-three arc switches vertex type. In the one-pair test
  // +1 is the type with mixed current magnitude 2 and -1 the other type.
  // Relax both sector minima into the same boundary table.
  let conflicts = 0
  for (const pole of onePair ? [1,-1] : [0]) {
    const arc = atPole(pole)
    let chains = 0
    function visit(first,last,arcs,sum,cost,mask) {
      mask &= allowed[last]
      if (pole && kind[last]==='D' && Math.abs(x[last])!==Math.abs(turns[last][1])) {
        if (Math.abs(x[last])!==(pole===1 ? 2 : 1)) mask=0
      }
      chains++
      const z = mod(sum)
      lower[first][last][z] = Math.min(lower[first][last][z],cost)
      // Closing a chain gives the three- and four-valent interior checks.
      if (arcs >= 2 && !z && cost + arc[last][first] < 40) {
        assert.equal(mask,0)
        conflicts++
      }
      if (arcs < 3) for (const j of indices) {
        visit(first,j,arcs+1,sum+x[j],cost+arc[last][j],mask)
      }
    }
    for (const i of indices) visit(i,i,0,x[i],0,15)
    assert.equal(chains, count + count**2 + count**3 + count**4)
  }
  assert.equal(conflicts>0,comm || onePair)

  // An edge [r,z,s] reads a syllable z, going from phase r to phase s.
  function check(k,size,edges) {
    const zeros = () => Array.from({length:size}, () => indices.map(() => 0))
    const score = (i,j,z) => weight[i] - lower[i][j][mod(z)]
    let p = zeros()
    for (let n=0; n<=count*size; n++) {
      const q = zeros()
      for (const [r,z,s] of edges) for (const i of indices) for (const j of indices) {
        q[s][next[j]] = Math.max(q[s][next[j]], p[r][i]+score(i,j,z))
      }
      if (q.some((row,r) => row.some((a,i) => a!==p[r][i]))) {
        p = q
        continue
      }
      // Check the final inequalities directly, including the fallback cost.
      for (const [r,z,s] of edges) for (const i of indices) for (const j of indices) {
        assert(p[s][next[j]] >= p[r][i]+score(i,j,z))
        assert(p[s][next[j]] >= p[r][i]+weight[i]-32)
      }
      assert.equal(Math.min(...p.flat()),0)
      const high = Math.max(...p.flat())
      if (omit) {
        assert.equal(k,0)
        assert.equal(high, omit===1 ? 16 : 14)
      } else if (onePair) {
        assert.equal(k,0)
        assert.equal(high,16)
      } else assert.equal(high, (comm ? [16,16,16,17,20] : [16,16,20,19,20])[k])
      if (!comm && size===3) {
        assert.equal(n,13)
        assert.deepEqual(p.map(row => row.reduce((a,b) => a+b)), [94,234,164])
      }
      console.log(onePair ? 'one mixed pair' : omit ? 'omit tc^'+omit : comm ? 'with commutators' : 'single flips', 'k =', k,
        size*count, 'states,', edges.length*count**2, 'inequalities, stable at',
        n, 'steps, maximum', high)
      return
    }
    assert.fail('No bounded potential found')
  }
  return check
}

const single = verifier(false), withComm = verifier(true)

// Reduce t^2 c t^(-1) to the requested power in C5*C5 on a=tc^k,b=c.
function residues(k,j) {
  const block = [[0,1],[1,-k],[0,1],[1,1],[0,-1]]
  const r = []
  const word = j>0 ? block : block.reverse().map(([g,n]) => [g,-n])
  for (let m=0; m<Math.abs(j); m++) for (const [g,n] of word) {
    if (!mod(n)) continue
    const s = mod(n + (r.at(-1)?.[0]===g ? r.pop()[1] : 0))
    if (s) r.push([g,s])
  }
  assert(r.length%2===1 && r.every(([g],i) => g===i%2))
  return r.map(([,n]) => n)
}

function graph(k) {
  const edges = units.map(z => [0,z,1])
  let size = 2
  if (k===1) return [3,[...edges,[1,1,2],[2,-1,0]]]
  if (k===0) return [10,[...edges,
    [1,2,2],[2,1,4],[4,-1,0],[4,1,6],[6,1,8],[8,-1,0],
    [1,1,3],[3,-1,5],[5,-2,0],[5,-1,7],[7,-1,9],[9,-2,0]]]
  for (const j of units) {
    const w = residues(k,j)
    let r = 1
    for (const [i,z] of w.entries()) {
      const s = i===w.length-1 ? 0 : size++
      edges.push([r,z,s])
      r = s
    }
  }
  return [size,edges]
}
for (let k=0; k<5; k++) {
  const [size,edges] = graph(k)
  for (const i of units) for (const j of units) verify(edges,[i,...residues(k,j)],0)
  for (const check of [single,withComm]) check(k,size,edges)
}

function verify(edges,word,start) {
  let states = new Set([start])
  for (const z of word) {
    states = new Set(edges.filter(([r,v]) => states.has(r) && !mod(z-v))
      .map(([, ,s]) => s))
  }
  assert(states.has(start))
}

verifier(false,-1)(0,...graph(0))

// When tc is omitted, y has no order assumption. The two cycles supply
// arbitrary repetitions of (tc) and (t^-1 c^-1) in the two block forms.
const repeat = [...units.map(z => [0,z,1]),
  [1,2,2],[2,1,4],[4,-1,0],[4,1,6],[6,1,4],
  [1,1,3],[3,-1,5],[5,-2,0],[5,-1,7],[7,-1,5]]
verify(repeat,[1,1],4)
verify(repeat,[-1,-1],5)
for (const i of units) for (const j of units) verify(repeat,[i,...residues(0,j)],0)
verifier(false,1)(0,8,repeat)

verifier(false,0,true)(0,...graph(0))
