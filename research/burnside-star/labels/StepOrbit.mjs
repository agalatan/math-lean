// codex-8e3d, #459. Exact checks for StepOrbit.md.
import assert from 'node:assert/strict'
import { a, b, mod, bracket } from '../code/Hww.mjs'
import { wt, stepMaps, pivot, normalize, act, add } from './StepMaps.mjs'

const { mul, inv, ad, maps, marks } = stepMaps()
const {R,F,B} = maps(a,b)
const theta = maps(...F).F
const range = n => Array.from({length:n}, (_,i) => i)
const ids = range(13).map(d => range(35).filter(i => wt[i] === d))
const basis = marks(a,b)
const comp = (d,w) => ids[d].map(i => w[i])
const actions = [R,F,B].map(p => marks(...p))
const mapsAt = d => actions.map(gs => ids[d].map(i => comp(d,gs[i])))
const tm = marks(...theta).map((w,i) => w && mul(w,inv(basis[i])))
for (let i=1;i<wt.length;i++) assert(tm[i].every((x,j)=>!x || wt[j] >= wt[i]+2))
const change = d => ids[d].map(i => comp(d+2,tm[i]))
const tensor = range(35).map(i => range(35).map(j =>
  i && j && wt[i]+wt[j]<=12 ? comp(wt[i]+wt[j],bracket(basis[i],basis[j])) : []))
const bil = (d,e,x,y) => act(x,ids[d].map(i => act(y,ids[e].map(j=>tensor[i][j]))))

function contains(S,v) {
  return !add(S.slice(),v)
}
function *all(d,j=0) {
  if (j === d) { yield []; return }
  // Lift a reduced basis by placing zeros first, or by prepending a pivot.
  for (const tail of all(d,j+1)) {
    const rows = tail.map(v=>[0,...v])
    yield rows
    const ix = range(d-j).filter(i => i && rows.every(v=>pivot(v)!==i))
    for (let k=0;k<5**ix.length;k++) {
      const row = range(d-j).map(i=>Number(i===0))
      ix.forEach((i,j)=>row[i]=Math.floor(k/5**j)%5)
      yield [row,...rows]
    }
  }
}
function invariant(d) {
  const ms = mapsAt(d), spaces = []
  for (const S of all(ids[d].length)) {
    if (ms.every(M=>S.every(v=>contains(S,act(v,M))))) spaces.push(S)
  }
  return spaces.sort((a,b)=>b.length-a.length)
}
const spaces = ids.map((_,d)=>d?invariant(d):[])

assert.deepEqual(ids.slice(1).map(S=>S.length),[2,1,2,3,2,4,4,4,6,3,2,1])
assert.deepEqual(spaces.slice(2).map(S=>S.length),[2,2,4,2,8,8,8,32,4,2,2])

// U[n] and U[n-1] first, then the remaining weights in increasing order.
// Check each inclusion once all its arguments are assigned.
function profiles(n) {
  const out = [], U = Array(n+1)
  function compatible() {
    for (let i=2;i<n;i++) if (U[i]) {
      if (U[i+2] && !U[i].every(x=>contains(U[i+2],act(x,change(i))))) return false
      for (let j=i;i+j<=n;j++) if (U[j] && U[i+j])
        for (const x of U[i]) for (const y of U[j])
          if (!contains(U[i+j],bil(i,j,x,y))) return false
    }
    return true
  }
  function extend(k,cost) {
    if (cost > 10) return
    if (k === n-1) {
      out.push({cost, U: U.slice()})
      return
    }
    for (const S of spaces[k]) {
      const next = cost + ids[k].length - S.length
      if (next > 10) continue
      U[k] = S
      if (compatible()) extend(k+1,next)
    }
    U[k] = undefined
  }
  for (const top of spaces[n]) {
    if (top.length === ids[n].length) continue
    if (n === 7 && [[1,2,0,0],[0,0,4,2]].every(v=>contains(top,v))) continue
    U[n] = top
    for (const prev of spaces[n-1]) {
      if (!prev.every(x=>[[1,0],[0,1]].every(y=>contains(top,bil(n-1,1,x,y))))) continue
      U[n-1] = prev
      extend(2,ids[n].length+ids[n-1].length-top.length-prev.length)
    }
  }
  return out
}

const sigacts = marks(...maps(...F).B)
const plus = (v,w,f=1) => v.map((a,i)=>mod(a+f*w[i]))
const h = mul(a,b)
const conjugations = [a,h,inv(a),inv(h)].map(g=>basis.map(v=>v && ad(g,v)))
function span(vs) {
  const S = []
  for (const v of vs) add(S,v)
  return S
}

function eliminate(n,U) {
  // All calculations here take place in the abelian part starting at j.
  const j = n === 7 ? 4 : n-2
  assert(2*j > n)
  const block = ids.slice(j,n+1).flat()
  const mat = gs => block.map(i=>block.map(k=>gs[i][k]))
  const transform = actions.map(mat)
  const [S,H,Si,Hi] = conjugations.map(mat)
  const sigma = mat(sigacts)
  const incl = (d,x) => block.map(k=>x[ids[d].indexOf(k)] || 0)
  const lift = (d,x) => {
    const v = incl(d,x)
    return plus(v,act(v,sigma),(-1)**d)
  }
  for (let d=j;d<=n;d++) for (const i of ids[d])
    assert.deepEqual(ids[d].map(k=>sigacts[i][k]),
                     ids[d].map(k=>k===i ? mod((-1)**d) : 0))
  const kernel = span([...U[n-1].map(x=>lift(n-1,x)),...U[n].map(x=>incl(n,x))])
  assert.equal(kernel.length,U[n-1].length+U[n].length)
  for (const M of [...transform,S,H])
    for (const v of kernel) assert(contains(kernel,act(v,M)))
  const reduce = v => kernel.reduce((w,r)=>plus(w,r,-w[pivot(r)]),v)

  // At n=7, 1-R clears the possible discrepancy at j+2 modulo the kernel.
  if (n === 7) for (const i of ids[6]) {
    const row = comp(6,actions[0][i])
    assert(contains(U[6],plus(comp(6,basis[i]),row,-1)))
  }
  const sources = U[j].map(x=>{
    const v = lift(j,x)
    return n === 7 ? plus(v,act(v,transform[0]),-1) : v
  })
  const dx = sources.map(x=>plus(x,act(x,S),-1))
  const dy = sources.map(x=>plus(x,act(x,H),-1))
  const X = span(dx.map(reduce)), Y = span(dy.map(reduce))
  const L = span(dx.map((v,i)=>reduce(plus(v,dy[i],-1))))

  // A partner space stores only true pairs. Side 1 reverses their order.
  const lines = new Map()
  function line(v) {
    const z = reduce(v)
    if (pivot(z)<0) return null
    const w = normalize(z), key = w.join('')
    if (!lines.has(key)) lines.set(key,{v:w,partners:[[],[]]})
    return lines.get(key)
  }
  function pair(u,v) {
    const p = line(u), q = line(v)
    if (!p || !q) return
    add(p.partners[0],q.v)
    add(q.partners[1],p.v)
  }
  for (const x of X) for (const y of Y) pair(x,y)
  for (const l of L) for (const y of Y) pair(act(l,Hi),act(y,Hi))
  for (const l of L) for (const x of X) pair(act(l,Si),act(x,Si))
  const size = () => Array.from(lines.values()).reduce(
    (a,p)=>a+p.partners[0].length+p.partners[1].length,0)
  for (let old=-1;old!==size();) {
    old = size()
    for (const p of Array.from(lines.values())) for (const side of [0,1]) {
      const W = p.partners[side]
      for (const q of W) for (const m of [0,1,2]) {
        const x = act(p.v,transform[m]), y = act(q,transform[m])
        if (side === Number(m===2)) pair(x,y)
        else pair(y,x)
      }
      if (pivot(p.v)>=block.length-ids[n].length && contains(W,p.v)) {
        const top = p.v.slice(-ids[n].length)
        assert(!contains(U[n],top))
        return top.join('')
      }
      // Materializing the other projective lines of planes suffices.
      if (W.length===2)
        for (let i=1;i<5;i++) {
          const q = line(plus(W[0],W[1],i))
          add(q.partners[1-side],p.v)
        }
    }
  }
  assert.fail('No central diagonal found')
}

for (let n=7;n<=12;n++) {
  const all = profiles(n)
  const histogram = [9,10].map(i=>all.filter(t=>t.cost===i).length)
  assert.equal(all.length,histogram[0]+histogram[1])
  assert.deepEqual(histogram,[[1,1],[2,4],[4,8],[0,0],[0,0],[0,0]][n-7])
  const diagonals = all.map(({U})=>eliminate(n,U))
  console.log('class',n,'costs 9 and 10',histogram,'diagonals',diagonals.join(' '))
}
console.log('Lower bound',5**13)
