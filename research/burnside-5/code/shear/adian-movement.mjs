// codex-8e3d, #637. Exact finite part of ADIANMOVEMENT.md.
import assert from 'node:assert/strict'
import { a as x, h as y, bracket, first, inv, mul, one, pow }
  from '../../../burnside-pentagon/collect.mjs'

const letter = {x, y, X: inv(x), Y: inv(y)}
const value = w => mul(one, ...Array.from(w, c => letter[c]))

// Triangular basis. Only operations within the generated subgroup add rows.
function subgroup(gens) {
  const piv = new Map(), rows = []
  function add(g) {
    for (let i = first(g); i > 0; i = first(g)) {
      if (!piv.has(i)) {
        const v = pow(g, [0,1,3,2,4][g[i]])
        assert.equal(v[i], 1)
        rows.push(v)
        piv.set(i, v)
        return
      }
      g = mul(pow(piv.get(i), 5 - g[i]), g)
    }
  }
  gens.forEach(add)
  // Process newly discovered rows too.
  for (let i = 0; i < rows.length; i++)
    for (let j = 0; j < i; j++) add(bracket(rows[i], rows[j]))
  rows.sort((u,v) => first(u) - first(v))
  function reduce(g, start = 0) {
    for (let j = start; j < rows.length; j++) {
      const v = rows[j], k = g[first(v)]
      if (k) g = mul(pow(v, 5-k), g)
    }
    return g
  }
  for (const g of gens) assert.deepEqual(reduce(g), one)
  for (let i = 0; i < rows.length; i++) {
    assert.deepEqual(pow(rows[i], 5), one)
    for (let j = 0; j < i; j++)
      assert.deepEqual(reduce(bracket(rows[i], rows[j]), i+1), one)
  }
  return {rank: rows.length, rows, coset: g => reduce(g).join(',')}
}

// The four S130 generators and the five S131 conjugates.
const ts=['yxyyXy','yXXyxx','XXyxyx','yxxyXXY'].map(value)
const T=subgroup(ts), u=bracket(bracket(x,y),y)
const act=(g,t)=>mul(inv(t),g,t)
const hs=Array.from({length:5},(_,i)=>mul(y,x,x,pow(u,i)))
const qs=hs.map(g=>act(y,inv(g)))
function normal(gens, steps){
  let L=subgroup(gens)
  for(;;){
    let n=subgroup([...L.rows,...L.rows.flatMap(g=>steps.map(a=>bracket(g,a)))])
    if(n.rank===L.rank)return L
    L=n
  }
}
const has=(A,g)=>A.coset(g)===A.coset(one)

const orders = [31,26,18,10,3,1]
const chains = qs.map((q,i) => {
  const chain=[T]
  for(const size of orders.slice(1)) {
    const next=normal([q],chain.at(-1).rows)
    assert.equal(next.rank,size)
    chain.push(next)
  }
  assert.equal(T.rank,orders[0])
  for(const [j,L] of chain.entries())
    assert.deepEqual(qs.map(g => has(L,g)), qs.map((_,k) => j<2 || k===i))
  console.log('q',i,'log orders',chain.map(L=>L.rank).join(' '))
  return chain
})
for(const chain of chains)
  for(const g of chain[1].rows) assert(has(chains[0][1],g))

assert.equal(subgroup(qs).rank,5)
for(let i=0;i<5;i++) for(let j=0;j<i;j++) {
  const V=subgroup([qs[i],qs[j]])
  assert.equal(V.rank,4)
  const c=bracket(qs[i],qs[j])
  const a=bracket(c,qs[i]), b=bracket(c,qs[j])
  assert.equal(subgroup([a,b]).rank,1)
  for(const g of [a,b]) for(const q of [qs[i],qs[j]])
    assert.deepEqual(bracket(g,q),one)
}
console.log('common first closure, separate deeper closures, ten class-three pairs')
