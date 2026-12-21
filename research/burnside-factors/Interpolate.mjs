// research/burnside-factors/Interpolate.mjs — codex-2127
// A conjugate-row obstruction in the marked HWW algebra, using no ordinary-group equality.
import assert from 'node:assert/strict'
import {a,b,mul,product,bracket,inv,power} from '../burnside-star/code/Hww.mjs'

const factors = [[4,2],[3,1],[4,3],[2,0],[1,1],[1,4],[3,4]]
const lo = 9, end = 29, width = end-lo
function layer(g) {
  assert(g.slice(1,lo).every(x=>!x))
  return g.slice(lo,end)
}

// Matrices of v ↦ [v,w] on gamma_5(R)/gamma_10(R), in slot order.
function action(w) {
  return Array.from({length:width},(_,i)=>{
    const g = a.map(()=>0)
    g[i+lo]=1
    return layer(bracket(g,w))
  })
}
const matrices = [action(a),action(b)]
const blocks = factors.map(([s,t])=>{
  const h = mul(power(a,s),power(b,t))
  const row = [0,1,2,3,4].map(i=>{
    const g = mul(power(h,i),power(b,i))
    return product([g,a,inv(g)])
  })
  const norm = q=>layer(product(row.map(z=>power(z,q))))
  return {norm, act:[...matrices,action(h)]}
})

function apply(v,j) {
  const x = v.map(()=>0)
  for(let i=0;i<v.length;i++) if(v[i]) {
    const k = Math.floor(i/width)
    const w = blocks[k].act[j][i%width]
    for(let r=0;r<width;r++) x[k*width+r]+=v[i]*w[r]
  }
  return x.map(y=>y%5)
}
const basis = [], pivots = []
function insert(v) {
  const w = v.slice()
  for(let j=0;j<w.length;j++) if(w[j]) {
    if(!pivots[j]) {
      const t = [0,1,3,2,4][w[j]]
      pivots[j] = w.map(x=>t*x%5)
      basis.push(pivots[j])
      return j
    }
    const t = 5-w[j]
    for(let i=j;i<w.length;i++) w[i]=(w[i]+t*pivots[j][i])%5
  }
  return -1
}

const row = q=>blocks.flatMap(m=>m.norm(q))
for(const q of [1,-1,2]) insert(row(q))
for(let i=0;i<basis.length;i++) for(let j=0;j<3;j++) insert(apply(basis[i],j))
assert.equal(basis.length,87)
assert.equal(insert(row(-2)),139)
console.log('Normal closure rank 87. Inverse squares add a pivot at the last slot.')
