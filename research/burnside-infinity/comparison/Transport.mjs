// codex-2f29, research only. Run node Transport.mjs or node Transport.mjs --rows.
// Assumes the marked Havas–Wall–Wamsley presentation. No Lean certificate.
const report = (...args) => { if (!process.argv.includes('--rows')) console.log(...args) }
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {mod,times,zero,mul,inv,bracket,product,power,ad,a,b,v,closure} from '../../burnside-star/code/Hww.mjs'

const w = mul(b,a), c = mul(mul(a,b),inv(w))
const t = times(5,i => ad(power(w,i),c))
const levels = x => {
  const base = closure(x), dims = []
  for (let h=base; h.length;) {
    assert(h.length <= 34 && dims.length < 12)
    const next = closure(h.flatMap(g => x.map(u => bracket(g,u))),x)
    dims.push(h.length - next.length)
    h = next
  }
  return dims
}
assert.deepEqual(levels(t),[4,4,4,1])
assert.deepEqual(levels(v),[4,3,4,1])

// In R x R, a pivot at coordinate k is cleared by multiplying on the right.
// Distinct leading coordinates guarantee uniqueness of the ordered normal form.
// At termination all bracket tails use only later pivots.
const together = f => (x,y) => [...f(x.slice(0,35),y.slice(0,35)),...f(x.slice(35),y.slice(35))]
const bothMul = together(mul), bothBracket = together(bracket)
const pivots = new Map()
function insert(g) {
  for (let k=1; k<70; k++) if (g[k]) {
    if (!pivots.has(k)) { pivots.set(k,g); return }
    for (let n=0; g[k]; n++) {
      assert(n<5)
      g=bothMul(g,pivots.get(k))
    }
  }
}
t.forEach((g,i) => insert([...g,...v[i]]))
for (;;) {
  const old = [...pivots.values()]
  for (const x of old) for (const y of old) insert(bothBracket(x,y))
  if (old.length === pivots.size) break
}
assert.deepEqual([...pivots.keys()].sort((a,b)=>a-b),[3,4,6,9,11,15,16,19,23,24,29,32,34])
const delta = ([A,B,C,D]) => {
  const Bi=i=>ad(power(A,i),B), Ci=i=>ad(power(A,i),C)
  return product([inv(Bi(4)),D,inv(Ci(1)),Ci(3),C,inv(D),B,inv(Ci(4))])
}
assert.deepEqual(delta(v),zero())
assert.deepEqual(delta(t),[...Array(29).fill(0),1,1,3,3,3,2])
report('Paired layers 4 4 4 1, Star layers 4 3 4 1, diagonal log-order 13, delta generates the kernel.')

// Twice the wedge coordinate after using x4=(x0 x1 x2 x3)^-1.
const pairs = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
function area(left,right=[]) {
  const sum=[0,0,0,0], z=[0,0,0,0,0,0]
  const step = (k,s) => {
    const u = times(4,i=>s*(Number(k===i)-Number(k===4)))
    pairs.forEach(([i,j],m) => {
      z[m]=mod(z[m]+sum[i]*u[j]-sum[j]*u[i]-(k===4?s:0))
    })
    u.forEach((x,i)=>sum[i]=mod(sum[i]+x))
  }
  left.forEach(k=>step(k,1))
  right.slice().reverse().forEach(k=>step(k,-1))
  assert.deepEqual(sum,[0,0,0,0])
  const [p,q]=z
  assert.deepEqual(z,[p,q,p,q,q,p])
  // S2 has twice-area (3,0,3,0,0,3), S_{-1} has (3,3,3,3,3,3).
  return [mod(2*(p-q)),mod(2*q)]
}
assert.deepEqual(area([0,2,4,1,3]),[1,0])
assert.deepEqual(area([0,4,3,2,1]),[0,1])
// Coordinates of a transferred equality in A/A' using Character27 §2.
// Only total degrees 0 to 4 survive, and s^4=t^4=0.
function binomial(n,k) {
  let c=1
  for (let j=1; j<=k; j++) c=c*(n-j+1)/j
  assert(Number.isSafeInteger(c))
  return c
}
function moduleRow(left,right=[]) {
  assert.equal(mod(left.length-right.length),0)
  const term = (p,q) => {
    const coeff = xs => xs.reduce((z,i,j) => z+binomial(j,p)*binomial(i,q+1),0)
    return mod(coeff(left)-coeff(right))
  }
  for (let p=0; p<3; p++) for (let q=0; p+q<3; q++) assert.equal(term(p,q),0)
  return [mod(term(3,0)-term(1,2)),mod(term(2,1)-term(0,3)),
    mod(term(3,1)-term(1,3)-term(1,2)+term(0,3))]
}
const plus = moduleRow([0,2,4,1,3]), minus = moduleRow([0,3,1,4,2])
assert.deepEqual(plus,[1,3,4])
assert.deepEqual(minus,[4,3,0])

// Each inverse of a Star mark can be encoded by four positive occurrences.
// This is the same delta as the HWW evaluation above.
const factors = [[-1,4,1],[1,0,3],[-1,1,2],[1,3,2],[1,0,2],[-1,0,3],[1,0,1],[-1,4,2]]
const deltaPath = factors.flatMap(([sign,i,j]) =>
  [...Array(i).fill(0),...Array(sign<0?4:1).fill(j),...Array(5-i).fill(0)])
for (const x of [t,v]) assert.deepEqual(product(deltaPath.map(i=>x[i])),delta(x))
assert.deepEqual(moduleRow(deltaPath),[4,3,4])
const slopes = times(7,()=>0), joint = times(4,()=>0), jointMarked = times(4,()=>0)
const path = new URL('../shlepkin/Shlepkin-89.csv',import.meta.url)
const [header,...data] = readFileSync(path,'utf8').trimEnd().split(/\r?\n/)
const keys = header.split(',')
assert.equal(data.length,89)
const marks = s => [...s].flatMap((c,i) => c==='v'?[i%5]:[])
const total = [0,0,0], marked = [0,0,0], ids = new Set()
for (const line of data) {
  const r = line.split(',')
  assert.equal(r.length,keys.length)
  const get = k => { assert(keys.includes(k)); return r[keys.indexOf(k)] }
  const id = Number(get('catalogue_id'))
  assert(id>0 && !ids.has(id))
  ids.add(id)
  const [L,R] = ['left','right'].map(name=>{
    const s = get(name+'_vw')
    assert.match(s,/^[vw]+$/)
    assert.equal(s.replaceAll('v','ab').replaceAll('w','ba'),get(name+'_ab'))
    return s
  })
  assert.equal(L.length,R.length)
  const left=marks(L), right=marks(R)
  const examples = {1:['034123014','3041'],27:['02014030','13423124'],1906:['020121231','12301230124012']}
  if (examples[id]) assert.deepEqual([left.join(''),right.join('')],examples[id])
  const [m,n]=area(left,right)
  const group=m ? 2 : n ? 1 : 0
  total[group]++
  if (get('lean_finiteness_criterion')) marked[group]++
  for (const x of [t,v]) {
    const evaluate = indices => product(indices.map(i=>x[i]))
    assert.deepEqual(evaluate(left),evaluate(right))
  }
  const [u,h,e] = moduleRow(left,right)
  const slot = u ? mod(h*mod(u**3)) : h ? 5 : 6
  if (slot===6) assert.equal(e,0)
  slopes[slot]++
  const j = Number(slot!==6)+2*Number(m!==0)
  joint[j]++
  if (get('lean_finiteness_criterion')) jointMarked[j]++
  if (id===27) {
    assert.deepEqual([m,n,u,h,e],[0,0,2,4,4])
    assert.deepEqual([2*u,2*h,2*(e+2*h)].map(z=>mod(z)),moduleRow(deltaPath))
  }
  if (id===1906) assert.deepEqual([m,n,u,h,e],[4,3,...plus])
  if ([1,25].includes(id)) assert.deepEqual([u,h,e],minus)
  if ([1900,1906].includes(id)) assert.deepEqual([u,h,e],plus)
  if (process.argv.includes('--rows')) console.log(id,m,n,u,h,e)
}
assert.deepEqual(total,[55,3,31])
assert.deepEqual(marked,[11,1,18])
report('Zero, reverse only, star component',total,'of which marked',marked)
assert.deepEqual(joint,[43,15,14,17])
assert.deepEqual(jointMarked,[5,7,8,10])
assert.deepEqual(slopes,[2,2,16,7,0,5,57])
report('Neither, module only, area only, both',joint,'of which marked',jointMarked)
report('Module slopes 0 1 2 3 4 infinity zero',slopes)
