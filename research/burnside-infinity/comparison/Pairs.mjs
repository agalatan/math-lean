// codex-2f29. Node.js >=20. Independent marks in R versus the pair ab,ba.
// All group computations use the repository's HWW table and its normal forms.
const report = (...args) => { if (!process.argv.includes('--rows')) console.log(...args) }
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,b,mul,product,bracket,inv,closure} from '../../burnside-star/code/Hww.mjs'

const range = (i,j) => Array.from({length:j-i+1},(_,k)=>k+i)
const first = x => x.findIndex(n=>n!==0)
const checkPivots = (xs,expected) => assert.deepEqual(xs.map(first),expected)
const layer = x => x.slice(15,19)
const next = x => x.slice(19,23)
const digits = xs => xs.join('')
const line = xs => {
  const scale = [0,1,3,2,4][xs.find(x=>x)||0]
  return digits(xs.map(n=>n*scale%5))
}
const comm = (xs,ys,normalizers) =>
  closure(xs.flatMap(x=>ys.map(y=>bracket(x,y))),normalizers)
const lower = (gens,n) => {
  const g = [null,closure(gens)]
  while (g.length<=n) g.push(comm(g.at(-1),gens,gens))
  return g
}
const basis = [a,b]
const L = lower(basis,9)
for (const [i,j] of [[7,15],[8,19],[9,23]]) checkPivots(L[i],range(j,34))
const A = lower([mul(a,b),mul(b,a)],7)
assert.deepEqual(A.slice(1).map(s=>s.length),[14,12,11,9,6,4,0])

const plane = [15,17,...range(19,34)]
const C = comm(comm(L[3],L[3],basis),basis,basis)
checkPivots(C,plane)
const pair = (x,y) => {
  const c = bracket(y,x)
  const t = bracket(bracket(c,y),bracket(c,x))
  return [bracket(t,x),bracket(t,y)]
}
const [p,q] = pair(a,b)
checkPivots(closure([p,q],basis),plane)
assert.deepEqual([p,q].map(x=>digits(layer(x))),['1200','0042'])
assert.deepEqual(pair(b,a).map(x=>digits(layer(x))),['0013','4300'])
const four = [p,q].flatMap(s=>basis.map(u=>digits(next(bracket(s,u)))))
assert.deepEqual(four,['1000','0200','0420','0003'])
const tail = bracket(mul(p,inv(q)),mul(a,b))
assert.equal(first(tail),19)
assert.equal(digits(next(tail)),'1332')

const csv = new URL('../shlepkin/Shlepkin-89.csv',import.meta.url)
const lines = readFileSync(csv,'utf8').trim().split(/\r?\n/)
const keys = lines.shift().split(',')
const columns = lines.map(s=>{
  const cells = s.split(',')
  assert.equal(cells.length,keys.length)
  const row = Object.fromEntries(keys.map((k,i)=>[k,cells[i]]))
  const expand = w => w.replaceAll('v','ab').replaceAll('w','ba')
  assert.equal(expand(row.left_vw),row.left_ab)
  assert.equal(expand(row.right_vw),row.right_ab)
  if (row.catalogue_id==='27') {
    const binary = w => w.replaceAll('a','0').replaceAll('b','1')
    assert.equal(binary(row.left_ab),'01100110100101101001011010011001')
    assert.equal(binary(row.right_ab),'10011001011010010110100101100110')
  }
  const value = (w,y=b) => {
    assert.match(w,/^[vw]+$/)
    return product([...w].map(c=>c==='v'?a:y))
  }
  const evaluate = y => mul(value(row.left_vw,y),inv(value(row.right_vw,y)))
  const rel = evaluate(b)
  if (row.catalogue_id==='27') checkPivots(closure([rel,evaluate(inv(b))],basis),plane)
  assert(first(rel)>=15)
  return {id:+row.catalogue_id,marked:!!row.lean_finiteness_criterion,rel,key:line(layer(rel))}
})
assert.equal(new Set(columns.map(x=>x.id)).size,89)
assert.equal(columns.length,89)
const counts = {}
for (const {key,marked,rel} of columns) {
  const entry = counts[key]??=[0,0]
  entry[0]++
  if (marked) entry[1]++
  if (key==='0000') assert(['1332','4223'].includes(digits(next(rel))))
}
assert.deepEqual(counts,{'1213':[47,0],'1221':[10,9],'1234':[15,11],
  '1242':[12,10],'0111':[1,0],'0000':[4,0]})
const ids = key => columns.filter(x=>x.key===key).map(x=>x.id).sort((a,b)=>a-b)
assert(columns.some(x=>x.id===27&&x.marked))
assert.deepEqual(ids('0111'),[29])
assert.deepEqual(ids('0000'),[250,251,1859,1893])
// Two independent seventh-layer lines suffice under normal closure.
const get = id => columns.find(r=>r.id===id).rel
checkPivots(closure([get(27),get(1906)],basis),plane)
for (const which of [undefined,true,false]) {
  const rs = columns.filter(x=>which===undefined||x.marked===which).map(x=>x.rel)
  checkPivots(closure(rs),which?[15,17,...range(19,34)]:[15,16,17,...range(19,34)])
}
report('Independent marks, projective entries 15-18. Each pair counts all and marked.',counts)
report('Four layer-eight rows',ids('0000'),'off plane',ids('0111'))
report('C(R), all rows and marked rows have log orders 18, 19 and 18.')

if (process.argv.includes("--rows")) for (const r of columns) console.log(r.id,r.key)
