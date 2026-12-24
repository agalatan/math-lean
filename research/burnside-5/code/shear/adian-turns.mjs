// codex-2f29, #640. Check the obstruction to a repair at the 160 central vertices.
import assert from 'node:assert/strict'
import {a as y,h as x,one,pow,mul} from '../../../burnside-pentagon/collect.mjs'

const letters={x,y,X:pow(x,4),Y:pow(y,4)}
const key=v=>v.slice(2).join('')
const [r,r2]=['xyXyxYXYxyXyxyXYxYXyxyX','xyXYxYXyxyXYxyXyxYXYxyX']
const s='xYXYxyXyxYXyxyXYxYXy', t='xyXyxYXYxyyXYxYXyxyXY'
assert.deepEqual([r.length,r2.length,s.length,t.length],[23,23,20,21])

// Delete each copy seam Xx. The four yy joins already spell y^2.
const marks=new Map()
for(const root of [r,r2]) {
  const z=root.repeat(5).replaceAll('Xx','')
  assert.equal(z.length,107)
  assert(!z.match(/xX|Xx|yY|Yy|(.)\1\1/))
  for(const a of ['x','X'])for(const b of ['y','Y']) {
    const sign={x:a,X:a==='x'?'X':'x',y:b,Y:b==='y'?'Y':'y'}
    let v=one
    for(let i=0;i<z.length;i++) {
      const k=key(v)
      if(i>=33 && i<=74 && !marks.has(k))marks.set(k,marks.size+1)
      v=mul(v,letters[sign[z[i]]])
    }
    assert.deepEqual(v,one)
  }
}
assert.equal(marks.size,160)
assert(!marks.has(key(one)))

// Formal x-edge factors with the y-loops recorded separately.
function trace(w,expected) {
  let v=one
  const path=[], loops=[]
  for(let i=0;i<5*w.length;i++) {
    const c=w[i%w.length], u=key(v)
    v=mul(v,letters[c])
    const z=key(v)
    if(c==='x'||c==='X') {
      if(marks.has(u))path.push(marks.get(u))
      if(marks.has(z))path.push(-marks.get(z))
    } else if(u===z)loops.push([i,c,u===key(one)?'base':'remote'])
  }
  assert.deepEqual(v,one)
  assert.deepEqual(loops,expected)
  return path
}
function reduce(w) {
  const a=[]
  for(const j of w) {
    if(j===-a.at(-1))a.pop()
    else a.push(j)
  }
  return a
}
const inv=w=>w.slice().reverse().map(j=>-j)
const W=trace(r,[[57,'y','remote']])
const S=trace(s,[[99,'y','base']])
const T=trace(t,[[104,'Y','base']])
const L=inv(reduce(S).slice(0,11))
assert.deepEqual(reduce(W),reduce([...L,...T,...inv(S),...inv(L)]))
console.log({vertices:marks.size, reducedLengths:[W,S,T].map(w=>reduce(w).length), conjugator:L.length})
