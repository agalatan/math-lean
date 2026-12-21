// research/burnside-factors/ExactEight.mjs — codex-2127. The universal exponent-five class-eight line calculation.
import assert from 'node:assert/strict'

// Tensors in shortlex order including the empty word. Append j in {1,2,3} by i ↦ 3i+j.
const n = 9841, start = [0,1,4,13,40,121,364,1093,3280,9841]
const zero = ()=>new Uint8Array(n)
const degree = Array.from({length:n},(_,i)=>start.findLastIndex(j=>j<=i))
function mul(x,y) {
  const z = zero()
  for(let i=1;i<3280;i++) if(x[i]) {
    const stop = start[9-degree[i]]
    for(let j=1;j<stop;j++) if(y[j]) {
      const k = i*3**degree[j]+j
      z[k] = (z[k]+x[i]*y[j])%5
    }
  }
  return z
}
const plus = (x,k,y)=>x.map((v,i)=>(v+k*y[i])%5)
const bracket = (x,y)=>plus(mul(x,y),4,mul(y,x))
const letters = [1,2,3].map(j=>{
  const v=zero()
  v[j]=1
  return v
})
const piv = [], nz = []
function reduce(v) {
  const x = v.slice()
  for(let i=121;i<n;i++) if(x[i]&&piv[i]) {
    const t = 5-x[i]
    for(const j of nz[i]) x[j]=(x[j]+t*piv[i][j])%5
  }
  return x
}
const ranks = ()=>[5,6,7,8].map(d=>piv.slice(start[d],start[d+1]).filter(Boolean).length)
function close(v) {
  const w = reduce(v), i = w.findIndex(Boolean)
  if(i<0) return false
  assert(i>=121)
  const k = [0,1,3,2,4][w[i]]
  piv[i] = w.map(x=>k*x%5)
  nz[i] = []
  for(let j=i;j<n;j++) if(w[j]) nz[i].push(j)
  if(i<3280) for(let j=1;j<=3;j++) {
    const u = zero()
    u[j]=1
    close(bracket(w,u))
  }
  return true
}

// v^5 depends only on the pieces of v through degree four.
// Scale the first nonzero linear coordinate to one. Sample all constant,
// linear, quadratic, mixed and cubic coefficients that can contribute.
const quadratic = letters.map((x,i)=>bracket(x,letters[(i+1)%3]))
const cubic = quadratic.flatMap(x=>letters.map(y=>bracket(x,y)))
const quartic=cubic.flatMap(x=>letters.map(y=>bracket(x,y)))
const five = [0,1,2,3,4]
for(const a of five) for(const b of five) for(const c of five) {
  if((a||b||c)!==1) continue
  function sample(...slots) {
    let x = zero()
    x.set([a,b,c],1)
    for(const w of slots) x=plus(x,1,w)
    const y = mul(x,x)
    close(mul(mul(y,y),x))
  }
  sample()
  for(const w of quadratic.concat(cubic)) sample(w)
  for(const u of quadratic) for(const v of quadratic) sample(u,v)
  for(const u of quadratic) for(const v of cubic) sample(u,v)
  for(const u of quartic)sample(u)
  for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(let k=j;k<3;k++)sample(quadratic[i],quadratic[j],quadratic[k])
}
assert.deepEqual(ranks(),[21,45,180,570])
console.log('Powers',ranks())

// Evaluate the marked generators of TripleSeven, truncating above degree eight.
function value(word) {
  const v=zero()
  v[0]=1
  for(const s of word) {
    const j='abc'.indexOf(s.toLowerCase())+1
    assert(j>0)
    const f=s===s.toLowerCase()?[1,3,1,4,0,1,0,4]:[4,3,4,4,0,1,0,4]
    for(let i=3279;i>=0;i--) if(v[i]) {
      let m=i
      for(const k of f) {
        m=3*m+j
        if(m>=n) break
        v[m]=(v[m]+k*v[i])%5
      }
    }
  }
  v[0]=0
  return v
}
const inv = w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
const bpow = i=>'b'.repeat((i%5+5)%5)
const line = q=>five.map(k=>bpow((q-2)*k)+'c'+bpow(2*k)+'A'+bpow(-q*k)).join('')
function sub(w,images) {
  return [...w].map(s=>s<'a'?inv(images[s.toLowerCase()]):images[s]).join('')
}
const moves = [{a:'c',b:'b',c:'a'}, {a:'aa',b:'bb',c:'cc'}]
const comm = (u,v)=>inv(u)+inv(v)+u+v
for(const h of ['a','b','abAB',comm('abAB','a'),comm('abAB','b')]) {
  const t = sub(h,{a:'b',b:'c'})
  moves.push({a:h+'a'+inv(h),b:'b',c:'c'}, {a:'a',b:'b',c:inv(t)+'c'+t})
}
const queue=[]
function include(w) {
  if(close(value(w))) queue.push(w)
}
for(const q of [0,1,2]) include(line(q))
assert.deepEqual(ranks(),[24,53,203,637])
console.log('Three known lines',ranks())
const mixed = sub('bDDCdAccddBADABadbaCDcACbaBa',{a:'a',b:'b',c:'Cac',d:'Cbc'})
const both = mixed+sub(mixed,moves[0])
const ad = w=>'B'+inv(w)+'b'+w
const correction = ad(ad(ad(both)))
assert.equal(value(mixed).findIndex(Boolean),44)
const r = reduce(value(line(-1))), s = reduce(value(line(-2)))
assert(r.findIndex(Boolean)>=1093)

for(let x of 'abc')assert.deepEqual(value(x+inv(x)),zero())
// Check the two exact identities through degree eight, and the defect at degree eight
// of retaining only the degree-seven term.
const doubled = sub(correction,moves[1])
const root = 'ac'.repeat(3)
const fixed = doubled+inv(root)+inv(correction)+root
const D='cA'
assert.deepEqual(reduce(value(line(-1)+inv(fixed))),zero())
assert.deepEqual(reduce(value(line(-2)+D+line(-1)+inv(D))),zero())
const oldDefect = reduce(value(line(-1)+inv(correction).repeat(2)))
assert.equal(oldDefect.findIndex(Boolean),4202)
assert.equal(plus(r,1,s).findIndex(Boolean),4349)
console.log('Degree-eight defects', oldDefect.findIndex(Boolean),plus(r,1,s).findIndex(Boolean))

// Increase the imposed space only after the universal comparisons.
for(let i=0;i<queue.length;i++) for(const m of moves) include(sub(queue[i],m))
console.log('Closed lines',ranks(),queue.length)
for(const q of [-1,-2]) {
  const w = reduce(value(line(q)))
  const j = w.findIndex(Boolean)
  console.log(q,j,w[j])
  assert.equal(j,1451)
  assert.equal(w[j],q===-1?1:4)
}
console.log('After orbit closure',reduce(plus(r,1,s)).findIndex(Boolean),reduce(oldDefect).findIndex(Boolean))
assert.deepEqual(ranks(),[24,53,212,671])
assert.equal(queue.length,22)
assert.deepEqual(reduce(plus(r,1,s)),zero())
assert.equal(reduce(oldDefect).findIndex(Boolean),4205)
