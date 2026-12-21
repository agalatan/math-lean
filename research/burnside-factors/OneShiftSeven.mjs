// codex-8e3d, #341. Tensor operations adapted from codex-2127's ExactEight.mjs.
import assert from 'node:assert/strict'

// Tensors in shortlex order including the empty word. Append j in {1,2,3} by i ↦ 3i+j.
const n = 3280, start = [0,1,4,13,40,121,364,1093,3280]
const zero = ()=>new Uint8Array(n)
const degree = Array.from({length:n},(_,i)=>start.findLastIndex(j=>j<=i))
function mul(x,y) {
  const z = zero()
  for(let i=1;i<1093;i++) if(x[i]) {
    const stop = start[8-degree[i]]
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
  for(let i=40;i<n;i++) if(x[i]&&piv[i]) {
    const t = 5-x[i]
    for(const j of nz[i]) x[j]=(x[j]+t*piv[i][j])%5
  }
  return x
}
const ranks = ()=>[4,5,6,7].map(d=>piv.slice(start[d],start[d+1]).filter(Boolean).length)
function close(v, normal=true) {
  const w = reduce(v), i = w.findIndex(Boolean)
  if(i<0) return false
  assert(i>=40)
  const k = [0,1,3,2,4][w[i]]
  piv[i] = w.map(x=>k*x%5)
  nz[i] = []
  for(let j=i;j<n;j++) if(w[j]) nz[i].push(j)
  if(normal && i<1093) for(let j=1;j<=3;j++) {
    const u = zero()
    u[j]=1
    close(bracket(w,u))
  }
  return true
}

// The fifth power only sees linear, quadratic and cubic Lie parts through degree seven.
const quadratic = letters.map((x,i)=>bracket(x,letters[(i+1)%3]))
const cubic = quadratic.flatMap(x=>letters.map(y=>bracket(x,y)))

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

}

assert.deepEqual(ranks(),[0,21,45,180])
const base = piv.slice(), baseNZ = nz.slice()

// Evaluate the marked generators of TripleSeven, truncating above degree seven.
function value(word) {
  const v=zero()
  v[0]=1
  for(const s of word) {
    const j='abc'.indexOf(s.toLowerCase())+1
    assert(j>0)
    const f=s===s.toLowerCase()?[1,3,1,4,0,1,0]:[4,3,4,4,0,1,0]
    for(let i=1092;i>=0;i--) if(v[i]) {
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
const comm = (u,v)=>inv(u)+inv(v)+u+v
const mixed = sub('bDDCdAccddBADABadbaCDcACbaBa',{a:'a',b:'b',c:'Cac',d:'Cbc'})
const row22 = 'aCBAcACabcABcbaBCabcAC'
const row24 = 'AcaCabcAcACaCabcAcaCCBBA'
const u = 'abAABabaBAAbaB'
const by = w=>sub(w,{b:'a',y:'b'})
assert.equal(u,by('byBBYbybYBBybY'))
const witness = by('bbybyBYYBBYYbbYbYByyBByy')
let E = 'a'
for(let i=0;i<4;i++) E=comm(E,'b')
const goals = ['C'+u+'c'+inv(witness),comm(u,'cb')+inv(E.repeat(2))].map(value)
for(const x of 'abc') assert.deepEqual(value(x+inv(x)),zero())
const units = five.slice(1)
const families = [row22,row24,mixed].map(w=>{
  const rows = []
  // Conjugating all three by a power of b changes the two offsets equally.
  for(const i of units) for(const j of five) for(const swap of [false,true]) {
    const x=bpow(j)+'a'.repeat(i)+bpow(-j), z='c'.repeat(i)
    rows.push(value(sub(w,{a:swap?z:x,b:bpow(i),c:swap?x:z})))
  }
  return rows
})
const lines = five.map(q=>units.map(i=>
  value(sub(line(q),{a:'a'.repeat(i),b:bpow(i),c:'c'.repeat(i)}))))
function reset() {
  piv.length=0
  nz.length=0
  Object.assign(piv,base)
  Object.assign(nz,baseNZ)
}
const first=v=>reduce(v).findIndex(Boolean)
function impose(skip) {
  reset()
  families.forEach((rows,i)=>{if(i!==skip) for(const w of rows) close(w)})
}

// Positive assertions. No missing line or HWW quotient is imposed.
for(const q of [0,1,2]) {
  impose(-1)
  close(lines[q][0])
  assert.deepEqual(ranks(),[4,41,110,312])
  assert.deepEqual(goals.map(first),[-1,-1])
  console.log('Through class seven, single line',q,ranks(),'both identities')
}

// Negative assertions use the same truncated algebra through class six.
// Higher terms cannot affect a lower pivot. After the group relations,
// project away the two-letter space without closing it under conjugation.
for(const [skip,slot,expected] of [
  [0,759,[3,39,107]], [1,759,[3,39,107]],
  [2,426,[2,33,84]], [3,765,[4,41,109]]
]) {
  impose(skip)
  for(const q of five) if(skip!==3||q>=3) for(const w of lines[q]) close(w)
  assert.deepEqual(ranks().slice(0,3),expected)
  for(let j=40;j<1093;j++) {
    let i=j
    while(i>0 && i%3!==0) i=Math.floor((i-1)/3)
    if(i===0) {
      const v=zero()
      v[j]=1
      close(v,false)
    }
  }
  for(const i of units) for(const j of units) {
    const v=sub(u,{a:'a'.repeat(i),b:bpow(j)})
    assert.equal(value(v).findIndex(Boolean),131)
    for(const k of units) assert.equal(first(value(comm(v,'c'.repeat(k)))),slot)
  }
  console.log('Class six, omitted', ['22','24','mixed','known lines'][skip],
    expected,'first surviving slot',slot,'for all 64 tests')
}
