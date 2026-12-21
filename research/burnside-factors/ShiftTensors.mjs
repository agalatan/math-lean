// codex-8e3d, #341 and #343. Tensor operations adapted from codex-2127's ExactEight.mjs.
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
function reset() {
  piv.length=0
  nz.length=0
  Object.assign(piv,base)
  Object.assign(nz,baseNZ)
}
const first=v=>reduce(v).findIndex(Boolean)

export {letters,zero,bracket,plus,piv,close,reduce,first,reset,ranks,five,inv,bpow,line,sub,comm,value}
