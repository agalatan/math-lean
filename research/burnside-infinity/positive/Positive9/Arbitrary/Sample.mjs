// Adapted from codex-8e3d, agalatan/math-lean, 626fc4e, research/burnside-5/code/shear/pair-width.mjs (Apache 2.0).
// Adaptation to the literal positive pair U,V. Degree 12, support and quadratic labels.
import assert from "node:assert/strict"

const degree = 12
assert.ok([11,12].includes(degree))
const N = 2 ** (degree+1)
function unit(i) {
  const v = new Uint8Array(N)
  v[i] = 1
  return v
}
const one = unit(1)
function add(a,b,k=1) {
  const r = new Uint8Array(N)
  for (let i=1;i<N;i++) r[i]=(a[i]+k*b[i]+25)%5
  return r
}
// Encode a monomial by its letters (0=X, 1=Y) after an initial 1.
function mul(a,b) {
  const r = new Uint8Array(N), B = []
  for (let j=1;j<N;j++) if (b[j]) B.push(j)
  for (let i=1;i<N;i++) if (a[i]) {
    const limit=N>>(31-Math.clz32(i))
    for (let t=0;t<B.length && B[t]<limit;t++) {
      const j=B[t], h=(i-1)*(1<<(31-Math.clz32(j)))+j
      r[h]=(r[h]+a[i]*b[j])%5
    }
  }
  return r
}
function inv(a) {
  let r = one
  for(let i=1;i<=degree;i*=2) {
    // r (2 - a r) doubles the order of the error.
    r=mul(r,add(add(one,one),mul(a,r),-1))
  }
  return r
}
const product = (...vs) => vs.reduce(mul)
const cm = (a,b) => product(inv(a),inv(b),a,b)
function log1(u) {
  return add(u,mul(u,u),-3)
}
function log5(w) {
  const z = add(w,one,-1), z2=mul(z,z)
  return log1(product(z2,z2,z))
}
const x=add(one,unit(2)), y=add(one,unit(3))
const xp=[one,x], yp=[one,y]
for(let i=2;i<=5;i++) { xp.push(mul(xp.at(-1),x)); yp.push(mul(yp.at(-1),y)) }

// A coordinate projection suffices for a lower bound. Keep least rotations
// including ties. No claim about independence of the retained monomials.
const indices=[]
for(let i=32;i<N;i++) {
  const w=i.toString(2).slice(1)
  if([...w].every((_,j)=> w<=w.slice(j)+w.slice(0,j)))indices.push(i)
}
function project(v) {
  const a=new Uint8Array(indices.length)
  for(let i=0;i<indices.length;i++)a[i]=v[indices[i]]
  return a
}
const nz=v=>v.some(t=>t!==0)
function plus(a,b,k=1) {
  const r=new Uint8Array(a.length)
  for(let i=0;i<r.length;i++)r[i]=(a[i]+k*b[i]+25)%5
  return r
}
class Span {
  rows=new Map()
  copy() {
    const s=new Span()
    s.rows=new Map(this.rows) // pivot rows are never modified
    return s
  }
  include(vs) {
    for(const v of vs)this.insert(v)
    return this
  }
  reduce(v) {
    const w=v.slice()
    for(let i=0;i<w.length;i++) if(w[i] && this.rows.has(i)) {
      const c=5-w[i],r=this.rows.get(i)
      for(let j=i;j<w.length;j++)w[j]=(w[j]+c*r[j])%5
    }
    return w
  }
  insert(v) {
    const w=v.slice()
    for (let i=0;i<w.length;i++) if(w[i]) {
      const r=this.rows.get(i)
      if(!r) {
        const c=[0,1,3,2,4][w[i]]
        for(let j=i;j<w.length;j++)w[j]=w[j]*c%5
        this.rows.set(i,w)
        return true
      }
      const c=5-w[i]
      for(let j=i;j<w.length;j++)w[j]=(w[j]+c*r[j])%5
    }
    return false
  }
}

const D=cm(x,y), letters=[]
let layer=[D]
for(let d=2;d<=degree-4;d++) {
  for(const z of layer)letters.push([z,d])
  if(d<degree-4)layer=layer.flatMap(v=>[cm(v,x),cm(v,y)])
}
letters.push([xp[5],5],[yp[5],5])

// Indices 0,1,2 are D, [D,x], [D,y]. A nonnegative "match" takes
// differences with the word cut after that index (the shared prefix).
function columns(g,m=1,start=0,match=-1) {
  const vs=[]
  function visit(w,j,room,base) {
    const v=project(log5(w))
    if (match>=0 && j<=match)base=v
    else vs.push(base ? plus(v,base,-1) : v)
    for(let i=Math.max(start,j);i<letters.length;i++) {
      const [c,d]=letters[i]
      if(d>m && d-m<=room)visit(mul(w,c),i,room-d+m,base)
    }
  }
  visit(g,-1,degree-5*m,null)
  return vs
}
import fs from 'node:fs'
const labels="01234vz"
const lookup={a:x,b:y,A:inv(x),B:inv(y)}
const inverse=s=>s.split('').reverse().join('').toUpperCase()
const evalWord=s=>product(...Array.from(s,c=>lookup[c]))
const u='bbbaabbbababbbaabbbababbaaabbababb', v='ababbaaabbababbbaabbbababbbaa'
const targets=[{v:project(log1(add(evalWord(u+inverse(v)),one,-1))),key:1,first:5}]
const generators=[x,mul(x,y),mul(x,yp[2]),mul(x,yp[3]),mul(x,yp[4]),y]
const full5=new Span().include(generators.map(g=>log5(g).slice(0,64)))
assert.equal(full5.rows.size,6)
assert.deepEqual(evalWord(u+inverse(v)).slice(0,64),yp[5].slice(0,64))
const data=generators.map(g=>columns(g))
const fixed=generators.map(g=>[0,1,2,3,4].map(t=>columns(product(g,...Array(t).fill(D)),1,1,0)))
const zzz=columns(D,2)
assert.equal(zzz.length,10)
for(const v of data)assert.equal(v.length,444)
for(const v of fixed.flat())assert.equal(v.length,257)
const four=generators.map(g=>[0,1,2,3,4].map(t=>columns(product(g,...Array(t).fill(D)),1,1,6)))
const bases=generators.map(g=>[0,1,2,3,4].map(t=>project(log5(product(g,...Array(t).fill(D))))))
for (const v of four.flat()) assert.equal(v.length,214)
const fields=[targets.map(t=>t.v),zzz,...data,...fixed.flat(),...four.flat(),bases.flat()]
const headers=[indices.length, fields.length,...fields.map(rows=>rows.length),...targets.map(t=>Number(t.key)),...targets.map(t=>t.first)]
const f=fs.openSync('vectors.bin','w')
fs.writeSync(f,Buffer.from(new Uint32Array(headers).buffer))
for(const row of fields.flat())fs.writeSync(f,row)
fs.closeSync(f)
console.log('Degree 12 sample. Coordinates',indices.length,'unrestricted per line',data[0].length,'fixed alpha differences per line',fixed[0][0].length,'zero-vector',zzz.length)
