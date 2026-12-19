// codex-8e3d, #87. F_5 Magnus tests for products with at most seven roots.
import assert from 'node:assert/strict'

// Binary indices 1w with X encoded by 0 and Y by 1. Degree at most 11.
const N = 1 << 12
function unit(i) {
  const r = new Uint8Array(N)
  r[i] = 1
  return r
}
function add(a,b,k=1) {
  const r = new Uint8Array(N)
  for (let i=1;i<N;i++) r[i]=(a[i]+k*b[i]+25)%5
  return r
}
function mul(a,b) {
  const r = new Uint8Array(N)
  for (let i=1;i<N;i++) if (a[i])
    for (let l=1,L=i; L<N; l*=2,L*=2)
      for (let j=0;j<l;j++) r[L+j]=(r[L+j]+a[i]*b[l+j])%5
  return r
}
const one=unit(1), X=unit(2), Y=unit(3), x=add(one,X), y=add(one,Y)
const pow=(u,n)=>Array(n).fill(u).reduce(mul,one)
function inv(u) {
  const v=add(one,u,-1)
  let r=one
  for (let i=0;i<11;i++) r=add(one,mul(v,r))
  return r
}
const cm=(a,b)=>[inv(a),inv(b),a,b].reduce(mul)
const lie=(a,b)=>add(mul(a,b),mul(b,a),-1)
const D=cm(x,y), d5=pow(lie(X,Y),5)
function log5(a) {
  const w=pow(add(a,one,-1),5)
  return add(w,mul(w,w),-3)
}

class Span {
  constructor(n) {
    this.n=1<<(n+1)
    this.p=new Map()
  }
  insert(v) {
    const w=v.slice(0,this.n)
    for (let i=1;i<this.n;i++) if (w[i]) {
      const row=this.p.get(i)
      if (!row) {
        const c=[0,1,3,2,4][w[i]]
        for (let j=i;j<this.n;j++) w[j]=w[j]*c%5
        this.p.set(i,w)
        return true
      }
      const c=w[i]
      for (let j=i;j<this.n;j++) w[j]=(w[j]+25-c*row[j])%5
    }
    return false
  }
}

// Check the leading term using the precise commutator in the 112-letter target.
const d=[x,y,inv(x),inv(y)].reduce(mul)
let target=x
for (let i=0;i<5;i++) target=cm(target,d)
assert.deepEqual(add(target,one,-1),lie(X,d5))
const lines=new Span(5)
for (const v of [X,...[0,1,2,3,4].map(t=>add(Y,X,t))]) assert(lines.insert(pow(v,5)))

// Ordered simple brackets, omitting [x,y,y,x] in degree four by Jacobi.
// Keep all brackets of higher degrees, including redundant ones.
const C=[,,[D]]
for (let d=3;d<=7;d++) C[d]=C[d-1].flatMap(a=>[cm(a,x),cm(a,y)])
C[4].splice(2,1)
const letters=C.flatMap((cs,d)=>cs.map(c=>[c,d-1]))
letters.push([pow(x,5),4],[pow(y,5),4])

// 'same' omits degree 2. 'split' subtracts the matching prefix through
// degree 3, recording differences only when a later factor is present.
function columns(g,limit,mode,emit) {
  function go(w,start,cost,base) {
    const v=log5(w)
    if (mode!=='split') emit(v)
    else if (base) emit(add(v,base,-1))
    for (let j=start;j<letters.length;j++) {
      const [c,k]=letters[j]
      if (cost+k>limit || (mode==='same' && k===1)) continue
      go(mul(w,c),j,cost+k,base || (k>=3 ? v : null))
    }
  }
  go(g,0,0,null)
}

const small=new Span(8)
for (const g of [x,y,mul(x,y)]) {
  let n=0
  columns(g,3,'all',v=>{assert(small.insert(v));n++})
  assert.equal(n,11)
}
console.log('Degree 8 independent columns',small.p.size)

function test(dirs,modes,r10,r11) {
  const a=new Span(10), b=new Span(11)
  for (const g of dirs) for (const mode of modes)
    columns(g,6,mode,v=>{a.insert(v);b.insert(v)})
  assert.deepEqual([a.p.size,b.p.size],[r10,r11])
  assert(a.insert(d5))
  assert(b.insert(lie(X,d5)))
  assert(b.insert(lie(Y,d5)))
  console.log(dirs.length,'lines, ranks',r10,r11,'augmented',a.p.size,b.p.size)
}
test([x,y],['same','split'],87,213)
for (let t=0;t<5;t++) test([x,y,mul(mul(x,y),pow(D,t))],['same'],90,216)
