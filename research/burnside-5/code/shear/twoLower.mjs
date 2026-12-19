// codex-8e3d, #147. S76 in notes/TWOLOWER.md.
// Magnus arithmetic and interpolation adapted from pair-width.mjs (#109).
import assert from 'node:assert/strict'

const degree = 10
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

// Each letter of degree d costs d-1. In differences mode subtract the
// column at the same D exponent. At a fixed prefix, start after D.
function columns(g, differences=false, start=0) {
  const vs=[]
  function visit(w,j,room,base) {
    const v=project(log5(w))
    if (differences && j<=0) base=v
    else vs.push(base ? plus(v,base,-1) : v)
    for(let i=Math.max(start,j);i<letters.length;i++) {
      const [c,d]=letters[i]
      if(d-1<=room) visit(mul(w,c),i,room-d+1,base)
    }
  }
  visit(g,-1,degree-5,null)
  return vs
}

const cj=(a,b)=>product(inv(b),a,b)
const alphabet={a:x,b:y,A:inv(x),B:inv(y)}
const ev=s=>product(...[...s].map(c=>alphabet[c]))
const A=cm(x,cj(xp[2],y)), I=cm(A,product(inv(yp[2]),x)), Z=cm(A,cj(A,y))
const u=ev('AbabABaaBAABa'), v=ev('bAABAbbABBAABa')
const target=product(inv(Z),cj(I,u),inv(cj(I,v)))
assert.deepEqual(target.slice(0,128),one.slice(0,128))
assert(nz(target.slice(128,256)))
const T=project(log1(add(target,one,-1)))
const cut=d=>{
  const n=indices.findIndex(i=>i>=2**(d+1))
  assert(n>0)
  return w=>w.slice(0,n)
}
const c7=cut(7), c8=cut(8), c9=cut(9)
const residues=[0,1,2,3,4], lines=[...'01234v']
const all={}, diff8={}, fixed={}, C={}
for(const k of lines) {
  const g=k==='v'?y:mul(x,yp[Number(k)])
  const pref=residues.map(i=>product(g,...Array(i).fill(D)))
  C[k]=pref.map(w=>project(log5(w)))
  all[k]=columns(g)
  diff8[k]=columns(g,true).map(c8)
  fixed[k]=pref.map(w=>columns(w,true,1))
}

// Append an identity matrix to the columns so row operations record
// coefficients. Dependent columns give a triangular basis of the kernel.
function solutions(rhs,cols) {
  const R=new Span(), kernel=[]
  const len=rhs.length, n=cols.length
  for(let i=0;i<n;i++) {
    const row=new Uint8Array(len+n)
    row.set(cols[i])
    row[len+i]=1
    const w=R.reduce(row)
    if(nz(w.slice(0,len))) R.insert(w)
    else kernel.push(w.slice(len))
  }
  const b=new Uint8Array(len+n)
  b.set(rhs)
  const w=R.reduce(b)
  if(nz(w.slice(0,len))) return []
  let sol=[plus(new Uint8Array(n),w.slice(len),-1)]
  for(const v of kernel) sol=sol.flatMap(s=>residues.map(i=>plus(s,v,i)))
  return sol
}

const weight=mu=>mu.filter(Boolean).length
function profiles(s) {
  const R=new Span()
  for(const k of s) R.include(diff8[k])
  for(const k of s) {
    const sum=C[k].reduce((x,y)=>plus(x,y))
    assert(!nz(R.reduce(c8(sum))))
  }
  const cols=s.flatMap(k=>[1,2,3].map(i=>R.reduce(c8(plus(C[k][i],C[k][0],-1)))))
  const sol=solutions(R.reduce(c8(T)),cols)
  assert.equal(sol.length,s.length===5?125:15625)

  // Restore the five constant shifts per line, pruning by factor count.
  const result=[]
  for(const w of sol) {
    const list=s.map((_,j)=>{
      const [a,b,c]=w.slice(j*3,j*3+3)
      return residues.map(i=>[(25-a-b-c)%5,a,b,c,0].map(t=>(t+i)%5))
    })
    function visit(m,p) {
      if(m>13) return
      if(p.length===s.length) {
        result.push([m,p])
        return
      }
      for(const mu of list[p.length]) visit(m+Math.max(2,weight(mu)),p.concat([mu]))
    }
    visit(0,[])
  }
  assert.equal(result.length,s.length===6?242:s.includes('0')?5:0)
  console.log(s.join(''), sol.length, 'solutions,', result.length, 'profiles')
  return result
}

const counts=[0,0,0]
function excludeSparse(s) {
  // Any horizontal root is allowed. Other occupied lines have one
  // quadratic prefix each, with at most one second prefix if |s|=5.
  const opts9=s.map(k=>fixed[k].map(t=>t.map(c9)))
  const t=c9(T)
  function visit(R,j,room) {
    if(j===s.length) {
      assert(nz(R.reduce(t)))
      counts[0]++
      return
    }
    const opts=opts9[j]
    for(let i=0;i<5;i++) {
      const h=R.copy().include(opts[i])
      visit(h,j+1,room)
      if(room) for(let l=0;l<i;l++) visit(h.copy().include(opts[l]),j+1,false)
    }
  }
  visit(new Span().include(all['0'].map(c9)),1,s.length===5)
}

function excludeDense(s,m,p) {
  assert.equal(s.length,6)
  assert(m===12 || m===13)
  let b=T
  const R=new Span()
  if(m===12) R.insert(project(log5(D))) // one possible zero-vector root
  s.forEach((k,j)=>p[j].forEach((a,i)=>{
    if(a) {
      R.include(fixed[k][i])
      b=plus(b,C[k][i],-a)
    }
  }))
  assert(nz(R.reduce(b)))
  counts[m-11]++
}

for(let mask=0;mask<64;mask++) {
  const s=lines.filter((_,j)=>mask>>j&1)
  if(s.length===4) {
    const R=new Span()
    for(const k of s) R.include(all[k].map(c7))
    assert(nz(R.reduce(c7(T))))
  }
  if(s.length<5) continue
  let sparse=false
  for(const [m,p] of profiles(s)) {
    if(p.some(w=>!nz(w))) {
      assert.equal(s[0],'0')
      assert(p.slice(1).every(w=>!nz(w)))
      assert(weight(p[0])>=3)
      sparse=true
    } else excludeDense(s,m,p)
  }
  if(sparse) excludeSparse(s)
}
assert.deepEqual(counts,[31250,80,160])
console.log('Excluded', ...counts, 'cases. S76 lower bound 14.')
