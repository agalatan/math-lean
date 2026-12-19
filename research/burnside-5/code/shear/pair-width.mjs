// codex-8e3d, #109. Mod-five Magnus projection for S29.
import assert from "node:assert/strict"

const degree = Number(process.argv[2] ?? "11")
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
const q=y,r=product(inv(x),y,x),p=product(inv(r),q,r)
const W1=cm(cm(cm(p,inv(q)),q),p)
const W2=cm(product(p,q,p),product(inv(q),p,inv(q)))
for (const w of [W1,W2])assert.deepEqual(w.slice(0,64),one.slice(0,64))
const targets=[W1,W2].map(w=>project(log1(add(w,one,-1))))

const extra=[]
const c=mul(inv(q),p)
function tail(w,j,k) {
  if(j>=5)extra.push(project(add(w,one,-1)))
  if(k+1<=degree)tail(cm(w,q),j+1,k+1)
  if(k+3<=degree)tail(cm(w,c),j+1,k+3)
}
tail(cm(c,q),2,4)

const [u,v]=targets, exceptional=plus(v,u,-2)
const I=[0,1,2,3,4], lines="01234", withY="0123v"
const g=k=>k==="v"?y:mul(x,yp[Number(k)])
const at=(k,i)=>product(g(k),...Array(i).fill(D))
const col=(k,i)=>project(log5(at(k,i)))
const cut=(v,d)=>v.slice(0,indices.findIndex(i=>i>=2**(d+1)))
const base=()=>new Span().include(extra)
function low() {
  // At degree six these five differences are independent. In the
  // all-outside case the W1 coordinates in that basis are all 1.
  for(const keys of [lines,withY]) {
    const s=new Span()
    let sum=u.slice().fill(0)
    for(const k of keys) {
      const w=plus(col(k,1),col(k,0),-1)
      assert.ok(s.insert(cut(w,6)))
      sum=plus(sum,w)
    }
    if(keys===lines)assert.deepEqual(cut(sum,6),cut(u,6))
    assert.ok(!nz(cut(exceptional,6)))
  }
  // With the vertical line, allow the exceptional word, Z and
  // the vertical [D,y] column freely. The other nine are independent.
  const s=new Span().include([...extra,exceptional].map(v=>cut(v,7)))
  const third=(k,i)=>cut(plus(project(log5(mul(g(k),letters[i][0]))),col(k,0),-1),7)
  s.insert(third("v",2))
  for(const k of withY)for(const i of [1,2]) {
    if(k!=="v" || i!==2)assert.ok(s.insert(third(k,i)))
  }
  console.log("Low coordinates checked through degree seven.")
}
function support() {
  const data={z:columns(D,2)}
  for(const k of lines+"v")data[k]=columns(g(k))
  assert.deepEqual([indices.length,extra.length,data.v.length,data.z.length],
                   [434,20,186,3])
  for(const [keys,rank] of [["012vz",364],["013vz",364],["0123z",370],["0123v",380]]) {
    const s=base()
    for(const k of keys)s.include(data[k])
    assert.equal(s.rows.size,rank)
    if(keys==="0123v")assert.ok(!s.insert(exceptional))
    assert.ok(s.insert(u))
    if(keys!=="0123v")assert.ok(s.insert(v))
    console.log(keys,rank,"->",s.rows.size)
  }
}

function nonexceptional(allowTriple=false) {
  // Permit independent higher coordinates at every possible quadratic
  // coordinate first. Afterwards keep only the two actually selected.
  const paired=allowTriple ? "0123" : lines
  const free=base()
  if(allowTriple)free.include(columns(g(4))).include(columns(D,2))
  const s=free.copy()
  for(const k of paired)s.include(columns(g(k),1,0,0))
  assert.equal(s.rows.size,allowTriple ? 368 : 363)
  assert.ok(!s.insert(exceptional))
  const options=[]
  for(const k of paired) {
    const b=I.map(i=>s.reduce(col(k,i))), choices=[]
    for(const i of I)for(const j of I)if(i>j) {
      const m=I.find(h=>h*(i-j)%5===1)
      choices.push({i,j,m,d:plus(b[i],b[j],-1)})
    }
    options.push(choices)
  }
  let count=0
  const hits=[]
  function visit(r,chosen) {
    if(chosen.length===paired.length) {
      count++
      if(!nz(r))hits.push(chosen)
      return
    }
    for(const o of options[chosen.length])visit(plus(r,o.d,-o.m),[...chosen,o])
  }
  visit(s.reduce(u),[])
  assert.deepEqual([count,hits.length],[10**paired.length,10])
  const cache=new Map()
  for(const cfg of hits) {
    const t=free.copy()
    let w=u
    for(const [k,{i,j,m}] of cfg.entries()) {
      w=plus(w,plus(col(k,i),col(k,j),-1),-m)
      for(const h of [i,j]) {
        const key=5*k+h
        if(!cache.has(key))cache.set(key,columns(at(k,h),1,1,0))
        t.include(cache.get(key))
      }
    }
    if(!allowTriple)assert.equal(t.rows.size,355)
    for(const b of I)assert.ok(nz(t.reduce(plus(w,exceptional,b))))
  }
  console.log("Nonexceptional pairs:",count,"->",hits.length,"-> 0")
}
function matched(keys,only=null,allowTriple=false) {
  const s=base()
  // Conjugating the whole product by a power of y fixes the
  // exceptional target modulo the allowed gamma_5 columns.
  for(const k of I) {
    const [a,b]=[W1,W2].map(z=>project(log1(add(product(inv(yp[k]),z,yp[k]),one,-1))))
    assert.ok(!s.insert(plus(plus(b,a,-2),exceptional,-1)))
  }
  const choices=[...keys].map((k,j)=>{
    const coords=only ? [Number(only[j])] : (j===0 ? [0] : I)
    const match=keys===lines || allowTriple ? 0 : (k==="v" ? 1 : 2)
    return coords.map(i=>[i,columns(at(k,i),1,1,match)])
  })
  let count=0
  const hits=[]
  function go(t,a) {
    if(a.length===5) {
      count++
      if(!t.insert(exceptional))hits.push(a)
      return
    }
    for(const [i,list] of choices[a.length])go(t.copy().include(list),a+i)
  }
  go(s,"")
  assert.equal(count,only ? 1 : 625)
  assert.deepEqual(hits,allowTriple ? seven : !only && keys===withY ? ["03142"] : [])
  console.log("Exceptional pairs:",keys,"degree",degree,count,"->",hits.length,...hits)
}

// S32, #112. Allow all zero-vector roots and every matched
// quadratic prefix outside the vertical line.
function verticalPair() {
  const d=plus(col("v",1),col("v",0),-1)
  assert.deepEqual(cut(u,6),cut(plus(u.slice().fill(0),d,4),6))
  const s=base().include(columns(D,2))
  for(const k of "0123")s.include(columns(g(k),1,0,0))
  const tails=I.map(i=>columns(at("v",i),1,1,0))
  for(const i of I)for(const j of I)if(i>j) {
    const m=I.find(h=>h*(i-j)%5===4)
    const w=plus(u,plus(col("v",i),col("v",j),-1),-m)
    const t=s.copy().include(tails[i]).include(tails[j])
    assert.equal(t.rows.size,364)
    for(const b of I)assert.ok(nz(t.reduce(plus(w,exceptional,b))))
  }
  console.log("Vertical pair: all ten choices excluded.")
}

function exceptionalTriple() {
  const zero=columns(D,2)
  for(const keys of [lines,withY]) {
    const t=base(), s=new Span()
    s.include([...extra,exceptional].map(v=>cut(v,7)))
    for(const k of keys) {
      t.include(columns(g(k)))
      for(const i of [1,2]) {
        const d=plus(project(log5(mul(g(k),letters[i][0]))),col(k,0),-1)
        s.insert(cut(d,7))
      }
    }
    // With exactly one zero vector, its degree-two part must vanish.
    assert.ok(!t.insert(exceptional))
    for(const v of zero.slice(1))assert.ok(!t.insert(plus(v,zero[0],-1)))
    assert.ok(t.insert(zero[0]))
    // A triple cannot have a nonzero second binomial moment.
    for(const k of keys) {
      const w=plus(plus(col(k,2),col(k,1),-2),col(k,0))
      assert.ok(nz(s.reduce(cut(w,7))))
    }
  }
  console.log("Single zero-vector and second-moment tests passed.")
}

const seven=["00002","01232","01233","02411","02412","03142","03144"]
function remainingTriples() {
  // At least one of 0,1 is a pair. Match its two cubic coordinates.
  const cache=new Map()
  for(const a of seven)for(const pair of "01") {
    const t=base()
    for(const [j,k] of [...withY].entries()) {
      const match=k===pair ? 2 : 0
      const key=k+a[j]+match
      if(!cache.has(key))cache.set(key,columns(at(k,Number(a[j])),1,1,match))
      t.include(cache.get(key))
    }
    assert.ok(t.insert(exceptional))
  }
  console.log("Seven tuples times two choices of pair excluded through twelve.")
}

if(degree===11) {
  low()
  support()
  nonexceptional()
  matched(lines)
  matched(withY)
  nonexceptional(true)
  verticalPair()
  exceptionalTriple()
  matched(withY,null,true)
} else {
  matched(withY,"03142")
  remainingTriples()
}
