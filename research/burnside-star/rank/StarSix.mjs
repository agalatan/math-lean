// codex-8e3d. Supplement to Six.mjs. Node.js 20+.
// Plain run uses no data files. Optional HWW section takes a path to the
// repository root and checks maps on finite images only.
import assert from "node:assert/strict"
import {resolve} from "node:path"
import {pathToFileURL} from "node:url"

const F=[0,1,2,3,4], mod=x=>(x%5+5)%5

// Normal form in the free product of three cyclic groups of order five.
const flip=c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()
const inv=w=>Array.from(w,flip).reverse().join("")
const p=(w,i)=>(i<0?inv(w):w).repeat(Math.abs(i))
const ad=(g,w)=>g+w+inv(g)
function red(w) {
  const r=[]
  for (const c of w) {
    if (r.at(-1)===flip(c)) r.pop()
    else if (r.at(-1)===c && r.at(-2)===c) r.splice(-2,2,flip(c),flip(c))
    else r.push(c)
  }
  return r.join("")
}
const eq=(a,b)=>assert.equal(red(a),red(b))
const Z=i=>ad(p("y",i),"z"), W=i=>ad(p("y",i),"yu")
const S=i=>p("y",i)+p("z",i-1)+"U"+p("z",3-i)+p("y",-1-i)
const A=i=>p("y",i)+p("z",i)+"U"+p("z",2-i)+p("y",-1-i)
const V=i=>p("u",-i)+p("z",-i)+"y"+p("z",i-1)+p("u",i+1)
const L=i=>p("u",-i)+p("y",-i)
for (const i of F) {
  const B=ad(inv(L(i)),V(i))
  eq(A(i),ad("Y",S(i+1)))
  eq(L(i+1),L(i)+inv(W(i)))
  eq(A(i),p(Z(i),i)+inv(W(i))+p(Z(i+1),2-i))
  eq(B,p(Z(i),-i)+p(Z(i+1),i-1)+W(i))
  eq(Z(i+1),ad(p(Z(i),i),B)+A(i))
  eq(W(i),p(Z(i+1),1-i)+p(Z(i),i)+B)
  eq(Array.from(W(i),flip).join(""),inv(W(-i-1)))
}
console.log("The two triples recover the six generators.")

// Aligned markings. Their common product survives the free-product stage.
const Fmark=i=>ad("y",S(i)), Rmark=i=>p("u",-i)+p("z",-i)+p("y",-i)
for (const i of F) {
  eq(V(i)+Rmark(i+2),Rmark(i)+Fmark(i))
  eq(inv(Rmark(i))+V(i)+Rmark(i+1),p(Z(i+1),-2))
}
function shared(k) {
  return red(F.map(i=>V(mod(i*k))).join(""))
}
eq(shared(2),F.map(i=>Fmark(mod(i*2))).join(""))
assert(shared(2).length>0)

// In the free factor on R_1,...,R_4, encode R_j by j and R_j^(-1) by -j.
function block(...xs) {
  const out=[]
  for (const x of xs) if (x!==0) {
    if (out.at(-1)===-x) out.pop()
    else out.push(x)
  }
  return out.join(",")
}
const signed=F.flatMap(i=>[1,-1].map(s=>({i,s})))
function ends({i,s},kind) {
  const j=mod(i+1), k=mod(i+2)
  if (kind==="V") return s===1?[[i],[-j]]:[[j],[-i]]
  return s===1?[[],[-j,k]]:[[-k,j],[]]
}
for (const a of signed) {
  const [v,w]=ends(a,"V"), [r,t]=ends(a,"F")
  assert.equal(block(...v)===block(...r),a.s===1?a.i===0:a.i===3)
  assert.equal(block(...w)===block(...t),a.s===1?a.i===3:a.i===0)
  for (const b of signed) {
    if (a.i===b.i && a.s===-b.s) continue
    const vv=block(...w,...ends(b,"V")[0])
    const ff=block(...t,...ends(b,"F")[0])
    if (a.i===b.i) {assert(vv); assert(ff)}
    assert.equal(vv===ff,a.s===b.s && b.i===mod(a.i+2*a.s))
  }
}
console.log("Shared word and free-product transition tests verified.")

// D_i^(-1) D_(i+1) = S_i uses one fifth power in the wraparound case.
// Here check the five non-wrapping factorizations with literal D_5.
const D=i=>p("ZUZ",i)+p("Z",i)+p("Y",i)
for (const i of F) eq(inv(D(i))+D(i+1),S(i))
const prod=(k,word)=>F.map(j=>word(k*j%5)).join("")
eq(prod(3,i=>S(2*i)+S(2*i+1)),ad(inv(S(0)),prod(1,i=>p(S(i),2))))

// Columns in V = H_ab, basis A_0,...,A_3. Pair order 01,02,03,12,13,23.
const add=(a,b,k=1)=>a.map((x,j)=>mod(x+k*b[j]))
const scale=(a,k)=>a.map(x=>mod(k*x))
const wedge=(a,b)=>a.flatMap((x,i)=>a.slice(i+1).map((y,j)=>mod(x*b[i+j+1]-y*b[i])))
const e=F.map(i=>F.slice(0,4).map(j=>i===4?4:Number(i===j)))
const sum=vectors=>vectors.reduce((a,b)=>add(a,b))
function area(k) {
  const seq=F.map(i=>e[mod(i*k)])
  return sum(seq.flatMap((a,i)=>seq.slice(i+1).map(b=>wedge(a,b))))
}
const def=k=>scale(add(area(k),area(1),-1),3)
const b=[1,2,3,4], c=[1,1,0,3]
assert.deepEqual(wedge(b,c),add(def(2),def(3),3))
assert.deepEqual(add(def(4),def(2),-1),def(3))
for (const k of [1,2,3,4]) for (const m of [2,3]) {
  const row=scale(add(scale(area(k),m*m),scale(area(1),-m)),3)
  for (const j of F) assert.notDeepEqual(row,scale(def(3),j))
}

// Proposed upper-unitriangular images. This does not establish a map on H.
const mul=([x,y,z],[r,s,t])=>[mod(x+r),mod(y+s),mod(z+t+x*s)]
const power=(a,k)=>Array(mod(k)).fill(a).reduce(mul,[0,0,0])
const marks=F.map(i=>[mod((i+1)**3),mod((i+1)**2-2),0])
marks[4][2]=mod(-marks.reduce(mul)[2])
const image=k=>F.map(i=>marks[mod(i*k)]).reduce(mul)
assert.deepEqual(image(1),[0,0,0])
assert.deepEqual(image(3),[0,0,0])
assert.deepEqual(image(2),[0,0,2])
// One common quotient of the kernel in C5*C5*C5. The two lists have
// the same nontrivial step-two product and satisfy their four known orders.
const O=[0,0,0], U=[1,0,0], C=[0,1,0]
const first=[power(U,-1),U,C,power(C,-1),O]
const second=[U,C,O,O,power(mul(U,C),-1)]
const order=(v,k)=>F.map(i=>v[mod(i*k)]).reduce(mul)
for (const k of [1,4]) assert.deepEqual(order(first,k),O)
for (const k of [1,3]) assert.deepEqual(order(second,k),O)
for (const row of [first,second]) assert.deepEqual(order(row,2),[0,0,4])

// Stronger free-product obstruction. Impose exponent five on the entire
// three-generator group. Use two 6-by-6 unitriangular representations.
function matrices(pattern) {
  const identity=()=>Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>Number(i===j)))
  const times=(x,y)=>x.map(row=>row.map((_,j)=>mod(row.reduce((n,a,i)=>n+a*y[i][j],0))))
  const letters={}
  for (const c of "yzu") {
    const m=identity()
    for (const i of F) m[i][i+1]=Number(pattern[i]===c)
    letters[c]=m
    // Consecutive runs have length at most two, so m^5=1.
    const square=times(m,m)
    letters[flip(c)]=times(square,square)
    assert.deepEqual(times(m,letters[flip(c)]),identity())
  }
  return w=>{
    const g=Array.from(w,c=>letters[c]).reduce(times,identity())
    const top=g[0][5]
    g[0][5]=0
    assert.deepEqual(g,identity())
    return top
  }
}
const reps=["zyzuz","zyuzz"].map(matrices)
const top=w=>reps.map(f=>f(w))
for (const k of [1,4]) assert.deepEqual(top(prod(k,V)),[0,0])
for (const k of [1,3]) assert.deepEqual(top(prod(k,Fmark)),[0,0])
assert.deepEqual(top(prod(2,Fmark)),[1,3])
assert.deepEqual(top(prod(4,Fmark)),[1,4])
assert.deepEqual(top(prod(3,V)),[0,3])
console.log("Full three-generator exponent-five obstruction verified.")
for (const coeffs of [b,c]) console.log("Commutator operand",coeffs.map((n,i)=>power(marks[i],n)).reduce(mul))
console.log("Exterior identities and the prescribed Heisenberg images verified.")


// Extend a class-two detector to a shift on a product of five copies.
// The kernel has exponent five. Every two-letter subgroup and every
// root of length at most three satisfies the exponent law in this model.
{
  const ones=Array(8).fill(0), unit=[ones,0]
  const entries=[[0,1,1],[0,4,2],[1,2,4],[1,4,1],[2,5,1],[4,5,1]]
  const omega=(x,y)=>entries.reduce((s,[i,j,t])=>s+t*(x[i]*y[j]-x[j]*y[i]),0)
  const times=([x,a],[y,b])=>[add(x,y),mod(a+b+3*omega(x,y))]
  const product=(...args)=>args.reduce(times,unit)
  const power=([x,a],k)=>[scale(x,k),mod(a*k)], inverse=g=>power(g,-1)
  function list(start) {
    const m=F.slice(0,4).map(i=>[ones.map((_,j)=>Number(j===i+start)),0])
    return [...m,inverse(product(...m))]
  }
  const v=list(0), f=list(4), r=[unit]
  for (const i of [0,2,4,1,3]) {
    const m=product(inverse(v[i]),r[i],f[i])
    if (i===3) assert.deepEqual(m,unit)
    else r[mod(i+2)]=m
  }
  const c=F.map(i=>product(inverse(r[i]),v[i],r[mod(i+1)]))
  const z=F.map(i=>power(c[mod(i-1)],2))
  const l=F.map(i=>times(r[i],power(z[i],i)))
  const w=F.map(i=>times(inverse(l[mod(i+1)]),l[i]))
  function read(word,j=0) {
    let a=unit,t=j
    for (const ch of word) {
      if (ch==="y") t=mod(t+1)
      if (ch==="Y") t=mod(t-1)
      if (ch==="z") a=times(a,z[t])
      if (ch==="Z") a=times(a,inverse(z[t]))
      if (ch==="u") { t=mod(t-1); a=times(a,w[t]) }
      if (ch==="U") { a=times(a,inverse(w[t])); t=mod(t+1) }
    }
    assert.equal(t,j)
    return a
  }
  function all(word,expected=unit) {
    for (const j of F) assert.deepEqual(read(word,j),expected)
  }
  for (const i of F) {
    assert.deepEqual(read(V(i)),v[i])
    assert.deepEqual(read(Fmark(i)),f[i])
  }
  for (const k of [1,4]) all(prod(k,V))
  for (const k of [1,3]) all(prod(k,Fmark))
  all(prod(2,Fmark),[ones,4])
  for (const [h,g] of [["y","z"],["u","z"],["y","yu"]]) {
    const base=F.map(i=>ad(p(h,i),g))
    for (const k of [1,2,-1,-2]) for (const a of base)
      for (const b of ["",...base]) all(p(a+b+p(h,k),5))
  }
  const letters=["","y","Y","z","Z","u","U"]
  for (const a of letters) for (const b of letters) for (const c of letters)
    all(p(a+b+c,5))
  all(p("Uyzy",5),[ones,2])
  console.log("Shifted model: two-generator laws and length three pass, Uyzy fails with 2.")
}

// In the class-two quotient of N_* add the one relation (zy)^5.
// Eliminate Z4,W4, then compute in the free class-two group of exponent
// five on Z0,...,Z3,W0,...,W3. Digits 1,...,8 below name these generators.
{
  function term(i,k) {
    if (i!==4) return [i+k+1]
    return (k===0?[3,2,1,0]:[0,1,2,3]).map(j=>-(j+k+1))
  }
  function vector(word) {
    let a=[],i=0
    const reverse=t=>t.slice().reverse().map(v=>-v)
    for (const c of word) {
      if (c==="y") i=mod(i+1)
      if (c==="Y") i=mod(i-1)
      if (c==="z") a.push(...term(i,0))
      if (c==="Z") a.push(...reverse(term(i,0)))
      if (c==="u") { i=mod(i-1); a.push(...term(i,4)) }
      if (c==="U") { a.push(...reverse(term(i,4))); i=mod(i+1) }
    }
    assert.equal(i,0)
    let v=Array(8).fill(0),d=Array(28).fill(0)
    for (const x of a) {
      const t=v.map((_,j)=>Math.abs(x)===j+1?Math.sign(x):0)
      d=add(d,wedge(v,t),3)
      v=add(v,t)
    }
    assert(!v.some(Boolean))
    return d
  }
  const rel=sum([
    vector(prod(2,V)),vector(prod(3,Fmark)),scale(vector(prod(4,V)),4),
    scale(vector(p("Yz",5)),2),scale(vector(p("Uyy",5)),2),
    scale(vector(p("Uyzy",5)),3)
  ])
  assert(!rel.some(Boolean))
  console.log("The single length-four relation closes the class-two kernel test.")
}

// Optional finite comparison using the repository's marked HWW table.
if (process.argv[2]==="--hww") {
  const file=resolve(process.argv[3]??".","research/burnside-star/code/Hww.mjs")
  const R=await import(pathToFileURL(file).href)
  const {a,b,product:f,power:q,ad:conj,bracket}=R
  const [y,z,u]=[1,2,3].map(i=>conj(q(a,-i),b))
  const triple=[f([q(z,-1),q(u,-1),q(z,-1)]),q(z,-1),q(y,-1)]
  const d=F.map(i=>f(triple.map(t=>q(t,i))))
  // Lower-central closure of the graph of a proposed substitution.
  // Distinct pivots give a collected basis of the first projection.
  // A nonidentity second entry over identity refutes the proposed map.
  function graph(src,dst) {
    const basis=new Map(), failures=[]
    function insert(x,y) {
      for (let i=1;i<=34;i++) if (x[i]) {
        if (!basis.has(i)) { basis.set(i,[x,y]); return }
        const [v,w]=basis.get(i)
        while (x[i]) { x=f([x,v]); y=f([y,w]) }
      }
      if (y.some(Boolean)) failures.push(y.findIndex(Boolean))
    }
    src.forEach((v,j)=>insert(v,dst[j]))
    for (const [v,w] of basis.values()) for (let j=0;j<src.length;j++)
      insert(bracket(v,src[j]),bracket(w,dst[j]))
    // Close also against every basis entry to certify collection.
    for (const [v,w] of basis.values()) for (const [r,s] of basis.values())
      insert(bracket(v,r),bracket(w,s))
    return [basis.size,failures]
  }
  for (const k of [1,2,3,4]) for (const sign of [1,-1]) {
    const [n,failures]=graph(d,d.map((_,i)=>q(d[mod(k*i)],sign)))
    assert.equal(n,12)
    assert.equal(failures.length,0)
  }
  const [n,failures]=graph(triple,triple.map(t=>q(t,2)))
  assert.equal(n,31)
  assert.equal(Math.min(...failures),28)
  console.log("HWW: all eight maps on H pass. Powering the triple fails at pivot",Math.min(...failures))
}
