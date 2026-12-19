// codex-8e3d, #115. Linear constraints on a central lift with x^5=t.
// The commutator table of R uses indices 1..34. Index 0 is t.
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {createHash} from "node:crypto"

const file=new URL("../../../burnside-pentagon/hww.json",import.meta.url)
const data=readFileSync(file)
assert.equal(createHash("sha256").update(data).digest("hex"),
  "10648ff923fe8d017e90ab99468d390318b0231e40f72b43785e2760d1befd3d")
const n=35, dim=n*(n+1)/2
const id=(j,i)=>j*(j+1)/2+i
const h=Array.from({length:n},()=>Array.from({length:n},()=>[]))
const singleton=[]
for(const [[j,i],w] of JSON.parse(data)) {
  assert.ok(1<=i && i<j && j<n && w.length && w.every(k=>k>j && k<n))
  assert.equal(h[j][i].length,0)
  h[j][i]=w
  if(w.length===1)singleton.push([j,i,w[0]])
}
assert.deepEqual(singleton.map(r=>r[2]).sort((a,b)=>a-b),
                 Array.from({length:32},(_,i)=>i+3))

// Translation coordinates on 1,pi,pi^2,pi^3, followed by the
// rotation exponent. pi=zeta-1 and (pi^6)=(5 pi^2).
const mod=(a,m=5)=>(a%m+m)%m
function normal([a,b,c,d,e]) {
  return [mod(a,25),mod(b,25),mod(c),mod(d),mod(e)]
}
function rotate([a,b,c,d,e]) {
  return normal([a-5*d,a+b-10*d,b+c-10*d,c-4*d,e])
}
function mul(v,w) {
  for(let i=0;i<v[4];i++)w=rotate(w)
  return normal(v.map((k,i)=>k+w[i]))
}
const one=[0,0,0,0,0], x=[1,0,0,0,0], y=[0,0,0,0,1]
const product=(...vs)=>vs.reduce(mul,one)
const power=(v,k)=>product(...Array(k).fill(v))
const inv=v=>power(v,24)
const by=(v,w)=>product(inv(w),v,w)
const cm=(v,w)=>mul(inv(v),by(v,w))
const t=power(x,5), z=power(cm(x,y),5)
assert.deepEqual(t,[5,0,0,0,0])
assert.deepEqual(z,[0,20,0,0,0])
const q=y, p=by(q,by(q,x))
const W1=cm(cm(cm(p,inv(q)),q),p)
const W2=cm(product(p,q,p),product(inv(q),p,inv(q)))
assert.deepEqual(W1,z)
assert.deepEqual(W2,power(z,2))
console.log("In the affine quotient at level six, W1=z, W2=z^2.")

// Determine the changes to the HWW commutators one level down.
const images=[t,x,y]
for(const [j,i,k] of singleton.slice().sort((a,b)=>a[2]-b[2])) {
  assert.equal(images.length,k)
  images.push(cm(images[j],images[i]))
}
function central([a,b,c,d,e]) {
  assert.deepEqual([a%5,b%5,c,d,e],one)
  return a/5
}
const corrections=[]
for(let j=0;j<n;j++) {
  const v=images[j]
  assert.equal(central(power(v,5)),Number(j===1))
  for(let i=0;i<j;i++) {
    const diff=mul(cm(v,images[i]),inv(product(...h[j][i].map(k=>images[k]))))
    const e=central(diff)
    if(e)corrections.push([j,i,e])
    for(let b=0;b<e;b++)h[j][i].push(0)
  }
}
assert.deepEqual(corrections,[[8,2,1]])
console.log("At level five append t only to [g8,g2].")

// Count central errors of all swaps and fifth powers. In the chosen
// order t occurs first, so a carry from x^5 does not cross the suffix.
function collect(word,initial=[]) {
  const base=new Uint8Array(n), tail=new Uint8Array(dim)
  function add(j,i,m=1) {
    const k=id(j,i)
    tail[k]=(tail[k]+m)%5
  }
  function insert(i) {
    let first=n
    for(let j=i+1;j<n;j++)if(base[j]) {
      add(j,i,base[j])
      if(h[j][i].length && first===n)first=j
    }
    if(++base[i]===5) {
      base[i]=0
      add(i,i)
      if(i===1 && ++base[0]===5) {
        base[0]=0
        add(0,0)
      }
    }
    if(first===n)return
    const saved=base.slice(first)
    base.fill(0,first)
    for(let j=first;j<n;j++)for(let m=0;m<saved[j-first];m++) {
      insert(j)
      for(const k of h[j][i])insert(k)
    }
  }
  for(const [j,i] of initial)add(j,i)
  for(const i of word)insert(i)
  return [base,tail]
}

const pivots=new Map()
function admit(v) {
  const w=v.slice()
  for(let i=0;i<dim;i++)if(w[i]) {
    const r=pivots.get(i)
    if(!r) {
      const c=[0,1,3,2,4][w[i]]
      for(let j=i;j<dim;j++)w[j]=w[j]*c%5
      pivots.set(i,w)
      return true
    }
    const c=5-w[i]
    for(let j=i;j<dim;j++)w[j]=(w[j]+c*r[j])%5
  }
  return false
}
function zero(j,i) {
  const v=new Uint8Array(dim)
  v[id(j,i)]=1
  assert.ok(admit(v))
}
zero(1,1)
for(const [j,i] of singleton)zero(j,i)

let overlaps=0
function compare([a,v],[b,w]) {
  assert.deepEqual(a,b)
  admit(v.map((k,i)=>(k+5-w[i])%5))
  overlaps++
}
const carry=i=>i===1?[0]:[]
for(let i=0;i<n;i++) {
  compare(collect([...carry(i),i],[[i,i]]),collect([i,...carry(i)],[[i,i]]))
  for(let j=i+1;j<n;j++) {
    compare(collect([j,...carry(i)],[[i,i]]),
            collect([i,j,...h[j][i],i,i,i,i],[[j,i]]))
    compare(collect([...carry(j),i],[[j,j]]),
            collect([j,j,j,j,i,j,...h[j][i]],[[j,i]]))
    for(let k=j+1;k<n;k++) {
      compare(collect([j,k,...h[k][j],i],[[k,j]]),
              collect([k,i,j,...h[j][i]],[[j,i]]))
    }
  }
}
assert.equal(overlaps,7770)
assert.equal(pivots.size,597)
console.log("overlaps",overlaps,"rank",pivots.size)
const five=w=>Array(5).fill(w).flat()
function law(w) {
  const [base,tail]=collect(five(w))
  assert.ok(!base.some(Boolean))
  return admit(tail)
}
// The inverse spellings below need only be correct in H. Changing a
// lift by a central element of order dividing five preserves its fifth.
const roots="Y Xy XY Xyy XXy XXY XYY XXyy XXYY XYxY XyXyy XXyxy XXYXY XYxyy XYxYY XYXyy XYYxy XYYxY XXyxyy XXyxYY XXyyxy XXyyxY XXyyXy XXyyXY XXyXYY XXYxYY XXYXYY XYxyXy XYXyxY XXyxyxY XXyxyXy XYxyyXy".split(" ")
const pos={x:[1],y:[2],X:[0,0,0,0,1,1,1,1],Y:[2,2,2,2]}
assert.equal(roots.length,32)
for(const w of roots) {
  assert.notEqual((w.split("y").length-w.split("Y").length)%5,0)
  assert.ok(law([...w].flatMap(c=>pos[c])))
}
console.log("augmented",pivots.size)
assert.equal(pivots.size,629)
assert.ok(law([3])) // [y,x]^5
assert.equal(pivots.size,dim)
console.log("With the commutator power:",pivots.size,"of",dim)
