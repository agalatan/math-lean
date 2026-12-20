// Adapted from codex-8e3d, agalatan/math-lean, 626fc4e, research/burnside-5/code/shear/pair-width.mjs (Apache 2.0).
// Shlepkin adaptation. Fixed degree 12, input rows, support and quadratic-label tests.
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
const lines=fs.readFileSync('Catalogue.csv','utf8').trim().split(/\r?\n/).slice(1)
const targets=lines.map(r=>{
 const [key,_,w,t,rep,lean]=r.split(',')
 const v=add(evalWord(w+inverse(t)),one,-1)
 assert(!nz(v.slice(0,64)))
 return {raw:v,key,lean:!!lean,v:project(log1(v)),first:31-Math.clz32(v.findIndex(c=>c!==0)),sets:[]}
})
assert.equal(targets.length,89)
assert.equal(indices.length,786)
assert(targets.every(t=>t.first>=6))
const generators=[x,mul(x,y),mul(x,yp[2]),mul(x,yp[3]),mul(x,yp[4]),y]
const row=(a,n)=>log5(a).slice(0,2**(n+1))
const delta=(a,d,n)=>plus(row(mul(a,d),n),row(a,n),-1)
const second=a=>plus(delta(mul(a,D),D,7),delta(a,D,7),-1)
const good=targets.filter(t=>t.first>6)
for(let omit=0;omit<6;omit++){
 const gg=generators.filter((_,k)=>k!==omit)
 const span5=new Span().include(gg.map(g=>row(g,5)))
 const span6=new Span().include(gg.map(g=>delta(g,D,6)))
 const span7=new Span().include(gg.flatMap(g=>[delta(g,letters[1][0],7), delta(g,letters[2][0],7)]))
 assert.equal(span5.rows.size,5)
 assert.equal(span6.rows.size,5)
 const hits=good.filter(t=>!nz(span7.reduce(t.raw.slice(0,256))))
 assert.equal(span7.rows.size,10)
 for(const g of gg)assert(span7.copy().insert(second(g)))
 for(const t of good)t.triple=hits.includes(t)
 assert.deepEqual(good.filter(t=>!t.triple).map(t=>t.key),['1758','1764','1797','1853','1900'])
 for(const t of good.filter(t=>!t.triple)){
   const h=t.raw.slice(0,256)
   for(const g of gg){
    const U=span7.copy().include([second(g)])
    if(g!==generators[1])assert(nz(U.reduce(h)))
    else{
     const B=new Span().include([second(g),delta(g,letters[1][0],7), delta(g,letters[2][0],7)])
     assert(!nz(B.reduce(h)))
    }
   }
 }
}
assert.equal(good.length,50)
const full5=new Span().include(generators.map(g=>row(g,5)))
assert.equal(full5.rows.size,6)
console.log('Degree 5: rank six. Every five-line support has ranks five in degree 6 and ten for the two triple commutators in degree 7.')
console.log('Degree 6 vanishes in',good.length,'rows. Triple-label exceptions:',good.filter(t=>!t.triple).map(t=>t.key).join(','))

// Unrestricted and shared prefix samples.
{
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
}

// Refine the five degree-seven exceptions and the two degree-six residuals.
{
const Tkeys=[1758,1764,1797,1853,1900]
const raw=targets.filter(t=>Tkeys.includes(+t.key))
const D1=letters[1][0],D2=letters[2][0]
const ell=(a,b,c)=>project(log5(product(generators[1],...Array(a).fill(D),...Array(b).fill(D1),...Array(c).fill(D2))))
const vectors=[];const working=new Span()
for(let i=0;i<6;i++){
 for(const r of columns(generators[i],1,0,2))working.insert(r)
}
working.include(columns(D,2))
const sh=indices.findIndex(k=>k>=512)
const key=v=>Buffer.from(v).toString('base64')
const beta=[]
for(let a=0;a<5;a++){
 const row=[]
 for(let b=0;b<5;b++)for(let c=0;c<5;c++)row.push(working.reduce(ell(a,b,c)))
 beta.push(row)
}
const mult=(v,l)=>v.map(x=>x*l%5)
for(const t of raw){t.orig=t.v;t.v=working.reduce(t.v)}
const solutions=[]
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)for(let l=1;l<5;l++)for(let m=1;m<5;m++){
 let n=(10-l-m)%5
 if(n===0||(l*i+m*j+n*k)%5)continue
 const A=beta[i].map(v=>mult(v,l)),B=beta[j].map(v=>mult(v,m)),C=beta[k].map(v=>mult(v,n))
 const table=new Map(C.map((v,idx)=>[key(v),idx]))
 assert.equal(table.size,25)
 for(let a=0;a<25;a++)for(let b=0;b<25;b++){
  let u=plus(A[a],B[b])
  for(const t of raw){
   const v=plus(t.v,u,-1)
   const c=table.get(key(v));if(c===undefined)continue
   const e=plus(v,C[c],-1)
   solutions.push({key:t.key,e,orig:t.orig,weight:[l,m,n],marks:[i,j,k],abc:[a,b,c]})
  }
 }
}
console.log('solutions',solutions.length)
console.log(solutions.reduce((A,s)=>(A[s.key]=(A[s.key]||0)+1,A),{}))
assert.deepEqual(solutions.map(s=>s.key).sort(),['1853','1900'])
const sets=[...generators.flatMap(g=>[0,1,2,3,4].map(t=>columns(product(g,...Array(t).fill(D)),1,1,2)))]
for(const s of solutions){
 let act=new Span().include(columns(D,2)),v=s.orig
 for(let j=0;j<3;j++){
  const a=s.marks[j],b=s.abc[j]/5|0,c=s.abc[j]%5
  const p=product(generators[1],...Array(a).fill(D),...Array(b).fill(D1),...Array(c).fill(D2))
  act.include(columns(p,1,3,2))
  v=plus(v,project(log5(p)),-s.weight[j])
 }
 sets.push([v],Array.from(act.rows.values()))
}
// Rows 250, 251. Split a pair if necessary, so the two alpha labels
// have multiplicities 2 and 1. Quotient out changes after degree three.
for(const id of ['250','251']){
 const target=targets.find(t=>t.key===id).v, reduced=working.reduce(target)
 // Enlarge a single span to hold all surviving residual differences
 // and every allowed tail. Nonmembership then rules out the whole union.
 const act=new Span().include(columns(D,2)),seen=new Set()
 let origin,count=0
 for(const u of [0,4])for(let l=1;l<5;l++){
   const m=u===0?1:4,n=(10-l-m)%5
   if(!n)continue
   const C=beta[4-u].map(v=>mult(v,n)),table=new Map(C.map((v,i)=>[key(v),i]))
   assert.equal(table.size,25)
   for(let a=0;a<25;a++)for(let b=0;b<25;b++){
     const v=plus(plus(reduced,beta[4-u][a],-l),beta[u][b],-m)
     const c=table.get(key(v))
     if(c===undefined)continue
     count++
     let r=target
     for(const [alpha,j,h] of [[4-u,a,l],[u,b,m],[4-u,c,n]]){
       const g=product(generators[1],...Array(alpha).fill(D),...Array(j/5|0).fill(D1),...Array(j%5).fill(D2))
       r=plus(r,project(log5(g)),-h)
       if(!seen.has(25*alpha+j)){
         act.include(columns(g,1,3,2))
         seen.add(25*alpha+j)
       }
     }
     if(!origin)origin=r
     act.insert(plus(r,origin,-1))
   }
 }
 console.log("Row",id,"weighted line-1 triples after projection:",count)
 assert.equal(count,30)
 assert.equal(act.rows.size,179)
 sets.push([origin],Array.from(act.rows.values()))
}
const fields=sets
const headers=[indices.length, fields.length,...fields.map(rows=>rows.length),0,0]
const f=fs.openSync('triples.bin','w')
fs.writeSync(f,Buffer.from(new Uint32Array(headers).buffer))
for(const row of fields.flat())fs.writeSync(f,row)
fs.closeSync(f)
console.log('Sample width',indices.length,'counts',fields.map(q=>q.length))
}
