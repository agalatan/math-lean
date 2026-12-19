// Burnside-Shift/Barrier.mjs
// Exact calculations in the free Lie algebra on five generators through class four.
// Inputs are the companion edge labels and the short integer equations.
import {readFileSync} from "node:fs"
import assert from "node:assert/strict"
import {alphabet, lab, weight, inv, inverse, norm, U} from "./Index25.mjs"
const seed=JSON.parse(readFileSync(new URL("./seed.json",import.meta.url)))
const five=[0,1,2,3,4], n=781, start=[0,1,6,31,156,781]
const vec=()=>new Uint8Array(n)
const basis=i=>{const x=vec(); x[i]=1; return x}
const lead=x=>x.findIndex(Boolean)
const times=(x,m)=>x.map(c=>c*m%5)
const plus=(x,m,y)=>x.map((c,i)=>(c+m*y[i])%5)
const same=(x,y)=>assert.deepEqual(x,y)
const depth=Array.from({length:n},(_,i)=>start.findLastIndex(j=>j<=i))

// Tensor word i, with one letter j=1..5 appended, has index 5*i+j.
// Products in the augmentation ideal discard all tensors of degree at least five.
function mul(x,y){
  const z=vec()
  for(let i=1;i<156;i++) if(x[i]){
    const end=start[5-depth[i]]
    for(let j=1;j<end;j++) if(y[j]){
      const k=i*5**depth[j]+j
      z[k]=(z[k]+x[i]*y[j])%5
    }
  }
  return z
}
const bracket=(x,y)=>plus(mul(x,y),4,mul(y,x))
const unitProduct=(x,y)=>plus(plus(x,1,y),1,mul(x,y))  // store only the augmentation part
const series=(x,a,b,c)=>{
  const x2=mul(x,x), x3=mul(x2,x)
  return plus(plus(plus(x,a,x2),b,x3),c,mul(x3,x))
}
const exp=x=>series(x,3,1,4)         // exp(x)-1
const log=x=>series(x,2,2,1)         // log(1+x)
const letter=five.map(i=>basis(i+1))

// Evaluate long words by appending one exponential at a time.
function word(w){
  const x=basis(0)
  for(const c of w){
    const j=alphabet.indexOf(c)%5+1
    const a=alphabet.indexOf(c)<5 ? [1,1,3,1,4] : [1,4,3,4,4]
    for(let i=155;i>=0;i--) if(x[i]){
      for(let k=i,h=1;(k=5*k+j)<n;h++) x[k]=(x[k]+x[i]*a[h])%5
    }
  }
  x[0]=0
  return x
}

class Space{
  constructor(){this.p=[]}
  rank(){return this.p.filter(Boolean).length}
  ranks(){return start.slice(1,5).map((lo,i)=>this.p.slice(lo,start[i+2]).filter(Boolean).length)}
  reduce(w){
    const x=w.slice()
    for(let i=1;i<n;i++)if(x[i]&&this.p[i]){
      const c=5-x[i],b=this.p[i]
      for(let j=i;j<n;j++)x[j]=(x[j]+c*b[j])%5
    }
    return x
  }
  contains(w){return lead(this.reduce(w))<0}
  add(w){
    const v=this.reduce(w),i=lead(v)
    if(i<0)return false
    this.p[i]=times(v,[0,1,3,2,4][v[i]])
    return true
  }
  ideal(w){
    if(!this.add(w))return
    const h=lead(w)
    if(h>=156)return
    for(const a of letter)this.ideal(bracket(w,a))
  }
  check(){
    for(const v of this.p.filter(Boolean))if(lead(v)<156)
      for(const a of letter)assert(this.contains(bracket(v,a)))
  }
}
const free=new Space()
for(const x of letter)free.ideal(x)
same(free.ranks(),[5,10,40,150])
free.check()

// Assign the 25 edge values using the labels. Check all the actual short
// relations on these edge values. The numbered marker values are 26..30.
const g=[null]
for(const i of five)for(const c of alphabet.slice(0,5))g.push(word(lab(i,c)))
for(const c of alphabet.slice(0,5))g.push(word(c))
for(let i=1;i<=30;i++){
  const v=log(g[i])
  assert(free.contains(v))
  same(exp(v),g[i])
  g[-i]=exp(times(v,4))
  same(unitProduct(g[i],g[-i]),vec())
}
for(const t of seed.tree)same(g[t],vec())
const indexed=list=>list.reduce((v,i)=>unitProduct(v,g[i]),vec())
function path(i,w){
  const s=i,z=[]
  for(const c of w){
    const j=alphabet.indexOf(c),k=(i+weight(c)+5)%5
    z.push(j<5?5*i+j+1:-(5*k+j-4))
    i=k
  }
  assert.equal(i,s)
  return z.filter(h=>!seed.tree.includes(Math.abs(h)))
}
const families=[['A',4],['A',3],['A',2],['A',1],['AA',4],['AA',2],
 ['AB',0],['Ac',1],['d',0],['aD',2],['ac',1],['aC',1],['ad',2]]
same(seed.markers,U.map((w,i)=>[...path(0,w),-26-i]))
same(seed.rows,families.flatMap(([a,k])=>five.map(i=>{
  const w=norm(a,k)
  return {i,w,word:path(i,w)}
})))
const rel=[...seed.markers,...seed.rows.map(r=>r.word)].map(ls=>log(indexed(ls)))
const I=new Space()
for(const v of rel){assert(free.contains(v));I.ideal(v)}
I.check()
for(const v of rel)assert(I.contains(v))
same(I.ranks(),[0,5,30,134])
console.log('Free and ideal ranks by leading degree',free.ranks(),I.ranks())

const comm=(a,b)=>inverse(a)+inverse(b)+a+b
const r=comm('c','d'), m='Cd', z=comm(r,'c'), zd=comm(r,'d'), Z=comm('Cd','De')
const val=w=>I.reduce(log(word(w)))
const cz=val(z)
assert(lead(cz)>=156)
same(cz,val(zd))
for(const w of [comm(m,r),...Array.from('abcde',c=>comm(z,c))])same(val(w),vec())
const V=new Space()
for(const w of ['c',m,r,z])assert(V.add(val(w)))
same(V.ranks(),[2,0,1,1])
console.log('Independent c,m,r,z. First tensor indices for the triple and the 50-letter target',lead(cz),lead(val(Z)))
const tripleLoop=norm('aB',3)
for(const i of five)same(I.reduce(log(indexed(path(i,tripleLoop)))),times(cz,3))
console.log('All five translates of',tripleLoop,'have value z^3.')

// A monomial 5-dimensional representation of V. A pair [s,a] sends e_j
// to zeta^a[j] e_(j+s). Check group relations and the two invariant lines.
const mmul=([s,a],[t,b])=>[(s+t)%5,five.map(j=>(b[j]+a[(j+t)%5])%5)]
const one=[0,five.map(()=>0)]
const power=(a,n)=>Array.from({length:n}).reduce(x=>mmul(x,a),one)
const commM=(a,b)=>mmul(mmul(power(a,4),power(b,4)),mmul(a,b))
const C=[1,one[1]],M=[0,five.map(j=>(3*j*j+3*j)%5)],D=mmul(C,M)
const R=commM(C,D),T=commM(R,C)
same(commM(M,C),power(R,4))
same(commM(M,R),one)
same(commM(R,D),T)
same(T,[0,five.map(()=>4)])
for(const a of [C,D,M,R,T])same(power(a,5),one)
const phase=five.map(j=>(j**3-j)%5)
for(const j of five)assert.equal(phase[(j+1)%5],(phase[j]+M[1][j])%5)
same(phase.slice().sort(),[0,0,0,1,4])
assert(5*(7*179)**2>(2*625+5*179)**2)

// Test every freely reduced nonempty row input of length one or two,
// with all five steps (including zero) and all five starting residues.
const cols=[], H=new Space(), labels=[]
const inps=[...alphabet,...[...alphabet].flatMap(a=>[...alphabet].filter(b=>b!==inv(a)).map(b=>a+b))]
for(const a of inps)for(const k of five){
  const w=norm(a,k)
  labels.push([a,k])
  for(const i of five){
    const v=I.reduce(log(indexed(path(i,w))))
    cols.push(v);H.add(v)
  }
}
assert.equal(cols.length,2500)
console.log('Span of all extra loops modulo the seed',H.ranks())
assert(H.contains(cz)&&H.contains(val(Z)))
// Additional ideal in the class-four quotient.
const J=new Space()
for(const v of I.p.filter(Boolean))J.add(v)
for(const v of H.p.filter(Boolean))J.ideal(v)
J.check()
assert.equal(J.rank(),174)
console.log('Full rank',J.rank(), 'over all 2500 loops. Both triples and the 50-letter target vanish.')
const K=new Space()
for(const v of H.p.filter(Boolean))for(const x of letter)K.add(I.reduce(bracket(v,x)))
console.log('Action rank on extra span',K.rank())
const p=H.p.flatMap((v,i)=>[i])
function coordinates(v){
  const w=v.slice()
  const a=p.map(i=>{
    const c=w[i],u=H.p[i]
    for(let j=i;j<n;j++)w[j]=(w[j]+(5-c)*u[j])%5
    return c
  })
  same(w,vec())
  return a
}
const cs=cols.map(coordinates),kb=K.p.filter(Boolean).map(coordinates),zz=coordinates(cz)
same(p,[42,210,247,272,279])
same(zz,[0,0,0,0,2])
assert.equal(K.rank(),1)
assert.equal(K.p.filter(Boolean).length,kb.length)
let best=1e6,nbest=1e6,opts=[],tested=0
for(let q=0;q<5**p.length;q++){
  const a=p.map((_,j)=>Math.floor(q/5**j)%5)
  const ev=w=>w.reduce((s,v,j)=>s+v*a[j],0)%5
  if(ev(zz)!==1)continue
  tested++
  const support=cs.map(v=>(v[0]*a[0]+v[1]*a[1]+v[2]*a[2]+v[3]*a[3]+v[4]*a[4])%5),n=support.filter(Boolean).length
  const bad=labels.filter((_,i)=>support.slice(5*i,5*i+5).some(Boolean))
  if(n<nbest)nbest=n
  if(bad.length<best){best=bad.length;opts=[]}
  if(bad.length===best)opts.push([a,n,bad])
}
console.log('Extra pivots',p,'z',zz,'minimum failed families',best,'minimum failed loops',nbest,'minimizers',opts.length)
same([tested,best,nbest,opts.length],[625,100,500,1])
const [alpha,badCount,failed]=opts[0]
same(alpha,[1,0,3,1,3])
assert.equal(badCount,500)
assert(failed.every(([w,k])=>w.length===2&&k!==0))
assert(kb.every(w=>w.reduce((s,v,j)=>s+v*alpha[j],0)%5===0))
const Iplus=new Space()
for(const x of I.p.filter(Boolean))Iplus.add(x)
for(const v of cols){
  const co=coordinates(v)
  if(co.reduce((s,x,j)=>s+x*alpha[j],0)%5===0)Iplus.add(v)
}
Iplus.check()
assert.equal(Iplus.rank(),173)
assert(!Iplus.contains(cz))
assert.equal(cols.filter(v=>Iplus.contains(v)).length,2000)
console.log('Extremizing functional',alpha,'enlarged ideal rank',Iplus.rank())
console.log('Failed families with first letter a or A',failed.filter(([w])=>w[0].toLowerCase()==='a'))

// Exact spectrum check. For each phase polynomial a*j^3+b*j^2+c*j,
// the key (A,B) represents twice the squared modulus of its character
// sum as A+B*sqrt(5). Use the multiplicities of the five differences.
const freq=new Map()
for(const a of five)for(const b of five)for(const c of five){
  const h=five.map(j=>(a*j**3+b*j**2+c*j)%5), counts=five.map(()=>0)
  for(const s of h)for(const t of h)counts[(5+s-t)%5]++
  same([counts[1],counts[2]],[counts[4],counts[3]])
  const k=[2*counts[0]-counts[1]-counts[2],counts[1]-counts[2]].join(',')
  freq.set(k,(freq.get(k)||0)+1)
}
same(Object.fromEntries(freq),{'50,0':1,'0,0':24,'10,0':60,'15,-5':20,'15,5':20})
console.log('Cubic phase sums',Object.fromEntries(freq))
console.log('All checks passed.')
