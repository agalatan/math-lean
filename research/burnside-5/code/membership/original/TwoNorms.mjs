// Burnside-Membership/TwoNorms.mjs
// A class-five quotient test via truncated noncommutative tensors.
// Inputs are the companion edge labels and the short integer equations.
import {readFileSync} from "node:fs"
import assert from "node:assert/strict"
import {alphabet, lab, weight, inv, inverse, norm, U} from "./Index25.mjs"
const seed=JSON.parse(readFileSync(new URL("./seed.json",import.meta.url)))
const five=[0,1,2,3,4], n=3906, start=[0,1,6,31,156,781,3906]
const vec=()=>new Uint8Array(n)
const basis=i=>{const x=vec(); x[i]=1; return x}
const lead=x=>x.findIndex(Boolean)
const times=(x,m)=>x.map(c=>c*m%5)
const plus=(x,m,y)=>x.map((c,i)=>(c+m*y[i])%5)
const same=(x,y)=>assert.deepEqual(x,y)
const depth=Array.from({length:n},(_,i)=>start.findLastIndex(j=>j<=i))

// Tensor word i, with one letter j=1..5 appended, has index 5*i+j.
// Products in the augmentation ideal discard all tensors of degree at least six.
function mul(x,y){
  const z=vec()
  for(let i=1;i<781;i++) if(x[i]){
    const end=start[6-depth[i]]
    for(let j=1;j<end;j++) if(y[j]){
      const k=i*5**depth[j]+j
      z[k]=(z[k]+x[i]*y[j])%5
    }
  }
  return z
}
const bracket=(x,y)=>plus(mul(x,y),4,mul(y,x))
const unitProduct=(x,y)=>plus(plus(x,1,y),1,mul(x,y))  // store only the augmentation part
const letter=five.map(i=>basis(i+1))

// Evaluate long words by appending one exponential at a time.
function word(w){
  const x=basis(0)
  for(const c of w){
    const j=alphabet.indexOf(c)%5+1
    const a=alphabet.indexOf(c)<5 ? [1,1,3,1,4] : [1,4,3,4,4]
    for(let i=780;i>=0;i--) if(x[i]){
      for(let k=i,h=1;(k=5*k+j)<n&&h<=4;h++) x[k]=(x[k]+x[i]*a[h])%5
    }
  }
  x[0]=0
  return x
}

class Space{
  constructor(){this.p=[];this.nz=[]}
  rank(){return this.p.filter(Boolean).length}
  ranks(){return start.slice(1,6).map((lo,i)=>this.p.slice(lo,start[i+2]).filter(Boolean).length)}
  reduce(w){
    const x=w.slice()
    for(let i=1;i<n;i++)if(x[i]&&this.p[i]){
      const c=5-x[i],b=this.p[i]
      for(const j of this.nz[i])x[j]=(x[j]+c*b[j])%5
    }
    return x
  }
  contains(w){return lead(this.reduce(w))<0}
  add(w){
    const v=this.reduce(w),i=lead(v)
    if(i<0)return false
    this.p[i]=times(v,[0,1,3,2,4][v[i]])
    const nz=this.nz[i]=[]
    for(let j=i;j<n;j++)if(v[j])nz.push(j)
    return true
  }
  ideal(w){
    if(!this.add(w))return
    const h=lead(w)
    if(h>=781)return
    for(const a of letter)this.ideal(bracket(w,a))
  }
  check(){
    for(const v of this.p.filter(Boolean))if(lead(v)<781)
      for(const a of letter)assert(this.contains(bracket(v,a)))
  }
}
const x5=Object.create(null)
for(let i=781;i<n;i++){
 let k=i, row=[]
 while(k>0){row.push((k-1)%5); k=Math.floor((k-1)/5)}
 const key=row.sort().join("")
 if(!(key in x5)) x5[key]=vec()
 x5[key][i]=1
}
const powers=Object.values(x5)
assert.equal(powers.length,126)
const free=new Space()
for(const x of letter)free.ideal(x)
same(free.ranks(),[5,10,40,150,624])
for(const w of powers)free.add(w)
same(free.ranks(),[5,10,40,150,629])
console.log('Augmented free ranks',free.ranks())
free.check()

// Assign the 25 edge values using the labels. Check all the actual short
// relations on these edge values. The numbered marker values are 26..30.
const g=[null]
for(const i of five)for(const c of alphabet.slice(0,5))g.push(word(lab(i,c)))
for(const c of alphabet.slice(0,5))g.push(word(c))
for(let i=1;i<=30;i++){
  g[-i]=word(inverse(i<=25?lab(Math.floor((i-1)/5),alphabet[(i-1)%5]):alphabet[i-26]))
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
// Apply log only to units with zero linear term. In that case the
// exponential and logarithm are inverse through degree five.
function logClosed(u){
  assert(lead(u)<0||lead(u)>=6)
  const v=plus(u,2,mul(u,u))
  assert(free.contains(v))
  same(plus(v,3,mul(v,v)),u)
  return v
}
const rel=[...seed.markers,...seed.rows.map(r=>r.word)].map(ls=>logClosed(indexed(ls)))
const I=new Space(); for(const w of powers)I.add(w)
for(const v of rel)I.ideal(v)
I.check()
for(const v of rel)assert(I.contains(v))

same(I.ranks(),[0,5,30,134,617])
console.log('Seed ranks',I.ranks())

const comm=(a,b)=>inverse(a)+inverse(b)+a+b
const r=comm('c','d'), m='Cd', z=comm(r,'c'), zd=comm(r,'d'), Z=comm('Cd','De')
const val=w=>I.reduce(logClosed(word(w)))



// Six extra loops generate the same ideal as all 2500 in this quotient.
const loop=(w,k,i)=>logClosed(indexed(path(i,norm(w,k))))
for(const [w,k] of [['b',0],['c',0],['aa',2],['aa',4],['aB',0],['aC',0]])I.ideal(loop(w,k,0))
I.check()
same(I.ranks(),[0,5,31,138,620])
const inps=[...alphabet,...[...alphabet].flatMap(a=>[...alphabet].filter(b=>b!==inv(a)).map(b=>a+b))]
const seen=new Set()
let count=0
for(const w of inps)for(const k of five)for(const i of five){
  count++
  const ls=path(i,norm(w,k)), key=ls.join(',')
  if(seen.has(key))continue
  for(const a of [ls,ls.slice().reverse().map(v=>-v)])for(let h=0;h<a.length;h++)
    seen.add([...a.slice(h),...a.slice(0,h)].join(','))
  const u=indexed(ls)
  assert(!u.slice(1,6).some(Boolean))
  assert(I.contains(plus(u,2,mul(u,u))))
}
same(count,2500)
console.log(count,'loops. Ideal ranks',I.ranks())
const sw=(w,i)=>[...w].map(c=>{const j=alphabet.indexOf(c);return alphabet[(j+i)%5+(j<5?0:5)]}).join('')
const pathMarker=w=>path(0,w).map(x=>x>0?lab(Math.floor((x-1)/5),alphabet[(x-1)%5]):inverse(lab(Math.floor((-x-1)/5),alphabet[(-x-1)%5]))).join('')
// The rows p, q are Ab, BaBc. Negative powers in the witness are
// represented using p^5=1 and its shifts, all imposed among the 2500.
const qi=five.flatMap(i=>five.map(j=>pathMarker(sw('Ba'.repeat(j)+'BaBc'+'Ab'.repeat(j),i))))
const alt='bbaababABBAABBaaBaBAbbAA'
let row='',xsum=0
for(const s of alt){
  if(s==='b'||s==='B')row+='A'
  const k=s===s.toLowerCase()?1:4
  row=sw(row,k); xsum=(xsum+k)%5
  if(s==='b'||s==='B')row+='a'
}
same(xsum,0)
const altMarker=pathMarker(row)

const witness=comm(qi[0].repeat(2)+qi[9],qi[23])
const w='DcdC',T='bDcdCB',tests=[w,T,witness,inverse(w)+T,inverse(witness)+T,comm(w,'Ada')]

// Use direct products for group words throughout. The polynomials
// defining qiL are needed only through degree three for conjugation
// on J^2. The 25 generators have three independent linear images.
const qvals=qi.map(word),qinv=qi.map(v=>word(inverse(v)))
const qiL=qvals.map(x=>plus(plus(x,2,mul(x,x)),2,mul(mul(x,x),x)))
const lin=new Space(), starts=[], gens=[], reduced=[]
for(let i=0;i<25;i++){
 const y=qvals[i].slice();y.fill(0,6)
 if(lin.add(y))starts.push(i)
}
console.log("linear",starts)
same(starts,[0,1,5])
for(let i=0;i<25;i++){
 if(starts.includes(i))continue
 for(let j=0;j<5**starts.length;j++){
  const co=starts.map((s,k)=>Math.floor(j/5**k)%5)
  if(five.every(m=>(qvals[i][m+1]+co.reduce((a,b,k)=>a+b*qvals[starts[k]][m+1],0))%5===0)){
     let u=qvals[i]
     for(let k=0;k<co.length;k++)for(let h=0;h<co[k];h++)u=unitProduct(u,qvals[starts[k]])
     reduced.push(logClosed(u));break
  }
 }
}
same(reduced.length+starts.length,25)
for(const i of starts)for(const j of starts)if(j<i)gens.push(logClosed([qinv[i],qinv[j],qvals[i],qvals[j]].reduce(unitProduct)))
tests.push(inverse(altMarker)+T)
const values=tests.map(v=>logClosed(word(v)))
function subgroup(){
 const H=new Space()
 for(const x of I.p.filter(Boolean))H.add(x)
 function include(v){
   v=H.reduce(v)
   if(!H.add(v)||lead(v)>=781)return
   for(const a of qiL)include(bracket(v,a))
 }
 for(const v of [...reduced,...gens])include(v)
 for(const x of H.p.filter(Boolean))if(lead(x)<781)for(const l of qiL)assert(H.contains(bracket(x,l)))
 return H
}

const H=subgroup()
same(H.ranks(),[0,7,35,140,622])
const Hres=values.map(x=>lead(H.reduce(x))), Ires=values.map(x=>lead(I.reduce(x)))
console.log("Subgroup ranks, leading tensors in the model and modulo the subgroup")
console.log(H.ranks(),Ires,Hres)
const xPath=path(0,norm('adB',3)),yPath=path(1,norm('abD',4))
const invert=w=>w.slice().reverse().map(v=>-v)
const correction=[...xPath,-26,...invert(yPath),26]
const groupDifference=logClosed(indexed([...correction,...correction]))
same(I.reduce(groupDifference),I.reduce(values[4]))
console.log('First and second paths',xPath.join(','),yPath.join(','))
console.log('Verified witness correction by direct multiplication.')
same(Ires,[49,49,49,859,53,1304,53])
same(Hres,[-1,1305,-1,1305,1305,-1,1305])
const cz=I.reduce(logClosed(word(z)))
same(I.reduce(logClosed(word(inverse(altMarker)+witness))),times(cz,3))
same(I.reduce(values[5]),times(cz,4))
console.log('Verified alternate^-1 times witness equals z^3, and [w,d^y] equals z^-1.')
const expanded=new Space()
for(const x of I.p.filter(Boolean))expanded.add(x)
for(const v of [xPath,yPath])expanded.ideal(logClosed(indexed(v)))
expanded.check()
same(expanded.ranks(),[0,5,33,139,622])
same(values.map(v=>lead(expanded.reduce(v))),[49,49,49,1305,-1,-1,-1])
console.log('Both witnesses equal T after the two loops, but w remains different.')

// All x shifts and Y starts together represent arbitrary ambient
// conjugations of a root, modulo conjugation inside the subgroup.
// Every extra loop below starts in degree >=3 modulo I. Thus the
// normal closure is additive and uses up to two brackets with letters.
const orbitTable=new Map(),target=H.reduce(values[1])
function constraints(ls){
  const key=ls.join(',')
  if(orbitTable.has(key))return orbitTable.get(key)
  const reduced=I.reduce(logClosed(indexed(ls)))
  const out=[]
  if(lead(reduced)>=0){
    assert(lead(reduced)>=31)
    out.push(H.reduce(reduced))
    for(const a of letter){
      const t=I.reduce(bracket(reduced,a))
      if(lead(t)<0)continue
      out.push(H.reduce(t))
      if(lead(t)<781)for(const b of letter)out.push(H.reduce(bracket(t,b)))
    }
  }
  for(const s of [ls,invert(ls)])for(let h=0;h<s.length;h++)
    orbitTable.set([...s.slice(h),...s.slice(0,h)].join(','),out)
  return out
}
let roots=0,loops=0
const histogram={}, short=new Space()
const degree=c=>alphabet.indexOf(c)%5, cost=i=>[0,1,2,2,1][(i+10)%5]
for(const a of 'aA')for(const b of alphabet)if(b!==inv(a))
 for(const c of alphabet)if(c!==inv(b))for(const k of five){
   const image=new Space()
   const length=3+cost(degree(a)-degree(b))+cost(degree(b)-degree(c))+cost(degree(c)-degree(a)-k)
   for(const j of five)for(const i of five){
     const ls=path(i,norm(sw(a+b+c,j),k))
     for(const v of constraints(ls))image.add(v)
     loops++
   }
   assert(!image.contains(target))
   if(length<=5)for(const v of image.p.filter(Boolean))short.add(v)
   const rank=image.rank()
   histogram[rank]=(histogram[rank]||0)+1
   roots++
 }
same([roots,loops],[810,20250])
console.log('All single-root families fail to force T into the subgroup.',roots,loops,histogram)

same(histogram,{0:330,2:96,3:384})
assert(!short.contains(target))
console.log('All roots of cyclic length <=5 still fail collectively. Rank',short.rank())

// Both lower bounds can be attained together for subgroup membership
// in the class-five model. The two prescribed witnesses still fail.
const six=new Space()
for(const x of I.p.filter(Boolean))six.add(x)
for(const [w,k] of [['abA',1],['aaB',4]])six.ideal(loop(w,k,0))
six.check()
same(six.ranks(),[0,5,33,139,622])
same(values.map(v=>lead(six.reduce(v))),[49,49,49,1305,174,-1,174])
for(const x of H.p.filter(Boolean))six.add(x)
same(six.ranks(),[0,7,36,142,623])
assert(six.contains(values[1]))
console.log('Two length-six roots suffice in class five, although neither chosen witness is equal to T.')
