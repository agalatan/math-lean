// Burnside-Membership/FourNorms.mjs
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
const first='DCdC',second='CDCd'
same(word(first+inverse(second)),word(z))
console.log('First collision test',first,second)
const cz=val(z)
same(cz,val(zd))
same([r,z,zd,Z,comm(r,m)].map(w=>lead(val(w))),[49,1304,1304,-1,-1])
for(const a of 'abcde')assert(I.contains(logClosed(word(comm(z,a)))))
console.log('Pair triple has pivot',lead(cz),'and is central')
const add=I.reduce(loop('aab',3,0))
console.log('New row',norm('aab',3),'at start 0. Pivot',lead(add))
const newPath=path(0,norm('aab',3))
const edgeCom=i=>[...newPath.slice().reverse().map(j=>-j),-i,...newPath,i]
same(I.reduce(logClosed(indexed(edgeCom(28)))),cz)
same(I.reduce(logClosed(indexed(edgeCom(29)))),times(cz,3))
console.log('New edge path',newPath.join(','))
console.log('The triple equals [new row,c] and [new row,d]^2.')
// Additional checks for three alternative lifts.
{
  // In the first two A-words a=x and b=x^y=x p^-1. In the third use x,p.
  const lifts=['bbaababABBAABBaaBaBAbbAA','aaBaBAbbAAbbaababABBAABB','pxPxxppxppXXpXPPxpXXp']
  function row(s){
    const sub={x:'x',X:'X',a:'x',A:'X',b:'xP',B:'pX',p:'p',P:'P'}
    let t=0,w=''
    for(const c of [...s].map(c=>sub[c]).join('')){
      if(c==='x')t=(t+4)%5
      else if(c==='X')t=(t+1)%5
      else{
        // t is minus the accumulated x exponent. Shift p=y_0^-1 y_1 by t.
        const h=alphabet[t+5]+alphabet[(t+1)%5]
        w+=c==='p'?h:inverse(h)
      }
    }
    assert.equal(t,0)
    return w
  }
  const rv=s=>s.slice().reverse().map(i=>-i),by=(t,u)=>[...rv(u),...t,...u]
  const tt=[27,-29,28,29,-28,-27]  // T in the usual U markers
  const ws=lifts.map(s=>path(0,row(s)))
  const [R,S,W]=[['aab',4],['aac',1],['aab',3]].map(([u,k])=>path(0,norm(u,k)))
  const v2=by(S,[-26,-26]),v3=rv(by(W,[-26,-26]))
  const evaluate=w=>I.reduce(logClosed(indexed(w)))
  for(let j=0;j<3;j++){
    const v1=by(R,j===1?[26,-28,-28]:[26,-28])
    const expr=[...v1,...v2,...v2,...v3]
    const lhs=[...rv(tt),...ws[j]]
    same(lead(evaluate(lhs)),53)
    same(evaluate([...lhs,...rv(expr)]),vec())
  }
  same(evaluate([...rv(ws[1]),...ws[0]]),times(cz,4))
  console.log("Four signed norms for each of three lifts. The first rotation difference is [c,d,c]^-1.")
}
I.ideal(add)
I.check()
same(I.ranks(),[0,5,32,139,621])
same(val(z),vec());same(val(zd),vec())
console.log('After one more norm both triples vanish. Ranks',I.ranks())
console.log("After W the commutator pivot is",lead(val(r)));same(lead(val(r)),49);
