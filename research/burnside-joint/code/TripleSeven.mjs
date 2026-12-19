// research/burnside-joint/code/TripleSeven.mjs
// Exact class-seven model on a=u, b=v, c=s. Uses Node built-ins and local tables.
import assert from "node:assert/strict"
const alphabet="abcABC";const inverse=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join("")

const five=[0,1,2,3,4], n=3280, start=[0,1,4,13,40,121,364,1093,3280]
const vec=()=>new Uint8Array(n)
const basis=i=>{const x=vec(); x[i]=1; return x}
const lead=x=>x.findIndex(Boolean)
const times=(x,m)=>x.map(c=>c*m%5)
const plus=(x,m,y)=>x.map((c,i)=>(c+m*y[i])%5)
const same=(x,y)=>assert.deepEqual(x,y)
const depth=Array.from({length:n},(_,i)=>start.findLastIndex(j=>j<=i))

// Tensor word i, with one letter j=1..3 appended, has index 3*i+j.
// Products in the augmentation ideal discard all tensors of degree at least eight.
function mul(x,y){
  const z=vec()
  for(let i=1;i<1093;i++) if(x[i]){
    const end=start[8-depth[i]]
    for(let j=1;j<end;j++) if(y[j]){
      const k=i*3**depth[j]+j
      z[k]=(z[k]+x[i]*y[j])%5
    }
  }
  return z
}
const bracket=(x,y)=>plus(mul(x,y),4,mul(y,x))
const letter=five.slice(0,3).map(i=>basis(i+1))

// Evaluate long words by appending one generator at a time.
function word(w){
  const x=basis(0)
  for(const c of w){
    assert(alphabet.includes(c))
    const j=alphabet.indexOf(c)%3+1
    const a=alphabet.indexOf(c)<3 ? [1,1,3,1,4,0,1] : [1,4,3,4,4,0,1]
    for(let i=1092;i>=0;i--) if(x[i]){
      for(let k=i,h=1;(k=3*k+j)<n&&h<=6;h++) x[k]=(x[k]+x[i]*a[h])%5
    }
  }
  x[0]=0
  return x
}

class Space{
  constructor(){this.p=[];this.nz=[]}
  rank(){return this.p.filter(Boolean).length}
  ranks(){return start.slice(1,8).map((lo,i)=>this.p.slice(lo,start[i+2]).filter(Boolean).length)}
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
    if(h>=1093)return
    for(const a of letter)this.ideal(this===free?bracket(w,a):act(w,a))
  }
  check(){
    for(const v of this.p.filter(Boolean))if(lead(v)<1093)
      for(const a of letter)assert(this.contains(act(v,a)))
  }
}

const free=new Space()
for(const x of letter)free.ideal(x)
same(free.ranks(),[3,3,8,18,48,116,312])

const pos='abc'.split('').map(a=>word(a)),neg='ABC'.split('').map(a=>word(a))
// Difference from the identity of conjugation by the indicated generator.
function act(v,a){
 const i=letter.indexOf(a),t=mul(neg[i],v)
 return plus(t,1,mul(plus(v,1,t),pos[i]))
}
for(const a of 'abc')same(word(a+inverse(a)),vec())
// Every fifth power logarithm is (A+B+C)^5. Normalize A up to
// nonzero scale, sample pure quadratics in B and linear terms in C.
const I=new Space(),B=free.p.slice(4,13).filter(Boolean),C=free.p.slice(13,40).filter(Boolean)
function fifth(v){
 const x2=mul(v,v),x4=mul(x2,x2)
 return mul(x4,v)
}
for(const i of five)for(const j of five)for(const k of five){
 if((i||j||k)!==1)continue
 const a=vec();a[1]=i;a[2]=j;a[3]=k
 I.ideal(fifth(a))
 for(const t of C)I.ideal(fifth(plus(a,1,t)))
 for(const t of B){
   I.ideal(fifth(plus(a,1,t)));I.ideal(fifth(plus(a,4,t)))
   for(const g of B)I.ideal(fifth(plus(plus(a,1,t),1,g)))
 }
}
I.check()
same(I.ranks(),[0,0,0,0,21,45,180])
console.log("Power relations",I.ranks().join(" "))
// Only evaluate log on 1+J^2, so the cubic formula suffices.
function log(w){
 const u=word(w),u2=mul(u,u),u3=mul(u2,u)
 assert(!u.slice(0,4).some(Boolean))
 return plus(plus(u,2,u2),2,u3)
}
const comm=(a,b)=>inverse(a)+inverse(b)+a+b
const by=(w,h)=>inverse(h)+w+h
const d='abAB', c=by(d,'A'), w=comm(d,inverse(c))
const target=comm(by(w,'c'),'CBcb')
const R='bDDCdAccddBADABadbaCDcACbaBa'
function subst(w,L){return [...w].map(t=>t<'a'?inverse(L[t.toLowerCase()]):L[t]).join('')}
function mixed(x,y,z){return subst(R,{a:x,b:y,c:by(x,z),d:by(y,z)})}
// Compute all logarithms of the kernel of projection to degree one.
// Kill the generator fifth powers and pair commutators normally.
const kernel=new Space()
for(const x of 'abc'){
 kernel.ideal(log(x.repeat(5)))
 for(const y of 'abc')if(x<y)kernel.ideal(log(comm(x,y)))
}
kernel.check()
same(kernel.ranks(),[0,3,8,18,51,116,312])
console.log('Kernel of the linear coordinates',kernel.ranks().join(' '))
function quotient(expected){
 I.check()
 for(const v of I.p.filter(Boolean))assert(kernel.contains(v))
 const ranks=kernel.ranks().map((x,i)=>i===0?3:x-I.ranks()[i])
 same(ranks,expected)
 console.log('Relation ranks',I.ranks().join(' '),'quotient ranks',ranks.join(' '))
}
const dict={
 rev:{a:'c',b:'b',c:'a'},
 dbl:{a:'aa',b:'bb',c:'cc'}
}
for(const z of ['a','b','abAB',comm('abAB','a'),comm('abAB','b')]){
 dict[z]={a:by('a',inverse(z)),b:'b',c:by('c',subst(z,{a:'b',b:'c'}))}
}
const basisR=[]
function simplify(w){
 let t=''
 for(const s of w){
   if(t.at(-1)===inverse(s))t=t.slice(0,-1)
   else if(t.endsWith(s+s))t=t.slice(0,-2)+inverse(s+s)
   else t+=s
 }
 return t
}
function add(w,name){
 w=simplify(w)
 const v=log(w)
 if(I.contains(v))return
 I.ideal(v)
 basisR.push([w,name])
 assert(lead(v)>=40)
}
add(mixed('a','b','c'),'R')
for(let i=0;i<basisR.length;i++){
 const [w,name]=basisR[i]
 for(const [z,d] of Object.entries(dict))add(subst(w,d),name+"."+z)
}

same(basisR.length,27)
console.log("Mixed relation orbit generators",basisR.length)
quotient([3,3,8,16,20,33,5])
function checkImages(w){
 for(const d of Object.values(dict))assert(I.contains(log(subst(w,d))))
}
for(const [w] of basisR)checkImages(w)

// Verify the new norm symbolically in the free product of the
// three cyclic groups. P_i=e^i f^i in the original five-letter row.
const P=i=>inverse('c'.repeat(i)+'b'.repeat(i)+'a'.repeat(i))
const h=five.map(i=>simplify(inverse(P(i))+P((i+1)%5)))
const H=simplify(five.map(i=>h[2*i%5]).join(''))
same(H,'ABcbbAbbcBAcbABBcBBAbc')
same(lead(I.reduce(log(H))),128)
const defect=I.reduce(log(target))
same(lead(defect),1812)
const double=comm(comm(H,'aB'),'aBB')
same(I.reduce(log(double.repeat(2))),defect)
same(I.reduce(log(comm(w,comm('Cb','b')))),times(defect,4))
console.log("The new relation",H,"has pivot 128.")
console.log("Shear defect equals [H,aB,aBB]^2 and has pivot",lead(defect))
import {collect} from './Central.mjs'
import {inv as invertR,mul as timesR,by as raise,u,v,s,E,F,W,Et,Ft,h as ht,comm as br, sift as pcSift, basis as pcBasis} from './Basis.mjs'
const hletters={a:u,b:v,c:s,A:invertR(u),B:invertR(v),C:invertR(s)}
const asR=g=>timesR(...[...g].map(a=>hletters[a]))
const minus=w=>w.slice().reverse().map(t=>-t)
const lifted=(a,b)=>[...minus(a),...minus(b),...a,...b]
const pair=(n,y)=>{const [w,z]=collect(lifted(asR(n),asR(y)));return [...w,...z].map(Number)}
const ep=by(d,'c'),fp=by(d+inverse(c),'c'),hp='CBcb'
const xx=comm('a','b'),yy=comm('a','c'),zz=comm('b','c')
const expanded=comm(xx,'ABBc')+comm(yy,'Abbc')+comm(zz,'BCC')
const term='AABAACCaBcAAbcbcBCb'
same(word(term).slice(0,40),word(expanded).slice(0,40))
const de=by(ep,hp),df=by(fp,hp)
const n0=comm(ep,term),goal=comm(de,df+n0)
const vOne=by(inverse(ep)+by(inverse(c),'c'),hp),Pone=by(de,vOne)
const exactJoint=comm(de,vOne+comm(Pone,term))
// Test the changes one at a time in the original E,V coordinates.
const vp=inverse(ep)+by(inverse(c),'c')
for(const [a,b] of [[de,vp],[ep,vOne+comm(Pone,term)]]){
 same(lead(I.reduce(log(inverse(by(w,'c'))+comm(a,b)))),479)
 assert.notDeepEqual(br(asR(a),asR(b)),W)
}
console.log('Both single changes fail in R and at mixed pivot 479.')
same(I.reduce(log(inverse(by(w,'c'))+exactJoint)),vec())
same(I.reduce(log(inverse(by(w,'c'))+goal)),vec())
same(I.reduce(log(comm(n0,ep))),defect)
const back=(a,b)=>{const [w,z]=collect([...minus(lifted(E,F)),...lifted(asR(a),asR(b))]);assert(!+w);return [...z].map(Number)}
same(back(de,df+n0),Array(33).fill(0))
same(back(de,vOne+comm(Pone,term)),Array(33).fill(0))
same(pair(n0,ep),pair(by(w,'c'),hp))
// The six J-values, including both baselines. This runs before imposing H.
// Only central factors change when choosing word representatives in the cover.
const markedB=by('a',inverse(c)+'c'+hp)
const increment=simplify(comm(comm(markedB,Pone),Pone))
const coverDefect=pair(by(w,'c'),hp)
assert(coverDefect.slice(0,35).every(x=>!x))
assert(coverDefect.slice(35).some(Boolean))
same(pair(Pone,by(Pone,term)),coverDefect.map(x=>(5-x)%5))
same(I.reduce(log(comm(Pone,by(Pone,term)))),times(defect,4))
for(const i of [0,1,2])for(const j of [0,1]){
 const z=increment.repeat(i)+term+inverse(increment).repeat(j)
 const right=vOne+comm(Pone,z)
 same(back(de,right),Array(33).fill(0))
 same(I.reduce(log(inverse(by(w,'c'))+comm(de,right))),vec())
}
console.log('All six J-values equal W and [P,P^T] is the inverse defect in both tests.')

const vecs=[xx,yy,zz].flatMap(a=>[...'abc'].map(b=>comm(a,b)))
const cols=vecs.map(t=>{
 const p=comm(ep,t),r=pair(p,ep)
 assert(r.slice(0,35).every(x=>!x))
 return [...r.slice(35),...I.reduce(log(comm(p,ep)))]
})
function dim(cols){
 const rows=[]
 for(let a of cols){
  for(let i=0;i<a.length;i++) if(a[i]){
    if(!rows[i]){rows[i]=a.map(x=>x*[0,1,3,2,4][a[i]]%5);break}
    a=a.map((t,j)=>(t+(5-a[i])*rows[i][j])%5)
  }
 }
 return rows.filter(Boolean).length
}
const Xcol=[...back(de,fp),...I.reduce(log(inverse(by(w,'c'))+comm(de,fp)))]
const Ycol=[...back(ep,df),...I.reduce(log(inverse(by(w,'c'))+comm(ep,df)))]
const dimensions=a=>[dim(a.map(x=>x.slice(0,33))),dim(a.map(x=>x.slice(33))),dim(a)]
same(dimensions(cols),[3,5,8])
same(dimensions([...cols,Xcol,Ycol]),[3,5,8])
same(dimensions([Xcol,Ycol]),[2,2,2])
console.log('Ranks (cover, mixed model, combined):', dimensions(cols))
console.log('Crossed error ranks:',dimensions([Xcol,Ycol]))
const simpler=comm(ep,fp+hp+inverse(by(hp,'b')))
assert(lead(I.reduce(log(inverse(by(w,'c'))+comm(de,df+simpler))))>=0)
console.log('Shorter differential correction fails the mixed model.')
console.log('The common correction',term,'passed both models.')
const tr=[u,v,s]
let low=pcBasis(tr)
const full=low
const sizes=[]
while(low.length){
 sizes.push(low.length)
 low=pcBasis(low.flatMap(p=>full.map(t=>br(p,t))))
 for(const z of low)for(const l of tr)same(pcSift(br(z,l),low),[])
}
console.log('Triple orders',sizes)
same(sizes,[31,28,25,17,9,4])
// Every initial degree-seven relation belongs to the free Lie piece.
// The brackets with letters span the entire eighth Lie component.
// In length eight use zero-based lexicographic tensor indices.
const eighth=[]
function insert8(v){
 for(let i=0;i<6561;i++)if(v[i]){
   if(!eighth[i]){
     const t=[0,1,3,2,4][v[i]]
     const u=eighth[i]=[]
     for(let j=i;j<6561;j++)if(v[j])u.push([j,t*v[j]%5])
     return true
   }
   const t=5-v[i]
   for(const [j,c] of eighth[i])v[j]=(v[j]+t*c)%5
 }
 return false
}
function bracket8(v,j){
 const u=new Uint8Array(6561)
 for(let i=0;i<2187;i++)if(v[1093+i]){
  const a=i*3+j,b=j*2187+i
  u[a]=(u[a]+v[1093+i])%5
  u[b]=(u[b]+5-v[1093+i])%5
 }
 return u
}
for(const v of I.p.slice(1093).filter(Boolean)){
 assert(free.contains(v))
 for(let j=0;j<3;j++)insert8(bracket8(v,j))
}
same(eighth.filter(Boolean).length,810)
console.log('Degree-eight bracket rank',810)
I.ideal(log(H))
quotient([3,3,8,16,19,30,0])
checkImages(H)
same(I.reduce(log(target)),vec())
console.log("All checks passed.")
