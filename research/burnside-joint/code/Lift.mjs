// research/burnside-joint/code/Lift.mjs
import { E,F,V,W,by,power,inv,v,D,mul,comm,basis } from './Basis.mjs'
import { collect } from './Central.mjs'
import assert from 'node:assert/strict'
const word=g=>g.slice(0,34).flatMap((t,i)=>Array(t).fill(i+1))
const decode=([g,v])=>[...(g+v).slice(1)].map(Number)
const lift=w=>decode(collect(w))
const plus=(a,b,k=1)=>a.map((z,i)=>(z+k*b[i]+25)%5)
const one=Array(67).fill(0)
const lead=a=>a.findIndex(z=>z)
function mult(a,b){
 if(lead(a)===-1||lead(a)>=34||lead(b)===-1||lead(b)>=34)return plus(a,b)
 const v=lift([...word(a),...word(b)])
 for(let i=34;i<67;i++)v[i]=(v[i]+a[i]+b[i])%5
 return v
}
const inverse=a=>{
 if(lead(a)===-1||lead(a)>=34)return plus(one,a,4)
 const v=lift(word(a).reverse().map(i=>-i))
 for(let i=34;i<67;i++)v[i]=(v[i]+5-a[i])%5
 return v
}
const prod=(...args)=>args.reduce(mult,one)
const powerOf=(a,k)=>prod(...Array(k).fill(a))
const br=(a,b)=>prod(inverse(a),inverse(b),a,b)
const conjugate=(a,b)=>prod(inverse(b),a,b)
function basisOf(gens,images=gens){
 const vs=new Map()
 function sift(t,d=t,insert=false){
    while(lead(t)>=0){
      const j=lead(t)
      if(!vs.has(j)){
        if(insert){
          const k=[0,1,3,2,4][t[j]]
          const p=powerOf(t,k),r=powerOf(d,k)
          assert.equal(p[j],1)
          vs.set(j,[p,r])
        }
        return t
      }
      const [p,r]=vs.get(j)
      const n=t[j]
      t=mult(t,inverse(powerOf(p,n)));d=mult(d,inverse(powerOf(r,n)))
    }
    assert.deepEqual(d,one)
    return t
 }
 for(const [i,t] of gens.entries())sift(t,images[i],true)
 for(;;){
   const initial=vs.size
   for(const [i,[a,c]] of vs){
     assert.deepEqual(powerOf(a,5),one);assert.deepEqual(powerOf(c,5),one)
     for(const [j,[b,d]] of vs)if(j<i){
       const g=br(a,b)
       assert(lead(g)<0||lead(g)>i)
       sift(g,br(c,d),true)
     }
   }
   if(vs.size===initial)break
 }
 return [...vs.values()].map(([a])=>a).sort((a,b)=>lead(a)-lead(b))
}
const ids=[0,1,2,3,4],H=ids.map(i=>mul(power(D,(5-i)%5),power(v,i)))
const A=H.map(t=>by(E,t)),B=H.map(t=>by(F,t))
const el=lift(E),fl=lift(F),hw=H.map(lift),hl=hw[1]
const gens=[el,fl,...hw.slice(1)]
const shift=[conjugate(el,hl),conjugate(fl,hl),...ids.slice(1).map(i=>mult(inverse(hl),hw[(i+1)%5]))]
const M=basisOf(gens,shift)
console.log(M.map(t=>lead(t)+1))

const piv=A=>A.map(t=>lead(t)+1)
const compare=(A,L)=>assert.deepEqual(piv(A),L)
const pairs=L=>L.flatMap((p,i)=>L.slice(i+1).map(q=>br(p,q)))
function coords(g,L){
 const co=[]
 for(const t of L){
   const r=g[lead(t)];co.push(r)
   if(r)g=mult(g,inverse(powerOf(t,r)))
 }
 assert.deepEqual(g,one)
 return co
}
const base=M.filter(t=>lead(t)<34)
const N=basisOf(pairs(base))
const N0=N.filter(t=>lead(t)<34)
const T=basisOf(N0.flatMap(p=>base.map(q=>br(p,q))))
compare(M,[4,6,7,9,11,15,19,23,24,25,29,30,32,34,35,36,37,38,45,51])
compare(N,[15,19,23,24,25,29,30,32,34,35,36,37,45,51])
compare(T,[29,32,35,36,45])
for(const g of N0)for(const d of base)coords(br(g,d),N)
for(const g of pairs(N0))assert.deepEqual(g,one)
for(const g of T)for(const f of base)assert.deepEqual(br(g,f),one)
const ww=M.filter(p=>!piv(N).includes(lead(p)+1)),tt=N.filter(p=>!piv(T).includes(lead(p)+1))
compare(ww,[4,6,7,9,11,38]);assert.deepEqual(ww.slice(0,2),[el,fl])
// The old pivot-32 vector of N differs from the one in T at pivot 34.
// Use actual vectors of T before projecting to N/T.
const NT=[...tt,...T].sort((a,b)=>lead(a)-lead(b))
compare(NT,piv(N))
const project=g=>{
 const col=coords(g,NT)
 return tt.map(t=>col[NT.indexOf(t)])
}
for(const t of T)assert.deepEqual(project(t),Array(tt.length).fill(0))
const rows=[]
for(const a of ww.slice(0,2))for(const b of ww.slice(1,5)){
 rows.push(project(br(a,b)).join(''))
}
console.log('First brackets',rows)
// Check the two specified choices of minor for every nonzero row.
for(const a of ids)for(const b of ids)if(a||b){
 const pos=b?[5,9,4]:[1,3,4]
 assert(pos.every(k=>rows[0][k-1]==='0'))
 const [[x,y,z],[d,e,f],[l,m,n]]=[1,2,3].map(i=>pos.map(k=>
   (a*rows[i][k-1]+b*rows[i+4][k-1])%5))
 assert((x*(e*n-f*m)-y*(d*n-f*l)+z*(d*m-e*l))%5)
}
console.log('All 24 confinement minors verified.')
const Z=br(el,fl),K=br(Z,el),U=br(Z,hl),L=br(el,conjugate(el,hl)),R=br(br(el,hl),hl),X=prod(inverse(Z),br(conjugate(el,hl),fl)),Y=prod(inverse(Z),br(el,conjugate(fl,hl)))
const add=(a,n)=>powerOf(a,((n%5)+5)%5)
const M0=[L,R,K,U,X]
for(const z of M0)coords(z,T)
assert.equal(basisOf(M0).length,5)
assert.equal(basisOf([Z,L]).length,2)
assert.deepEqual(mult(X,Y),U)
const short=t=>t.slice(34).join('')
for(const [k,g] of Object.entries({X,Y,K,U})){
  assert(lead(g)>=34);console.log(k,short(g))
}
const bin=i=>i*(i-1)/2
const jX=mult(U,inverse(K))
for (const i of ids)for(const j of ids){
 const e=conjugate(el,hw[i]),f=conjugate(fl,hw[j])
 assert.deepEqual(br(e,f),prod(Z,add(X,i),add(Y,j)))
 assert.deepEqual(br(e,conjugate(el,hw[j])),prod(add(L,j-i),add(jX,bin(j)-bin(i))))
 assert.deepEqual(br(f,conjugate(fl,hw[i])),one)
 assert.deepEqual(br(Z,e),K);assert.deepEqual(br(Z,f),one)
}
console.log('All 25 positions verified.')
const basisT=new Map()
function en(n,word,ex){
 if(n===5){basisT.set(word.join(''),ex);return}
 for(const i of ids)en(n+1,mult(word,add(M0[n],i)),ex+i)
}
en(0,one,'')
assert.equal(basisT.size,3125)
const tr=t=>basisT.get(t.join(''))
const values=N0.map(t=>[lead(t)+1,tr(br(t,el)),tr(br(t,fl))])
console.log('Triple brackets in L,R,K,U,X:',values)

assert.deepEqual(rows,['030000000','300000000','024000000','001300000','000000000','014330000','001300200','000000002'])
assert.deepEqual(values,[[15,'20300','00003'],[19,'00200','00000'],[23,'00330','00000'],[24,'00440','00000'],[25,'00043','00000'],[29,'00000','00000'],[30,'00103','00000'],[32,'00000','00000'],[34,'00000','00000']])
assert.deepEqual(new Set(basis([W,comm(E,A[1])]).map(g=>g[0])),new Set([19,29]))
assert.equal(basis([...A,...B]).length,9)
const p=conjugate(el,hl),q=conjugate(fl,hl)
const alphaH=mult(inverse(hl),hw[2])
const diff=mult(hl,inverse(alphaH))
const Nstar=br(el,mult(fl,diff))
assert.deepEqual(br(Nstar,el),U)
assert.deepEqual(br(p,mult(q,Nstar)),Z)
assert.deepEqual(br(el,mult(q,Nstar)),mult(Z,inverse(X)))
assert.deepEqual(br(p,fl),mult(Z,X))
assert.deepEqual(br(p,mult(mult(inverse(p),inverse(p)),mult(q,Nstar))),Z)
console.log('Corrected commutator verified in the full elementary central cover.')
const basic=[Z,br(el,diff),br(hl,alphaH),br(fl,hl),br(el,hl)]
const proj=basic.map((a,i)=>tr(br(a,i===4?fl:el)))
assert.deepEqual(proj,['00100','00410','00313','00041','00001'])
console.log('Five central tests:',proj)
