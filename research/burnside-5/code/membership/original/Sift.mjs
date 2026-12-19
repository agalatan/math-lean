// Burnside-Membership/Sift.mjs
import {collect,roots} from './Central.mjs'
import {inv,reduce,conj,B,x,y,p,q,b,c,d,w,T,rhs,val} from './target.mjs'
import assert from 'node:assert/strict'
const decode=([g,v])=>[...(g+v).slice(1)].map(Number)
const rep=v=>v.slice(0,34).flatMap((t,i)=>Array(t).fill(i+1))
const plus=(a,b,k=1)=>a.map((z,i)=>(z+k*b[i]+25)%5)
const mul=(a,b)=>{const v=decode(collect([...rep(a),...rep(b)]));for(let i=34;i<67;i++)v[i]=(v[i]+a[i]+b[i])%5;return v}
const zero=Array(67).fill(0)
const I=a=>{const v=decode(collect(rep(a).reverse().map(i=>-i)));for(let i=34;i<67;i++)v[i]=(v[i]+5-a[i])%5;return v}
const P=(a,n)=>{let r=zero;for(let i=0;i<n;++i)r=mul(r,a);return r}
const C=(a,b)=>mul(I(mul(b,a)),mul(a,b))
const coord=w=>decode(val(w))
const lead=a=>a.findIndex(z=>z)
const pairing=(a,b)=>a.reduce((s,n,i)=>s+n*b[i],0)%5
const vs=new Map()
function sift(v,w,add=true){
  while(lead(v)>=0){
    const j=lead(v)
    if(!vs.has(j)){
      if(add){
        const k=[0,1,3,2,4][v[j]]
        vs.set(j,[P(v,k),'('+w+')^'+k])
      }
      break
    }
    const [u,h]=vs.get(j);w+='('+h+')^-'+v[j];v=mul(v,I(P(u,v[j])))
  }
  return [v,w]
}
sift(coord(x),'x');sift(coord(p),'p')
for(const [i,[a,u]] of vs)if(i<34){
 sift(P(a,5),u+'^5')
 for(const [j,[b,v]] of vs)if(j<i)sift(C(a,b),'['+u+','+v+']')
}
let L=0
for(const [i,[a,u]] of vs){
 if(i<34){
   assert.deepEqual(sift(P(a,5),'',false)[0],zero);
   for(const [j,[bb,v]] of vs)if(j<i)assert.deepEqual(sift(C(a,bb),'',false)[0],zero)
 }else L++
 console.log(i+1,a.slice(34).join(''),u.length)
}
const [diff,st]=sift(coord(T),'T',false)
console.log('rank',L,'sift T',diff.slice(34).join(''),st.length)
const ideals=[...vs.entries()].filter(([j])=>j>=34).sort(([i],[j])=>i-j).map(([i,[v,u]])=>v.slice(34))
const target=diff.slice(34)
assert.equal(L,9);assert.equal(vs.size,23);assert.deepEqual(diff.slice(0,34),zero.slice(0,34))
console.log('wT',coord(B(w,conj(d,y))).slice(34).join(''))
export {mul,I,C,P,coord,vs,sift,ideals,target,zero,lead,plus,pairing}
// Test whether the two chosen operands can be moved individually into A_R.
const Y2=conj(x,'yy')
for(const k of [c,d]){
 const [v]=sift(coord(conj(k,Y2)),'',false)
 assert(lead(v)>=0&&lead(v)<34)
 console.log('Missing base pivot of translated operand',lead(v)+1)
}
