// Burnside-Orbits/Five19.mjs
// Run with Node.js. Lower case denotes positive letters, upper case inverses.
import assert from 'node:assert/strict'
const flip=c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()
const inv=w=>[...w].reverse().map(flip).join('')
const mul=(...W)=>{
 const t=[]
 for(const w of W)for(const c of w)if(t.at(-1)===flip(c))t.pop();else t.push(c)
 return t.join('')
}
const pow=(w,i)=>mul((i<0?inv(w):w).repeat(Math.abs(i)))
const by=(w,t)=>mul(inv(t),w,t)
const com=(w,t)=>mul(inv(w),by(w,t))
const E=(w,t,n)=>n?com(E(w,t,n-1),t):w
const lyn=w=>[...w].every((c,i)=>!i||w<w.slice(i))
function L(w){
 assert(lyn(w)&&w.length)
 if(w.length===1)return w
 for(let i=1;i<w.length;i++)if(lyn(w.slice(i)))return com(L(w.slice(0,i)),L(w.slice(i)))
}
const v=by('x','y'),s=by(v,'y'),d=mul('x',v,'X',inv(v)),A=com('x',d)
const c=by(d,'X'),z=mul(inv(c),s,com(s,v)),P=by(d,z),g=E(by('x',z),P,3)
const C=com(P,by(P,g)),U=mul(z,inv(com(g,P)))
assert.equal(E('y','x',2),by(d,'xx'))
assert.equal(C,by(E(A,d,4),U))
const target=E('a','b',4)
const D=mul(...Object.entries({a:4,ab:3,abb:3,aaab:4,aabb:-7,aaaab:2,aaabb:-1,aabab:3,ababb:5,abbbb:3}).map(([w,k])=>pow(L(w),k)))
const roots=['bAbaBABBBAbbAABBabaa','Abb','BBaBAAb','aaabAAAA',D]
const product=mul(...roots.map(w=>pow(w,5)))
const R=mul(inv(product),target)
function magnus(w){
 const m=new Map([['',1n]]), weight=new Map([['',0]])
 for(const c of w){
  const x=c.toLowerCase(),k=x==='a'?4:3
  for(const [a,i] of [...m]){
   for(let b=a+x,j=weight.get(a)+k,sign=-1n;j<=20;b+=x,j+=k,sign*=-1n){
    weight.set(b,j)
    m.set(b,(m.get(b)??0n)+(c===x?i:i*sign))
    if(c===x)break
   }
  }
 }
 return [...m].filter(([a,i])=>a!==''&&i!==0n).map(([a,i])=>[a,weight.get(a),i])
}
const diff=magnus(R)
assert(diff.length>0&&diff.every(([a,k])=>k===20))
assert(diff.some(([a,k,v])=>v%5n!==0n))
const obstruction=w=>{
 const m=Object.fromEntries(magnus(w).map(([a,k,i])=>[a,i]))
 return (m.aabbbb??0n)-(m.ababbb??0n)+3n*((m.abbbb??0n)+(m.aabbb??0n))
}
assert.equal((obstruction(target)%5n+5n)%5n,1n)
assert.equal((obstruction(product)%5n+5n)%5n,0n)
console.log('Free identities verified. Five root lengths',roots.map(r=>r.length))
console.log('First discrepancies',diff)

assert.equal(diff.find(([w])=>w==='aabbbb')[2],-86n)
assert.equal(diff.find(([w])=>w==='ababbb')[2],438n)
// Every omitted word has at least 2/3 of its old weight under (3,2).
for(const [w] of diff)assert(2*w.length+w.split('a').length-1>=14)
