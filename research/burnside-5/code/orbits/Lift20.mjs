// Burnside-Orbits/Lift20.mjs
// Node.js 20+. All coefficients are integers. Words in the code use x and b=d.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const flip=c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()
const inv=w=>[...w].reverse().map(flip).join('')
const free=(...W)=>{
 const t=[]
 for(const w of W)for(const c of w)if(t.at(-1)===flip(c))t.pop();else t.push(c)
 return t.join('')
}
const by=(w,t)=>free(inv(t),w,t)
const com=(w,t)=>free(inv(w),by(w,t))
const E=(w,t,n)=>n?com(E(w,t,n-1),t):w
const v=by('x','y'),s=by(v,'y'),d=free('x',v,'X',inv(v)),A=com('x',d)
const c=by(d,'X'),z=free(inv(c),s,com(s,v)),P=by(d,z),g=E(by('x',z),P,3)
const C=com(P,by(P,g)),U=free(z,inv(com(g,P)))
assert.equal(C,by(E(A,d,4),U))
let reduced=C
while(reduced.length && reduced.at(-1)===flip(reduced[0]))reduced=reduced.slice(1,-1)
assert.equal(reduced.length,208)
const a=com('x','b'),h=com(a,'b')
const toXY=w=>free(w.replaceAll('b',d).replaceAll('B',inv(d)))
const four=['bAbaBABBBAbbAABBabaa','Abb','BBaBAAb','aaabAAAA']
const five=['xxxx','Xb','Xbb','XBB','XB']
const base=[
 ...four.map(w=>by(w.replaceAll('A',inv(a)).replaceAll('a',a),a)),
 ...five.slice().reverse().map(inv),
 ...five.map(w=>by(w,h))
]
const target=E('x','b',5)
assert.equal(by(toXY(target),U),C)

const cap=21
const cost={x:1,b:3}
const words=[''],wt={'':0}
for(let s of words)for(let l in cost)if(wt[s]+cost[l]<=cap){
 words.push(s+l);wt[s+l]=wt[s]+cost[l]
}
words.sort((a,b)=>wt[a]-wt[b]||(a<b?-1:1))
const M=words.length,id=Object.fromEntries(words.map((w,i)=>[w,i]))
const split=words.map(w=>Array.from({length:Math.max(w.length-1,0)},(_,i)=>[id[w.slice(0,i+1)],id[w.slice(i+1)]]))
const one=Array(M).fill(0n)
function multiply(a,b){
 const r=one.slice()
 for(let i=1;i<M;i++){
  let s=a[i]+b[i]
  for(const [j,k] of split[i])if(a[j]&&b[k])s+=a[j]*b[k]
  r[i]=s
 }
 return r
}
function inverse(a){
 const r=one.slice()
 for(let i=1;i<M;i++){
  let s=a[i]
  for(const [j,k] of split[i])if(a[j]&&r[k])s+=a[j]*r[k]
  r[i]=-s
 }
 return r
}
function power(a,n){
 if(n<0n)return power(inverse(a),-n)
 let r=one
 while(n){if(n%2n)r=multiply(r,a);n/=2n;if(n)a=multiply(a,a)}
 return r
}
const cut=words.map(w=>id[w.slice(0,-1)])
const end=words.map(w=>w.at(-1))
function mag(w){
 const r=one.slice()
 for(const c of w){
  const v=c.toLowerCase()
  if(c===v){
   for(let i=M-1;i>0;i--)if(end[i]===v)r[i]+=cut[i]?r[cut[i]]:1n
  }else{
   for(let i=1;i<M;i++)if(end[i]===v)r[i]-=cut[i]?r[cut[i]]:1n
  }
 }
 return r
}
const prod=(...args)=>args.reduce(multiply,one)
const bracket=(a,b)=>prod(inverse(a),inverse(b),a,b)
const lyn=w=>[...w].every((c,i)=>!i||w<w.slice(i))
const cache={}
function lie(w){
 if(cache[w])return cache[w]
 assert(w&&lyn(w))
 if(w.length===1)return cache[w]=mag(w)
 for(let i=1;i<w.length;i++)if(lyn(w.slice(i)))return cache[w]=bracket(lie(w.slice(0,i)),lie(w.slice(i)))
}
const prefix=prod(...base.map(w=>power(mag(w),5n)))
const R=prod(inverse(prefix),mag(target))
const file=new URL('Product20.json',import.meta.url)
function build(){
 const factors=[]
 let root=one,cur=one
 for(let i=1;i<M&&wt[words[i]]<=20;i++){
  const diff=R[i]-cur[i]
  if(!diff)continue
  assert(diff%5n===0n,'Nonintegral adjustment '+words[i])
  assert(lyn(words[i]),'Non-Lyndon '+words[i])
  const e=diff/5n
  factors.push([words[i],String(e)])
  root=multiply(root,power(lie(words[i]),e))
  cur=power(root,5n)
 }
 return {targetXY:C,conjugatorXY:U,d,base,finalRootLyndon:factors}
}
if(process.argv.includes('--build'))writeFileSync(file,JSON.stringify(build(),null,2)+'\n')
const cert=JSON.parse(readFileSync(file,'utf8'))
assert.deepEqual([cert.targetXY,cert.conjugatorXY,cert.d,cert.base],[C,U,d,base])
let last=one
for(const [w,e] of cert.finalRootLyndon)last=multiply(last,power(lie(w),BigInt(e)))
const err=prod(inverse(power(last,5n)),R)
const failures=words.filter((w,i)=>err[i])
assert(failures.length&&failures.every(w=>wt[w]===21))
const first=failures.find(w=>err[id[w]]%5n!==0n)
assert.equal(first,'bbbxbxbbx')
assert.equal(err[id[first]],1305396n)
assert.equal(failures.length,1144)
// Weight (1,2) below 15 implies old weight <= 21.
assert(failures.every(w=>w.length+w.split('b').length-1>=15))
assert.equal(cert.finalRootLyndon.length,98)
console.error('Target length',C.length,'before cyclic reduction. Prefix roots',base.length)
console.error('Final root factors',cert.finalRootLyndon.length,'checked all',M,'words through weight 21.')
console.error('Agreement through degree 20. First nonzero mod 5 at 21',first,String(err[id[first]]))

export const error=failures.map(w=>[w,err[id[w]]])
if(process.argv.includes('--export'))for(const [w,k] of error)console.log(w,String(k))
