// research/burnside-star/code/circuits/VarianceControls.mjs
// codex-2127 · research only, task #189
import fs from 'node:fs'
const f=fs.readFileSync(process.env.STAR_WEIGHTS,'utf8').trim().split('\n').filter(l=>l.startsWith('form')).map(l=>l.split(' ').slice(2).map(x=>x.split(':').map(Number)))
const mask=1<<12, coeffs=new Uint8Array(mask)
const wt=q=>{
  let p=coeffs;p.fill(0); p[1]=1;
  for(let k=0;k<5;k++) for(const c of q) {
   const b=c.toLowerCase()==='b'?1:0;
   if(c===c.toLowerCase()){
    for(let i=mask/2-1;i>0;i--) p[2*i+b]+=p[i],p[2*i+b]%=5;
   } else {
    for(let i=1;i<mask/2;i++) p[2*i+b]+=5-p[i],p[2*i+b]%=5;
   }
  }
  return f[0].reduce((z,[i,c])=>{
   const d=i>2047?11:i>1023?10:9; let v=p[i]; if(d>=10)for(let k=5;k<=d-5;k++)v+=2*p[i>>k]*p[(i&((1<<k)-1))+(1<<k)]; return z+c*v
  },0)%5;
}
const mod=x=>(x%5+5)%5;
const variance=q=>{
 const sum=c=>[...q].reduce((a,b)=>a+(b===c?1:b===c.toUpperCase()?-1:0),0)
 const n=sum("a"),y=sum('b'),t=mod(n**3*y);if(mod(n)===0)return 0;
 let h=0,p=0,s=0;
 for(const c of q) {
  const d=c===c.toLowerCase()?1:-1;
  if(c.toLowerCase()==='b'){h+=d;continue}
  const v=h-3*t*d;p+=d*v;s+=d*v*v;
  h-=t*d;
 }
 return mod(2*(s-mod(n)**3*p*p))
}
import assert from 'node:assert/strict'
import './Reverse.mjs'

const source = fs.readFileSync(new URL('./Reverse.mjs', import.meta.url), 'utf8')
const inv = w => [...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  const s=[]
  for(const c of w){
    if(s.at(-1)===inv(c))s.pop()
    else if(s.at(-1)===c && s.at(-2)===c){s.pop();s.pop();s.push(inv(c),inv(c))}
    else s.push(c)
  }
  return s.join('')
}
const power = (w,n) => (n>=0?w:inv(w)).repeat(Math.abs(n))
const v = Array.from({length:5},(_,i)=>reduce(power('Aba',-i)+power('b',-i)+'abA'+power('b',i-1)+power('Aba',i+1)))
const S = reduce(v[0]+v[4]+v[3]+v[2]+v[1])
const raw = [], exact = []
for(const [,idx,data] of source.matchAll(/check\((\d),\d+,\d+,\d+,\x60([^\x60]+)\x60/g)){
  const rows=data.trim().split('\n').map(l=>l.split(' '))
  const undo=inv(v.slice(1,1+Number(idx)).reverse().join(''))
  raw.push(rows.map(([,q])=>q))
  exact.push(rows.map(([g,q])=>{
    const u=undo+[...g].map(i=>v[Number(i)]).join('')
    return reduce(u+q+inv(u))
  }))
}
assert.equal(exact.length,4)
function product(list){return reduce(list.map(q=>q.repeat(5)).join(''))}
for(const list of exact)assert.equal(product(list),S)
const swap = w => w.replace(/[aAbB]/g,c=>({a:'b',b:'a',A:'B',B:'A'})[c])
const double = w => w.replace(/[bB]/g,c=>c+c)
const plain=exact[0].concat([...exact[1]].reverse().map(inv))
for(const [i,op] of [w=>w,double,swap,w=>swap(double(w))].entries()){
 const identity=plain.map(q=>reduce(op(q)))
 assert.equal(product(identity),'')
 const w=[0,0,0,0,0],h=[0,0,0,0,0]
 for(const q of identity){
  const sum=c=>[...q].reduce((a,b)=>a+(b===c?1:b===c.toUpperCase()?-1:0),0)
  const t=mod(sum('b')*sum('a')**3)
  w[t]=mod(w[t]+wt(q))
  h[t]=mod(h[t]+variance(q))
 }
 assert.deepEqual(w,Array.from({length:5},(_,t)=>i<2?3:mod(3*t)))
 assert.deepEqual(h,w.map(z=>(i%2)?mod(-z):z))
 console.log('Literal profiles',w,h)
}
for(let t=0;t<5;t++)for(let d=1;d<=2;d++){
 const q='a'+power('b',t+d)+'a'+power('b',t-d)
 assert.equal(wt(q),1)
 assert.equal(variance(q),d*d)
 assert.equal(variance('a'+power('b',t)),0)
}
console.log('Verified both weights on all ten two-letter types')
export {wt,variance}
assert.equal(Math.max(...plain.map(q=>q.length)),92)
for(const [i,roots] of raw.entries()){
 const m=[0,0,0,0,0]
 for(const q of roots){
  const sum=c=>[...q].reduce((a,b)=>a+(b===c?1:b===c.toUpperCase()?-1:0),0)
  const t=mod(sum('b')*sum('a')**3)
  m[t]=mod(m[t]+wt(q))
 }
 assert.deepEqual(m,Array.from({length:5},(_,t)=>mod([3,0,1,0][i]+3*t)))
}
