// build16/columns.mjs
// Input low.json with records [representative, signed multiplier, 23 digits].
// Contributions are to the ordered product.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {mod,least,one,unit,power,rep,labels,words,Ix,root,fifth,residue,mul,Lyndon,project,plus,Z,basisRow,undo} from './support.mjs'
const raw=JSON.parse(readFileSync('low.json','utf8'))
const C=undo(raw).map(([s,t,r])=>({s,t,r,a:root(basisRow(s,r))}))
let partial=unit.slice()
for(const c of C){
 const {a,t}=c
 const q=fifth(a),q2=mul(q,q),q3=mul(q2,q)
 const f=q.map((v,i)=>mod(v*t+t*(t-1)/2*q2[i]+t*(t-1)*(t-2)/6*q3[i]))
 c.pre=partial.slice(0,64)
 c.post=partial.slice(0,64)
 for(let i=32;i<64;i++){
  c.pre[i]=mod(c.pre[i]+3*(t-1)*q[i])
  c.post[i]=mod(-c.post[i]-3*(t+1)*q[i])
 }
 partial=plus(partial,mul(partial,f),1)
}
const target=project(plus(residue,partial,-1))
for(let j=2;j<2<<10;j++)assert.equal(partial[j],residue[j])
const eq=words.length
console.log("coordinates",eq)
const D=Int8Array.from(words,w=>w.length)
const I=Uint32Array.from(Ix)
const start=Array.from({length:17},(_,d)=>words.findIndex(w=>w.length>=d))
const catalog=[]
for(let d=12;d>=7;d--){
 for(const w of labels(d))catalog.push([d,w,Lyndon(w)])
 if(d===10)catalog.push([d,'xy5',power(Lyndon('xy'),5)])
}
// If R = 1+u and the inserted bracket is 1+v, the first variation
// of R^5 is sum_i (u^i + u^(i+1)) v u^(4-i).
function variation(powers,v,d,t,pre,post){
 const ans=new Uint8Array(eq)
 for(let j=start[d+4];j<eq;j++){
  const n=D[j],w=I[j]
  let z=0
  for(let i=0;i<5;i++){
   const A=powers[i],B=powers[i+1],E=powers[4-i]
   for(let l=i;l<=n-d-4+i;l++){
    const u=w>>(n-l),a=A[u]+B[u]
    if(!a)continue
    for(let r=4-i;r<=n-d-l;r++){
     const x=1<<r,y=1<<(n-l-r)
     z+=a*v[y+((w>>r)&(y-1))]*E[x+(w&(x-1))]
    }
   }
  }
  if(n===16 && d===7){
   for(let i=0;i<5;i++){
    const l=i+5,r=4-i
    z+=pre[w>>>11]*powers[i][(1<<i)+((w>>>(11-i))&((1<<i)-1))]*v[128+((w>>>r)&127)]*powers[r][(1<<r)+(w&((1<<r)-1))]
    z+=powers[i][w>>>(16-i)]*v[128+((w>>>(r+5))&127)]*powers[r][(1<<r)+((w>>>5)&((1<<r)-1))]*post[32+(w&31)]
   }
  }
  ans[j]=mod(t*z)
 }
 return ans
}
const cols=[],keys=[],seen=new Set()
for(const [i,{a,s,t,r}] of C.entries()){
 if(s==='cubic')continue
 const powers=[one],u=a.slice();u[1]=0
 for(let k=1;k<=5;k++)powers.push(mul(powers.at(-1),u))
 for(const [d,w,v] of catalog){
  if(s==='0'&&d>7)continue
  const k=[s,w,d===7?i:0,...r.slice(0,s==='0'?0:({12:0,11:1,10:3,9:6,8:14,7:23})[d])].join(',')
  if(seen.has(k))continue
  seen.add(k)
  cols.push(variation(powers,v,d,t,C[i].pre,C[i].post))
  keys.push([i,w])
 }
}
const baseCount=cols.length
const m=cols.length
console.log(C.length,'low roots,',m,'ordered insertion columns,',eq,'Lyndon equations')
cols.push(target)
import {openSync,writeSync,closeSync} from "node:fs"
const fd=openSync('cols.bin','w')
for(const x of cols)writeSync(fd,x)
closeSync(fd)
writeFileSync('matrix.json',JSON.stringify({eq,m,baseCount,keys,rows:C.map(({s,t,r})=>[s,t,r])}))
