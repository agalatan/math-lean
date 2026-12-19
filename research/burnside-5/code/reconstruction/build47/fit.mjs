// build47/fit.mjs
// Recompute the signed high insertions over F_5 by differentiating each
// fifth power. Only one insertion can contribute through degree fourteen.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {mod,least,one,unit,power,fromWord,rep,pitch,labels,words,Ix,root,fifth,residue,mul,Lyndon,project,plus,Z} from './support.mjs'
const data=JSON.parse(readFileSync('low.json','utf8'))
const C=data.map(([s,t,r])=>{
 const row=fromWord(s)
 for(const [j,h] of r.entries())if(h)row.push(j<12?[pitch[j],least(h)]:[j===12?'x':'y',5*least(h)])
 const a=root(row),q=fifth(a)
 const q2=mul(q,q)
 const f=q.map((v,i)=>mod(v*t+t*(t-1)/2*q2[i]))
 return {row,a,s,t,r,f}
})
const partial=C.reduce((p,{f})=>plus(p,mul(p,f),1),unit)
const target=project(plus(residue,partial,-1))
const eq=words.length
assert.equal(eq,2530)
const D=Int8Array.from(words,w=>w.length)
const I=Uint16Array.from(Ix)
const start=Array.from({length:15},(_,d)=>words.findIndex(w=>w.length>=d))
const catalog=[]
for(let d=10;d>=6;d--){
 for(const w of labels(d))catalog.push([d,w,Lyndon(w)])
 if(d===10)catalog.push([d,'xy5',power(Lyndon('xy'),5)])
}
// If R = 1+u and the inserted bracket is 1+v, the first variation
// of R^5 is sum_i (u^i + u^(i+1)) v u^(4-i).  Higher terms cost ≥ 15.
// Evaluate only at Lyndon coordinates, splitting each binary word.
function variation(powers,v,d,t){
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
  ans[j]=mod(t*z)
 }
 // Other fifth powers and signed binomial cross terms cost at least 5+10.
 return ans
}
const cols=[],keys=[],seen=new Set()
for(const [i,{a,s,t,r}] of C.entries()){
 const powers=[one],u=a.slice();u[1]=0
 for(let k=1;k<=5;k++)powers.push(mul(powers.at(-1),u))
 for(const [d,w,v] of catalog){
  const k=[s,w,...r.slice(0,({10:0,9:1,8:3,7:6,6:14})[d])].join(',')
  if(seen.has(k))continue
  seen.add(k)
  cols.push(variation(powers,v,d,t))
  keys.push([i,w])
 }
}
const m=cols.length
cols.push(target)
const mat=Array.from({length:eq},(_,j)=>Uint8Array.from(cols,v=>v[j]))
const piv=[]
for(let j=0;j<m;j++){
 const i=piv.length
 let a=i
 while(a<eq&&!mat[a][j])a++
 if(a===eq)continue
 ;[mat[i],mat[a]]=[mat[a],mat[i]]
 const z=mat[i],inv=[0,1,3,2,4][z[j]]
 if(inv!==1)for(let k=j;k<=m;k++)z[k]=z[k]*inv%5
 for(let b=0;b<eq;b++)if(b!==i&&mat[b][j]){
  const v=mat[b],q=5-v[j]
  for(let k=j;k<=m;k++)v[k]=(v[k]+q*z[k])%5
 }
 piv.push(j)
}
console.log(m,'columns, rank',piv.length)
for(let j=piv.length;j<eq;j++)assert.equal(mat[j][m],0)
let count=0
for(const [i,j] of piv.entries()){
 const v=least(mat[i][m])
 if(!v)continue
 const [k,w]=keys[j]
 C[k].row.push(w==='xy5'?['xy',5*v]:[w,v])
 count++
}
const first=C.map(({row,t})=>rep(row,t))
const now=first.reduce((p,r)=>plus(p,mul(p,fifth(root(r))),1),unit)
assert.deepEqual(now,residue)
console.log(count,'insertions,',first.length,'roots. All mod-five coordinates agree.')
writeFileSync('seed.json',JSON.stringify({Z,first}))
