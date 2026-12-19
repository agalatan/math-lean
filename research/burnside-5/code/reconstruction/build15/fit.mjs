// build15/fit.mjs
// Input low.json with records [representative, signed multiplier, 23 digits].
// --toy uses the identity target. --ordered suppresses the suffix correction.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {mod,least,one,unit,power,rep,labels,words,Ix,root,fifth,residue,mul,Lyndon,project,plus,Z,basisRow,undo} from './support.mjs'
const args=process.argv.slice(2).filter(s=>!s.startsWith('--'))
const toy=process.argv.includes('--toy')
const desired=toy?unit:residue
const data=JSON.parse(readFileSync(args[0]??'low.json','utf8'))
const work=process.argv.includes('--ordered')?data:undo(data)
const C=work.map(([s,t,r])=>{
 const row=basisRow(s,r)
 const a=root(row),q=fifth(a)
 const q2=mul(q,q),q3=mul(q2,q)
 const f=q.map((v,i)=>mod(v*t+t*(t-1)/2*q2[i]+t*(t-1)*(t-2)/6*q3[i]))
 return {row,a,s,t,r,f}
})
const partial=C.reduce((p,{f})=>plus(p,mul(p,f),1),unit)
const target=project(plus(desired,partial,-1))
for(let j=2;j<2<<10;j++)assert.equal(partial[j],desired[j],'mismatch below insertion range at '+j)
const eq=words.length
assert.equal(eq,4712)
const D=Int8Array.from(words,w=>w.length)
const I=Uint16Array.from(Ix)
const start=Array.from({length:16},(_,d)=>words.findIndex(w=>w.length>=d))
const catalog=[]
for(let d=11;d>=7;d--){
 for(const w of labels(d))catalog.push([d,w,Lyndon(w)])
 if(d===10)catalog.push([d,'xy5',power(Lyndon('xy'),5)])
}
// If R = 1+u and the inserted bracket is 1+v, the first variation
// of R^5 is sum_i (u^i + u^(i+1)) v u^(4-i).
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
 return ans
}
const cols=[],keys=[],seen=new Set()
for(const [i,{a,s,t,r}] of C.entries()){
 if(s==='cubic')continue
 const powers=[one],u=a.slice();u[1]=0
 for(let k=1;k<=5;k++)powers.push(mul(powers.at(-1),u))
 for(const [d,w,v] of catalog){
  if(s==='0'&&d>7)continue
  const k=[s,w,...r.slice(0,s==='0'?0:({11:0,10:1,9:3,8:6,7:14})[d])].join(',')
  if(seen.has(k))continue
  seen.add(k)
  cols.push(variation(powers,v,d,t))
  keys.push([i,w])
 }
}
const m=cols.length
console.log(C.length,'low roots,',m,'ordered insertion columns,',eq,'Lyndon equations')
cols.push(target)
const n4=(m+4)>>>2
const mat=Array.from({length:eq},(_,j)=>{
 const row=new Uint8Array(4*n4)
 for(let k=0;k<=m;k++)row[k]=cols[k][j]
 return row
})
cols.length=0
// Four F_5 digits in the four bytes of one word. All byte sums are
// at most 8, so the high bit after adding 123 records the test >= 5
// without any carry across bytes. No floating-point approximation.
const packed=mat.map(a=>new Uint32Array(a.buffer))
const multiples=Array.from({length:5},()=>new Uint32Array(n4))
function reduceBytes(s){
 return s-5*(((s+0x7b7b7b7b)&0x80808080)>>>7)
}
const piv=[]
for(let j=0;j<m;j++){
 const i=piv.length
 let a=i
 while(a<eq&&!mat[a][j])a++
 if(a===eq)continue
 ;[mat[i],mat[a]]=[mat[a],mat[i]]
 ;[packed[i],packed[a]]=[packed[a],packed[i]]
 const z=mat[i],inv=[0,1,3,2,4][z[j]]
 if(inv!==1)for(let k=j;k<=m;k++)z[k]=z[k]*inv%5
 let ready=false
 const pos=j>>>2
 for(let b=i+1;b<eq;b++)if(mat[b][j]){
  if(!ready){
   multiples[1]=packed[i]
   const [_,z1,z2,z3,z4]=multiples
   for(let k=pos;k<n4;k++){
    const h=z1[k]
    z2[k]=reduceBytes(h+h)
    z3[k]=reduceBytes(h+z2[k])
    z4[k]=reduceBytes(z2[k]+z2[k])
   }
   ready=true
  }
  const v=packed[b],u=multiples[5-mat[b][j]]
  for(let k=pos;k<n4;k++)v[k]=reduceBytes(v[k]+u[k])
 }
 piv.push(j)
}
console.log('rank',piv.length)
for(let j=piv.length;j<eq;j++)assert.equal(mat[j][m],0,'inconsistent insertion system at row '+j)
const sol=new Int8Array(m)
for(let i=piv.length-1;i>=0;i--){
 let v=mat[i][m]
 for(let j=i+1;j<piv.length;j++)v-=mat[i][piv[j]]*sol[piv[j]]
 sol[piv[i]]=least(v)
}
let count=0
for(const j of piv){
 const v=sol[j]
 if(!v)continue
 const [k,w]=keys[j]
 C[k].row.push(w==='xy5'?['xy',5*v]:[w,v])
 count++
}
const first=C.map(({row,t})=>rep(row,t))
const now=first.reduce((p,r)=>plus(p,mul(p,fifth(root(r))),1),unit)
assert.deepEqual(now,desired)
console.log(count,'insertions,',first.length,'roots. All mod-five coordinates agree.')
writeFileSync(args[1]??'seed.json',JSON.stringify({Z:toy?'':Z,first}))
