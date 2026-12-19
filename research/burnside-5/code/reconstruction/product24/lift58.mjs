// product24/lift58.mjs
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const n=14,N=2<<n
const one=Array(N).fill(0n);one[1]=1n
const len=Array.from({length:N},(_,i)=>31-Math.clz32(i))
function mul(a,b) {
 const o=Array(N).fill(0n)
 const I=[],J=[]
 for(let i=1;i<N;i++){if(a[i])I.push(i);if(b[i])J.push(i)}
 for(const i of I)for(const j of J){
  if(len[i]+len[j]>n)break
  const k=((i-1)<<len[j])+j
  o[k]+=a[i]*b[j]
 }
 return o
}
const x=one.slice(),y=one.slice();x[2]=y[3]=1n
const power=(a,k)=>{
 k=BigInt(k)
 if(k===1n)return a
 const v=a.slice();v[1]=0n
 let r=one.slice(),u=v,c=k
 for(let j=1;j<=n;j++){
  const i=u.findIndex(Boolean)
  if(i<0||!c)break
  for(let m=i;m<N;m++)if(u[m])r[m]+=u[m]*c
  if(j===1&&2*len[i]>n)break
  u=mul(u,v)
  c=c*(k-BigInt(j))/BigInt(j+1)
 }
 return r
}
const inv=a=>power(a,-1)
const gen={x,y,X:inv(x),Y:inv(y)}
const word=w=>[...w].reduce((a,c)=>mul(a,gen[c]),one)
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const labels=n=>Array.from({length:2**n},(_,i)=>i.toString(2).padStart(n,'0').replaceAll("0","x").replaceAll("1","y")).filter(ly)
const memo=new Map()
function Lyndon(w){
 if(memo.has(w))return memo.get(w)
 if(w.length===1)return gen[w]
 let i=1;while(!ly(w.slice(i)))i++
 const a=Lyndon(w.slice(0,i)),b=Lyndon(w.slice(i))
 const v=mul(b,a),d=mul(a,b)
 for(let i=1;i<N;i++)d[i]-=v[i]
 for(let i=N>>w.length;i<N;i++)v[i]=0n
 const u=mul(inv(v),d);u[1]=1n;memo.set(w,u);return u
}
const idx=w=>parseInt('1'+w.replaceAll('x','0').replaceAll('y','1'),2)
const Z="YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx"
const target=word(Z)
const tag=process.argv[2]
const {first}=JSON.parse(readFileSync(tag+"seed.json"))
const root=rows=>rows.reduce((r,[w,c])=>mul(r,power(Lyndon(w),c)),one)
const product=roots=>roots.reduce((r,h)=>mul(r,power(root(h),5)),one)
const partial=product(first)
let residual=mul(inv(partial),target)
for(let i=2;i<16384;i++)assert.equal(residual[i]%5n,0n)
const last=[]
let lastRoot=one
for(let d=1;d<=13;d++){
 let q=power(lastRoot,5),err=mul(inv(q),residual);console.log(d,err.slice(1<<d,2<<d).filter(a=>a%5n).length)
 for(let w of labels(d)){
   const k=idx(w),a=err[k];if(!a)continue
   assert.equal(a%5n,0n)
   last.push([w,String(a/5n)])
   const b=Lyndon(w);lastRoot=mul(lastRoot,power(b,a/5n))
   for(let j=1<<d;j<2<<d;j++)err[j]-=a*b[j]
 }
 assert(err.slice(2,2<<d).every(t=>!t))
}
const roots=[...first,last],P=mul(partial,power(lastRoot,5))
assert.deepEqual(P.slice(0,16384),target.slice(0,16384))
const miss=P.findIndex((a,j)=>a!==target[j])
assert(miss>=16384)
const error=[miss,(P[miss]-target[miss]).toString()]
console.log(roots.length,"factors through class thirteen, last root terms",last.length,"first difference from Z in degree fourteen",error)
console.log(last.slice(0,10))
writeFileSync(tag+"lift.json",JSON.stringify({Z,roots,error},null,1)+'\n')
