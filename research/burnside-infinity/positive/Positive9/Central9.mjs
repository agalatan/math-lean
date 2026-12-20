import assert from 'node:assert/strict'
import {resolve} from 'node:path'
const {coords}=await import(resolve(process.argv[2]))
const u='bbbaabbbababbbaabbbababbaaabbababb', v='ababbaaabbababbbaabbbababbbaa'
const vector=s=>[...coords([...s].map(c=>({a:'x',b:'y',A:'X',B:'Y'})[c]).join(''))].map(Number)
const target=vector(u+[...v].reverse().join('').toUpperCase())
console.log('UV⁻¹',target.join(''))
const rows=new Map(), rank=()=>rows.size
function residual(c){
 const v=c.slice()
 for(let i=0;i<33;i++)if(v[i]&&rows.has(i)){
  const t=rows.get(i), f=5-v[i]
  for(let j=i;j<33;j++)v[j]=(v[j]+f*t[j])%5
 }
 return v
}
function insert(c){
 const v=residual(c)
 const i=v.findIndex(x=>x)
 if(i===-1)return false
 const inv=[0,1,3,2,4][v[i]]
 rows.set(i,v.map(x=>x*inv%5))
 return true
}
const E=[]; assert.equal(target.join(''),'243204443430114400424103312314433')
for(let k=1;k<=9;k++) {
 const batch=[]
 for(let a=0;a<2**k;a++){
  const r=a.toString(2).padStart(k,'0').replaceAll('0','a').replaceAll('1','b')
  let necklace=true
  for(let j=1;j<k;j++)if(r>=r.slice(j)+r.slice(0,j))necklace=false
  if(!necklace)continue
  const p=vector(r.repeat(5)), c=residual(p)
  if(k===9&&c.some(Boolean))E.push([r,c.join('')])
  console.log("vec",r,p.join(""))
  batch.push([r,p])
 }
 if(k===9){
  const keep=[...Array(33).keys()].filter(i=>!rows.has(i))
  assert.deepEqual(keep,[26,27,29,30,31,32])
  const forms=keep.map(i=>[...Array(33).keys()].map(j=>residual(Array.from({length:33},(_,k)=>Number(k===j)))[i]).join(''))
  console.log(JSON.stringify({w:residual(target).join(''),E,keep,forms}))
 }
 const base=[]
 for(const [w,p]of batch)if(insert(p))base.push(w)
 console.log(k,batch.length,rank(),residual(target).join(''),base.join(' '))
 if(rank()===33)break
}

assert.equal(rank(),33)
