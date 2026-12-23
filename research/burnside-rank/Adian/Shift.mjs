import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import assert from 'node:assert/strict'
const path=pathToFileURL(resolve(process.argv[2],"research/burnside-pentagon/collect.mjs"))
const {extend}=await import(path)
const rel=JSON.parse(readFileSync(new URL("hww.json",path),"utf8"))
const tail=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [[j,i],list] of rel)tail[j][i]=list
const t=readFileSync(process.argv[3],"utf8").trim().split(/\s+/).map(Number)
assert.equal(t.length,12500)
const id=Array.from({length:3125},(_,i)=>i*5)
const gen=j=>id.map((_,i)=>t[4*i+2*j]*5+t[4*i+2*j+1])
function compose(...arr){
  return arr.reduce((v,w)=>v.map(x=>{
    const a=w[Math.floor(x/5)]
    return a-a%5+(a+x)%5
  }),id)
}
function inv(v){
  const z=[]
  v.forEach((v,i)=>{z[Math.floor(v/5)]=5*i+(5-v%5)%5})
  assert.deepEqual(compose(v,z),id)
  return z
}
const P=extend(gen(0),gen(1),(a,b)=>compose(inv(a),inv(b),a,b))
let bad=[],nonzero=[]
for(let j=1;j<=34;j++){
  function check(v,k){
    const c=v[0]
    if(c>=5||!v.every((x,j)=>x===5*j+c))bad.push(k)
    else if(c)nonzero.push([k,c])
  }
  check(compose(...Array(5).fill(P[j])),j)
  for(let i=1;i<j;i++) {
    const v=compose(P[j],P[i])
    const w=compose(P[i],P[j],...tail[j][i].map(k=>P[k]))
    check(compose(v,inv(w)),j+'_'+i)
  }
}
assert.equal(bad.length,0)
assert(nonzero.every(([k,c])=>String(k).includes("_")))
console.log("active",P.slice(1).map((v,i)=>v.some((x,j)=>x!==5*j)?i+1:0).filter(Boolean).join(" "))
console.log("bad",bad.length,bad.slice(0,20))
console.log("shifts",JSON.stringify(nonzero))
function mass(g){
  let a=0
  for(let i=0;i<5;i++)for(const j of g){
    const t=P[j][Math.floor(a/5)]
    a=t-t%5+(a+t)%5
  }
  assert(a<5)
  return a
}
const profile=new Map(),sq=new Set(),cols=new Set()
function kernel(w){
 let t=mass(w)
 let d=[]
 for(let i=6;i<=34;i++){
   d[i]=mass([...w,i])-t
   if(d[i])cols.add(i)
   for(let j=6;j<=i;j++){
     let z=(mass([...w,i,j])-t-d[i]-d[j]+15)%5
     if(z)sq.add(j+'_'+i)
   }
 }
 return [t,...[6,7,8,9,11,12].map(i=>(d[i]+5)%5)]
}
const points=[]
for(let h=0;h<3125;h++){
  let a=h%5,b=Math.floor(h/5)%5,w=[],u=h
  for(let i=1;i<=5;i++){w.push(...Array(u%5).fill(i));u=Math.floor(u/5)}
  let v=kernel(w),s=`${a}${b}`
  if(!profile.has(s))profile.set(s,[0,0,0])
  profile.get(s)[v.slice(1).some(Boolean)?2:v[0]?1:0]++
  assert.equal(v[3],2*a**3*b%5)
  points.push(v)
}
assert.deepEqual([...cols].sort((a,b)=>a-b), [6,7,8,9,11,12])
assert.equal(sq.size,0)
for(const [k,v] of profile)assert.deepEqual(v,k.includes("0")?[125,0,0]:[0,0,125])
console.log("nonconstant tail digits",Array.from(cols).sort((a,b)=>a-b).join(" "),"quadratic terms",sq.size)
for(const [k,v] of profile)console.log(k,v.join(" "))
const original=points.slice()
for(let i=0;i<5;i++){
  const stride=5**i
  for(let h=0;h<3125;h++)if(Math.floor(h/stride)%5===0) {
    const vs=[0,1,2,3,4].map(t=>points[h+t*stride])
    for(let d=1;d<=4;d++)points[h+d*stride]=vs[0].map((_,j)=>
       (5-vs.reduce((s,v,t)=>s+v[j]*t**(4-d),0)%5)%5)
  }
}
for(let j=0;j<7;j++){
  const terms=[]
  for(let i=0;i<3125;i++)if(points[i][j]){
    terms.push(String(points[i][j])+": "+i.toString(5).padStart(5,"0").split("").reverse().join(""))
  }
  console.log(j,terms.length,terms.join(", "))
}
for(let h=0;h<3125;h++){
  let a=h,p=[],v=Array(7).fill(0)
  for(let i=0;i<5;i++){p.push(a%5);a=Math.floor(a/5)}
  for(let t=0;t<3125;t++)if(points[t].some(Boolean)){
    let m=1,u=t
    for(let i=0;i<5;i++){m=m*p[i]**(u%5)%5;u=Math.floor(u/5)}
    v=v.map((z,j)=>(z+m*points[t][j])%5)
  }
  assert.deepEqual(v,original[h])
}
console.log("all polynomial coefficients verified")
