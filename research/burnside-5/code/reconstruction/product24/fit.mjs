// product24/fit.mjs
import fs from 'node:fs'
import {mod,least,one,unit,x,y,word,power,ly,labels,Lyndon,idx,Z,residue,words,Ix,project,target,root,fifth,logarithm,log,plus,rep,Echelon,pitch,basis,slopes,fromWord,mul} from './support.mjs'
let m=new Echelon(),rows=[]
const p=process.argv[2]||'site'
for(const [s,t,b,active] of JSON.parse(fs.readFileSync(p+'.json'))){
 const a=fromWord(s)
 for(const [j,n] of b.entries())if(n)a.push(j<12?[pitch[j],least(n)]:[j===12?"x":"y",5*least(n)])
 rows.push({a,t,s,active})
}
const calc=R=>R.map(({a,t})=>rep(a,t))
const product=R=>calc(R).reduce((p,w)=>{
 const rr=fifth(root(w));rr[1]=1;return mul(p,rr)
},unit)
const now=product(rows)
const goal=project(residue.map((v,i)=>mod(v-now[i])))
const R=rows.map(({a})=>root(a)),P=R.map(fifth)
for(let d=9;d>=6;d--){
 for(let [j,row] of rows.entries()){
  if(!row.active)continue
  if(d===9&&rows.slice(0,j).some(({s})=>s===row.s))continue
  for(let w of labels(d)){
    const v=fifth(mul(R[j],Lyndon(w)))
    m.insert([j,w],Uint8Array.from(Ix,i=>mod((v[i]-P[j][i])*row.t)))
  }
 }
 console.log('stage',d,m.rank,m.solve(goal).w)
}
const {e,w,terms,rank}=m.solve(goal)
console.log("res",e,w,rank,terms.length)
if(e>=0)throw Error("inconsistent Lyndon equations")
for(let [[j,w],t] of terms)rows[j].a.push([w,t])
const clash=product(rows).map((v,i)=>mod(v-residue[i]))
console.log("direct mismatch",clash.findIndex(Boolean),clash.filter(Boolean).length)
const first=calc(rows)
console.log('first',first.length)
if(clash.some(Boolean))throw Error("mod-five check failed")
fs.writeFileSync(p+'seed.json',JSON.stringify({Z,first}))
