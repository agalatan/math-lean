// Burnside-Collision/Lamp.mjs
// Test all homomorphisms to F5[z]/z^4 semidirect C5, with action 1+z.
import {alphabet, inv, inverse, norm, weight, lab, rels, U} from './Index25.mjs'
import assert from 'node:assert/strict'
const go=(i,c)=>(i+weight(c)+5)%5
const mark=w=>[...w].map(c=>alphabet.indexOf(c)%5+(c===c.toUpperCase()?5:0))
const labels=Array.from({length:50},(_,j)=>mark(lab(Math.floor(j/10),alphabet[j%10])))
function path(i,w){
  const z=i,out=[]
  for(const c of w){out.push(10*i+alphabet.indexOf(c));i=go(i,c)}
  assert.equal(z,i)
  return out
}
const bin=[[1,0,0,0],[1,1,0,0],[1,2,1,0],[1,3,3,1],[1,4,1,4]]
const ring=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>(i+j)%5))
const unit=[...alphabet].map((c,i)=>mark(c))
const comm=(a,b)=>inverse(a)+inverse(b)+a+b
const target=[comm(comm('c','d'),'c'),comm(comm('c','d'),'d')].map(mark)
const defaults=[...rels,norm("aD",2)]
const cases=new Set(defaults)
for(let i=0;i<5;i++)for(const c of alphabet)for(const d of ['',...alphabet])if(d!==inv(c))cases.add(norm(c+d,i))
const R=[...cases]
const systems=R.map(w=>[0,1,2,3,4].map(i=>path(i,w)))
const marker=U.map(w=>path(0,w))
const counts={}, unresolved=[]
function check(s){
  // Each object represents (sum P_i(z)*lamp_i, shift).
  const generators=unit.map(([j])=>{
    let v=new Uint8Array(20)
    const i=j%5,m=(j>=5?5-s[i]:s[i])%5
    if(j>=5)for(let k=0;k<4;k++)v[4*i+k]=(5-bin[m][k])%5
    else v[4*i]=1
    return [v,m]
  })
  function evaluate(w,letters=generators){
    const t=new Int32Array(20)
    let e=0
    for(const j of w){
      const [v,m]=letters[j],z=bin[e]
      for(let i=0;i<20;i+=4){
        t[i]+=v[i]
        t[i+1]+=v[i+1]+z[1]*v[i]
        t[i+2]+=v[i+2]+z[1]*v[i+1]+z[2]*v[i]
        t[i+3]+=v[i+3]+z[1]*v[i+2]+z[2]*v[i+1]+z[3]*v[i]
      }
      e=ring[e][m]
    }
    for(let i=0;i<20;i++)t[i]%=5
    return [t,e]
  }
  const basis=[]
  function spans([t,m],add){
    if(m)return false
    for(let k=0;k<4;k++){
      const row=new Uint8Array(20)
      for(let j=0;j<20;j++)if(j%4<=k)row[j]=t[j-j%4+k-j%4]
      for(let i=0;i<20;i++){
        if(!row[i])continue
        if(!basis[i]){
          if(!add)return false
          const c=[0,1,3,2,4][row[i]]
          for(let l=i;l<20;l++)row[l]=row[l]*c%5
          basis[i]=row;break
        }
        const c=5-row[i]
        for(let l=i;l<20;l++)row[l]=(row[l]+c*basis[i][l])%5
      }
    }
    return true
  }
  const edge=labels.map(w=>evaluate(w))
  const test=target.map(w=>evaluate(w))
  for(let i=0;i<5;i++)if(!spans(evaluate([...marker[i],50+5+i],[...edge,...generators]),true))return 0
  for(let k=0;k<systems.length;k++){
    for(const w of systems[k])if(!spans(evaluate(w,edge),true))return k+1
    if(test.every(v=>spans(v,false)))return k+1
  }
  unresolved.push(s.join(''))
  return -1
}
for(let i=1;i<3125;i++){
  const s=i.toString(5).padStart(5,'0').split('').map(Number)
  if(s.find(n=>n)!==1||!(s[2]||s[3]))continue
  const k=check(s);counts[k]=(counts[k]??0)+1
}
console.log({counts,unresolved:unresolved.slice(0,20),seed:defaults.length})
console.log('Last roots',Object.keys(counts).filter(k=>+k>0).map(k=>[k,R[k-1]]))
assert.equal(unresolved.length,0)
assert.equal(counts[10],3)
assert.equal(Object.values(counts).reduce((a,b)=>a+b),750)
