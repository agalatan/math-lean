// Burnside-Collision/Module.mjs
// Linear consequences on the derived module of a metabelian exponent-five image.
import {alphabet, inv, inverse, norm, weight, lab, rels, U} from './Index25.mjs'
import assert from 'node:assert/strict'
const go=(i,c)=>(i+weight(c)+5)%5
const mark=w=>[...w].map(c=>alphabet.indexOf(c)%5+(c===c.toUpperCase()?5:0))
function lift(i,w){
  const z=i,out=[]
  for(const c of w){out.push(lab(i,c));i=go(i,c)}
  assert.equal(z,i)
  return out.join('')
}
const mon=['']
for(let i=0;i<mon.length;i++)if(mon[i].length<3)for(let j=0;j<5;j++)
  if(!mon[i]||mon[i].at(-1)<=j)mon.push(mon[i]+j)
const idx=new Map(mon.map((m,i)=>[m,i]))
const l=mon.length,n=10*l
const mul=Array.from({length:5},(_,i)=>Array.from({length:n},(_,j)=>{
  const m=mon[j%l]
  return m.length===3?-1:j-j%l+idx.get([...m+i].sort().join(''))
}))
const base=(j,i)=>{assert(j>i);return (j*(j-1)/2+i)*l}
function collect(w){
  const g=new Uint8Array(5),v=new Uint8Array(n)
  function append(i){
    const row=mul[i]
    for(let k=n-1;k>=0;k--)if(v[k]&&row[k]>=0)v[row[k]]=(v[row[k]]+v[k])%5
    // Swap the final i to the left through the normal word.
    const tail=[0]
    for(let j=4;j>i;j--)for(let h=0;h<g[j];h++){
      const b=base(j,i)
      for(const k of tail)v[b+k]=(v[b+k]+1)%5
      for(let t=tail.length-1;t>=0;t--)if(mul[j][tail[t]]>=0)tail.push(mul[j][tail[t]])
    }
    g[i]=(g[i]+1)%5
  }
  for(const i of mark(w))for(let j=0;j<(i>=5?4:1);j++)append(i%5)
  assert(g.every(x=>!x),w.slice(0,100))
  return v
}
const basis=[]
let rank=0
function add(v,test=false){
  for(let i=0;i<n;i++)if(v[i]){
    if(!basis[i]){
      if(test)return false
      const c=[0,1,3,2,4][v[i]]
      for(let j=i;j<n;j++)v[j]=v[j]*c%5
      basis[i]=v;rank++
      for(const p of mul){
        const z=new Uint8Array(n)
        for(let j=i;j<n;j++)if(p[j]>=0)z[p[j]]=v[j]
        add(z)
      }
      return true
    }
    const c=5-v[i],b=basis[i]
    for(let j=i;j<n;j++)v[j]=(v[j]+c*b[j])%5
  }
  return true
}
const comm=(a,b)=>inverse(a)+inverse(b)+a+b
const target=[comm(comm('c','d'),'c'),comm(comm('c','d'),'d'),comm('Cd','De'),comm('c','d')]
function report(tag){console.log(tag,n-rank,target.map(w=>add(collect(w),true)))}
for(let j=2;j<5;j++)for(let i=1;i<j;i++)for(let h=0;h<i;h++){
  const v=new Uint8Array(n)
  v[mul[h][base(j,i)]]=1;v[mul[i][base(j,h)]]=4;v[mul[j][base(i,h)]]=1
  add(v)
}
for(let i=0;i<5;i++)add(collect(lift(0,U[i])+inv(alphabet[i])))

for(let i=1;i<3125;i++){
  const t=i.toString(5).padStart(5,'0').split('').map(Number)
  if(t.find(x=>x)!==1)continue
  add(collect(t.map((m,i)=>alphabet[i].repeat(m)).join('').repeat(5)))
}

const R=[...rels,norm('aD',2),norm('ac',1),norm('aC',1),norm('ad',2)]
for(const w of R)for(let i=0;i<5;i++)add(collect(lift(i,w)))
assert.equal(rank,538)
for(const w of target.slice(0,3))assert(add(collect(w),true))
report('The thirteen norms')
