// product24/group.mjs
import assert from "node:assert/strict"
import fs from "node:fs"
const data=JSON.parse(fs.readFileSync(new URL("q104.json",import.meta.url)))
const n=104,t=17
const tab=Array.from({length:n+1},()=>Array(n+1).fill([]))
for(const [[a,b],v] of [...data.rows,...data.powers])tab[a][b]=v
const wt=[0,1,1]
for(let [a,b] of data.defs)wt.push(wt[a]+wt[b])
for(const [[a,b],v] of data.rows){
 assert(v.every(k=>k>a&&wt[k]>=wt[a]+wt[b]))
}
for(let i=t+1;i<=n;i++){
 if(i!==57&&i!==58)assert.equal(tab[i][0].length,0)
 for(let j=t+1;j<i;j++)assert.equal(tab[i][j].length,0)
}
const unit=()=>new Int32Array(n+1)
const g=i=>{const a=unit();a[i]=1;return a}
function norm(u){
 for(let i=t+1;i<=n;i++)if(u[i]>=5){
  const q=(u[i]/5)|0;u[i]%=5
  for(let j of tab[i][0])u[j]+=q
 }
 return u
}
function act(u,i){
 let w=u.slice()
 for(let j=t+1;j<=n;j++)if(u[j])for(let h of tab[j][i])w[h]+=u[j]
 return norm(w)
}
function addtail(u,v){for(let j=t+1;j<=n;j++)u[j]+=v[j];return norm(u)}
// The digits after index 17 commute. A suffix of the first 17
// digits is conjugated lazily, then stored using its base-five index.
// The conjugated tail of commuting digits is appended separately.
const cache=Array.from({length:t+1},()=>new Map())
function append(u,i){
 if(i>t){u[i]++;return norm(u)}
 let q=0
 for(let j=t;j>i;j--)q=5*q+u[j]
 let c=cache[i].get(q)
 if(!c){
  c=unit()
  for(let j=i+1;j<=t;j++)for(let k=0;k<u[j];k++){
    append(c,j)
    for(let h of tab[j][i])append(c,h)
  }
  cache[i].set(q,c)
 }
 let d=++u[i],w=act(u,i)
 for(let j=i+1;j<=t;j++)w[j]=c[j]
 addtail(w,c)
 if(d>=5){
  w[i]=0;let a=unit()
  for(let h of tab[i][0])append(a,h)
  for(let j=i+1;j<=t;j++)for(let k=0;k<w[j];k++)append(a,j)
  addtail(a,w)
  for(let j=i+1;j<=n;j++)w[j]=a[j]
 }
 u.set(w)
 return u
}
function prod(u,v){let a=u.slice();for(let i=1;i<=t;i++)for(let k=0;k<v[i];k++)append(a,i);return addtail(a,v)}
function inv(u){let w=u.slice(),a=unit();for(let i=1;i<=n;i++)if(w[i])for(let k=w[i];k<5;k++){append(w,i);append(a,i)}return a}
function pw(u,p){
 p=BigInt(p)
 if(p<0n)return pw(inv(u),-p)
 let a=unit()
 while(p){if(p%2n)a=prod(a,u);p/=2n;if(p)u=prod(u,u)}
 return a
}
const conj=(u,v)=>prod(inv(v),prod(u,v))
const br=(u,v)=>prod(inv(prod(v,u)),prod(u,v))
const x=g(1),y=g(2),X=inv(x),Y=inv(y)
const gen={x,y,X,Y}
const word=w=>[...w].reduce((u,c)=>prod(u,gen[c]),unit())
const show=u=>Array.from(u).flatMap((a,i)=>a?[i+':'+a]:[]).join(' ')
export {wt,g,unit,prod,inv,pw,conj,br,x,y,X,Y,word,show,tab,data}
