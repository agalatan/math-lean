// burnside-5/tools/PowerTwists.mjs
import assert from "node:assert/strict"
import { rows } from './hww.mjs'
const table=Array.from({length:35},()=>Array(35).fill([]))
for(const [[j,i],w] of rows)table[j][i]=w
function append(v,i){
  v[i]=(v[i]+1)%5
  let j=i+1
  while(j<=34&&(!v[j]||!table[j][i].length))j++
  if(j>34)return
  const t=v.slice()
  v.fill(0,j)
  for(;j<=34;j++)for(let r=0;r<t[j];r++){
    append(v,j)
    for(const z of table[j][i])append(v,z)
  }
}
function mul(...vs){
  const u=new Uint8Array(35),w=[]
  for(const v of vs)for(const i of v)append(u,i)
  for(let j=1;j<=34;j++)for(let i=0;i<u[j];i++)w.push(j)
  return w
}
const pow=(u,n)=>mul(...Array(n).fill(u)),inv=u=>pow(u,4)

// T_k(x,y) conjugates both entries of T(x,y) by x^k on the left.
const x = [1], y = [2]
for (let k=0;k<5;k++) {
  let a=x,b=y
  const period=k===1 ? 100 : 20
  for (let i=1;i<=period;i++) {
    const d=pow(a,k), D=inv(d)
    ;[a,b]=[mul(d,pow(mul(a,b),2),D),mul(d,pow(b,2),D)]
    if (i===20 && k===1) {
      assert.equal(mul(a,inv(x))[0],27)
      assert.equal(mul(b,inv(y))[0],28)
    }
    const back=a.length===1 && b.length===1 && a[0]===1 && b[0]===2
    assert.equal(back,i===period)
  }
  console.log('k =', k, 'marked period', period)
}
