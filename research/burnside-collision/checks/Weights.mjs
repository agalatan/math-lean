// Burnside-Collision/Weights.mjs
// These formulas just construct two permutations. All required properties are checked directly.
import assert from 'node:assert/strict'
import {gunzipSync} from 'node:zlib'
import fs from 'node:fs'
const load = name => JSON.parse(fs.readFileSync(new URL(name,import.meta.url)))
const data = load('meta.json')
const n=5**8, ch='yxYX', inv=c=>ch[(2+ch.indexOf(c))%4]
const act=Object.fromEntries([...ch].map(c=>[c,new Int32Array(n)]))
const h={21:[3],31:[4],32:[5],41:[6],42:[7,8,8],43:[8,8,8],51:[7],62:[8,8,8],71:[8]}
for(let k=0;k<n/5;k++)for(let i=1;i<=2;i++){
  const a=[0,...k.toString(5).padStart(7,'0').split('').reverse().map(Number),0]
  function insert(i){
    const row=[]
    for(let j=i+1;j<=8;j++)for(let l=0;l<a[j];l++)row.push(j,...(h[10*j+i]??[]))
    a[i]=(a[i]+1)%5; a.fill(0,i+1)
    for(const j of row) if(j>=8)a[j]=(a[j]+1)%5;else if(!a.slice(j+1).some(Boolean)) a[j]=(a[j]+1)%5;else insert(j)
  }
  insert(i)
  let z=0;for(let j=8;j>=1;j--)z=z*5+a[j]
  for(let m=0;m<5;m++){let t=k+m*(n/5),s=(z+m*(n/5))%n
    act[ch[i-1]][t]=s;act[ch[i+1]][s]=t
  }
}
for(const c of ch)for(let k=0;k<n;k++)assert.equal(act[inv(c)][act[c][k]],k)
const targets=['second42','text42','k1','targetText']
function score(w,step,t,weights){
  let s=0
  for(const c of w){
    const j=ch.indexOf(c)
    const v=step[j][t]
    s+=j<2?weights[2*t+j]:-weights[2*v+j-2]
    t=v
  }
  assert.equal(t,0)
  return s
}
for(const dict of ['S','roots33']){
  for(const key of targets){
    if(dict==='roots33'&&key!=='k1')continue
    const mode = key==='k1'?'d':'s'
    const step = [...(mode==='s'?'xyXY':'yxYX')].map(c=>act[c])
    const weights=new Float64Array(2*n)
    const buf=gunzipSync(fs.readFileSync(new URL('certs/'+dict+'-'+key+'.bin.gz',import.meta.url)))
    assert.equal(buf.length,8*n)
    for(let i=0;i<2*n;i++)weights[i]=buf.readInt32LE(4*i)
    const gain=score(data.words[key],step,0,weights)
    let cap=0
    const pos=new Int32Array(n), total=new Float64Array(n)
    for(const root of data[dict]){
      assert(/^[xyXY]{1,10}$/.test(root))
      for(let i=0;i<n;i++){pos[i]=i;total[i]=0}
      for(const c of root){
        const j=ch.indexOf(c),p=step[j],bit=j%2
        if(j<2){
          for(let i=0;i<n;i++){const t=pos[i];total[i]+=weights[2*t+bit];pos[i]=p[t]}
        }else{
          for(let i=0;i<n;i++){const t=pos[i]=p[pos[i]];total[i]-=weights[2*t+bit]}
        }
      }
      for(let i=0;i<n;i++){
        let j=i,val=0
        for(let q=0;q<5;q++){val+=total[j];j=pos[j]}
        assert.equal(j,i)
        cap=Math.max(cap,Math.abs(val))
      }
    }
    assert(cap>0&&gain>0&&data.words[key].length<=100)
    const width=Math.ceil(gain/cap)
    assert((width-1)*cap<gain&&width*cap>=gain)
    console.log(dict,key,gain,cap,width)
  }
}
