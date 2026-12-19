// Burnside-Shift/Links.mjs
import assert from 'node:assert/strict'
import fs from 'node:fs'
const flip=c=>String.fromCharCode(c.charCodeAt(0)^32)
const inverse=w=>[...w].reverse().map(flip).join('')
function reduce(w){
  const z=[]
  for(const c of w){
    if(z.at(-1)===flip(c))z.pop()
    else if(z.at(-1)===c&&z.at(-2)===c){z.pop();z.pop();z.push(flip(c),flip(c))}
    else z.push(c)
  }
  return z.join('')
}
const comm=(a,b)=>reduce(inverse(a)+inverse(b)+a+b)
const p=comm('y','x'),q=comm(p,'x')
const mark=[ 'y',comm(p,'y'), ...[2,3,4].map(i=>reduce('X'.repeat(i)+q+'x'.repeat(i))) ]
const expand=w=>reduce([...w].map(c=>{const z=mark['abcde'.indexOf(c.toLowerCase())];return c>='a'?z:inverse(z)}).join(''))
const {levels,P}=JSON.parse(fs.readFileSync('radius'+process.argv[2]+'.json'))
const labels=new Map(),entries=[],buckets=Array.from({length:125},()=>[])
for(const l of levels){
  for(const [w,i] of l)for(const [v,j] of l){
    const t=reduce(inverse(w)+v)
    if(labels.has(t)){assert.equal(labels.get(t).id,P[i][j]);continue}
    const e={id:P[i][j],i:entries.length,t,s:expand(t)}
    entries.push(e);labels.set(t,e);buckets[e.id].push(e)
  }
}
console.log('difference classes',entries.length,'R pairs',buckets.reduce((s,t)=>s+t.length*(t.length-1)/2,0), 'pure',entries.filter(e=>!/[abe]/i.test(e.t)).length)
fs.writeFileSync('classes'+process.argv[2]+'.txt',entries.map(({id,t,s})=>[id,t||'-',s||'-'].join(' ')).join('\n')+'\n')
