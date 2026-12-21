// codex-2f29, task #209. Next central layer after cost six.
// Positive collector and mixed overlaps adapted from Central.mjs.
import {h,tail} from '../../burnside-joint/code/Central.mjs'
import {pivots,types,select} from './Seven.mjs'
import assert from 'node:assert/strict'

// Null functional on the imposed fifth-power rows.
const linear=Array(33).fill(0)
let free=0
for(let i=32;i>=0;i--){
  const v=pivots.get(i)
  if(!v){linear[i]=1;free++;continue}
  linear[i]=(5-v.reduce((t,x,j)=>t+x*linear[j],0)%5)%5
}
assert.equal(free,1)
assert.equal(linear.join(''),'0'.repeat(32)+'1')
console.log('Last functional',linear.join(''))
const height=35, stride=height+1
const rules=Array.from({length:stride*stride},()=>[])
for(let i=1;i<=34;i++) for(let j=i;j<=34;j++){
  const t=i*stride+j,z=tail[i*35+j]
  const d=z.reduce((s,x,k)=>s+x*linear[k],0)%5
  rules[t]=[...h[i][j],...Array(d).fill(35)]
}
// Central formal errors, one per swap/power. A positive spelling collects
// in the base of order 5^35. The formal coordinates record rule counts.
function collect(w,initial=[]){
  const exp=new Uint8Array(stride),extras=new Uint8Array(stride*stride)
  function add(t,r=1){extras[t]=(extras[t]+5+r)%5}
  for(const t of initial)add(t)
  function insert(i){
    const displaced=[]
    for(let j=height;j>i;j--)if(exp[j]){
      const t=i*stride+j
      add(t,exp[j])
      if(rules[t].length)displaced.push(j)
    }
    const carry=++exp[i]===5
    if(carry){exp[i]=0;add(i*stride+i)}
    if(!displaced.length&&!carry)return
    const start=carry?i+1:displaced.at(-1),suffix=exp.slice(start)
    exp.fill(0,start)
    if(carry)for(const k of rules[i*stride+i])insert(k)
    for(let j=start;j<=height;j++)for(let r=0;r<suffix[j-start];r++){
      insert(j)
      for(const k of rules[i*stride+j])insert(k)
    }
  }
  for(const i of w)insert(i)
  return [exp.join(''),extras]
}
const rows=new Map()
function row(a){
  for(let i=0;i<a.length;i++)if(a[i]){
    const b=rows.get(i)
    if(!b){
      const f=[0,1,3,2,4][a[i]]
      for(let j=i;j<a.length;j++)a[j]=a[j]*f%5
      rows.set(i,a);return
    }
    const f=5-a[i]
    for(let j=i;j<a.length;j++)a[j]=(a[j]+f*b[j])%5
  }
}
function overlap(a,b){
  assert.equal(a[0],b[0])
  row(a[1].map((t,j)=>(t+5-b[1][j])%5))
}
const defs=new Set()
for(let i=1;i<=34;i++)for(let j=i+1;j<=34;j++){
  const t=i*stride+j,w=rules[t]
  if(w.length!==1||w[0]===35||defs.has(w[0])||tail[i*35+j].some(Boolean))continue
  defs.add(w[0]);const a=new Uint8Array(stride*stride);a[t]=1;row(a)
}
assert.equal(rows.size,32)
let count=0
for(let i=1;i<=height;i++){
  const ii=i*stride+i
  // Self-overlap of a fifth power.
  overlap(collect([...rules[ii],i],[ii]),collect([i,...rules[ii]],[ii]))
  for(let j=i+1;j<=height;j++){
    const ij=i*stride+j,jj=j*stride+j
    overlap(collect([j,...rules[ii]],[ii]),collect([i,j,...rules[ij],i,i,i,i],[ij]));count++
    overlap(collect([...rules[jj],i],[jj]),collect([j,j,j,j,i,j,...rules[ij]],[ij]));count++
    for(let k=j+1;k<=height;k++){
      const jk=j*stride+k
      overlap(collect([j,k,...rules[jk],i],[jk]),collect([k,i,j,...rules[ij]],[ij]));count++
    }
  }
}
assert.equal(count,7735)
assert.equal(rows.size,597)
console.log('Overlaps',count,'rank',rows.size)
assert.deepEqual(rules[stride+1],[])
assert.deepEqual(rules[2*stride+2],[])
function fifth(w){
  return collect([...w.repeat(5)].flatMap(c=>({a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]})[c]))
}
for(const i of [1,2])row(fifth(i===1?'a':'b')[1])
// Define the 35th lift by the first nonzero seventh-type power,
// taking the correct scalar multiple.
const first=fifth(select[0])
const d=Number(first[0].at(-1))
assert(d&&first[0].slice(0,-1)==='0'.repeat(35))
row(first[1])
for(let i=2;i<=6;i++){
  for(const w of types[i]){
    const [base,a]=fifth(w)
    assert.equal(base,'0'.repeat(stride))
    row(a)
  }
  console.log('After cost',i,'rank',rows.size,'missing',630-rows.size)
}
assert.equal(rows.size,630)
