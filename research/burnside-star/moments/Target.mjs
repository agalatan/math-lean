// research/burnside-star/moments/Target.mjs
// codex-2127 · #223. Reconstruct the affine target independently of the 14 labels.
import assert from 'node:assert/strict'
import { cols, lines, prefix, fifth, projectCubic } from '../lifts/FullCubicLabels.mjs'
import { column } from '../disks/Polar.mjs'
const mod=x=>(x%5+5)%5, inv=[0,1,3,2,4]
const J2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert.equal(J2.length,42)
// Integral through degree three over Z[1/6], reduced mod 25. Use exponentials.
// Index is the binary monomial with a leading 1 and X=0,Y=1.
const b=Array(16).fill(0)
b[1]=1
for(const c of J2){
 const k=+(c.toLowerCase()==='b'), sign=c.toLowerCase()===c?1:-1
 for(let j=7;j;j--){
  let i=j
  for(const coeff of [sign,13,21*sign]){
   i=2*i+k
   if(i<16)b[i]=(b[i]+coeff*b[j]+625)%25
  }
 }
}
assert.deepEqual(b.slice(2,4),[0,0])
const totals=[b[6],b[12],(25-b[11])%25]
assert.deepEqual(totals,[15,10,10])
// Ordinary Magnus substitution through degree eleven over F5.
const a=new Uint8Array(4096)
a[1]=1
for(const c of J2){
 const k=+(c.toLowerCase()==='b')
 if(c==='a'||c==='b')for(let j=2047;j>0;j--)a[2*j+k]=(a[2*j+k]+a[j])%5
 else for(let j=1;j<=2047;j++)a[2*j+k]=(5+a[2*j+k]-a[j])%5
}
assert(!a.slice(2,32).some(Boolean))
export const log=Uint8Array.from(cols.map(i=>{
 let d=a[i]
 for(let j=5;j<=6;j++)if((i>>j)>=32)d+=2*a[i>>j]*a[(1<<j)+i%(1<<j)]
 return d%5
}))
const n=cols.length+2, pivots=[]
function reduce(v){
 for(let i=0;i<n;i++)if(v[i]){
  const p=pivots[i], s=v[i]
  if(!p){
   pivots[i]=v.map(x=>mod(x*inv[s]))
   return null
  }
  for(let j=i;j<v.length;j++)v[j]=mod(v[j]-s*p[j])
 }
 return v.slice(n)
}
for(const line of lines){
 const r=reduce([...projectCubic(fifth(prefix(line))),...line.slice(3),...column(line)])
 if(r)assert(!r.some(Boolean))
}
assert.equal(pivots.filter(Boolean).length,54)
export const target=reduce([...projectCubic(log),...totals.slice(1).map(x=>x/5),...Array(54).fill(0)]).map(x=>mod(-x))
assert.equal(target.join(''),'004000440043004200410322000000003401001040003244010211')
console.log('54 entries',target.join(''))
const rows='00400 30340 20300 22002 33142 24201 31442 21402 34240 32041 23100 04130 04010 02332'.split(' ')
assert.equal(rows.length,14)
assert.equal(rows.filter(a=>a.slice(0,2)!=='00').length,13)
const sum=Array(54).fill(0)
for(const row of rows){
 const v=Array.from(row,Number), s=v.find(Boolean)
 column(v.map(x=>mod(x*inv[s]))).forEach((a,i)=>sum[i]=mod(sum[i]+s*a))
}
assert.deepEqual(sum,target)
console.log('14 labels, 13 visible, all 54 entries match.')
