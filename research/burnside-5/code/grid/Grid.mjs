// Burnside-Grid/Grid.mjs
import assert from 'node:assert/strict'
// codex-8e3d, #78. Optionally exclude rectangles of equal cyclic gap.
const parallel=process.argv.includes('--parallel-gap')
const five=[0,1,2,3,4], types=[]
const edges=[1,2].flatMap(d=>five.map(i=>[i,(i+d)%5]))
function gen(a=[0],m=0){
 if(a.length<5){for(let i=0;i<=m+1;i++)gen([...a,i],Math.max(i,m));return}
 const e=edges.map(([i,k],n)=>a[i]===a[k]?n:-1).filter(n=>n>=0)
 const strong=[0,1].some(t=>e.filter(x=>Math.floor(x/5)===t).length>=2)
 types.push({a:a.join(''),e,bits:e.reduce((t,i)=>t|(1<<i),0),strong,n:m+1})
}
gen()
let count=0,min=25,mine,max=0,maxe,minmax=5,minmaxe,top=0,topEx
const bad=new Uint8Array(1024)
for(let i=0;i<1024;i++){
 let gaps=[],ends=new Set()
 for (const [e,[a,b]] of edges.entries())if((i>>e)&1){
   const gap=Math.floor(e/5)
   if(ends.has(a)||ends.has(b)||gaps.includes(gap))bad[i]=1
   ends.add(a);ends.add(b);gaps.push(gap)
 }
}
const markers=five.map(j=>types.map(q=>q.e.reduce((value,e)=>
 value|(edges[e].includes(j)?(1<<e):0),0)))
const dia=five.map(j=>types.map(q=>[...q.a].filter(x=>x===q.a[j]).length-1))
const indices=[]
function cons(j,st,hit,twice,forbid,dist,maxcol,volume,diagonal){
 if(j===5){
  count++
  const current=()=>indices.map(k=>types[k].a)
  if(dist<min){min=dist;mine=current()}
  if(volume>max){max=volume;maxe=current()}
  if(maxcol<minmax){minmax=maxcol;minmaxe=current()}
  if(diagonal>top){top=diagonal;topEx=current()}
  return
 }
 for(let k=0;k<types.length;k++){
  const q=types[k]
  if(st&&q.strong)continue
  // Edge bits 0..4 have gap one, bits 5..9 have gap two.
  if(parallel && indices.slice(0,j).some((m,h)=>
    (types[m].bits & q.bits) & ((j-h===1 || j-h===4) ? 31 : 992)))continue
  const mark=markers[j][k]
  if(forbid&mark)continue
  const next=twice|(hit&q.bits)
  if(bad[next])continue
  indices[j]=k
  cons(j+1,st||q.strong,hit|q.bits,next,forbid|mark,dist+q.n,Math.max(maxcol,q.n),volume+q.e.length,diagonal+dia[j][k])
 }
}
assert.equal(types.length,52)
cons(0,false,0,0,0,0,0,0,0)
console.log({count,min,mine,max,maxe,minmax,minmaxe,top,topEx})
assert.deepEqual([count,min,max,minmax,top],parallel ? [2433241,15,12,3,7] : [4979336,14,16,3,7])
