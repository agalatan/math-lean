// research/burnside-joint/code/Central.mjs
// Verify the proposed central corrections directly, without solving for them.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
const get = file => readFileSync(new URL(file,import.meta.url),'utf8')
const scalar = v => (2*v[31]+Number(v[32]))%5
const roots='X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY XYxyXy XYxYxyy'.split(' ')
assert.equal(roots.length,33)
const h=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [[j,i],w] of JSON.parse(get('../../burnside-collision/checks/HWW.json'))){assert(i<j&&i>0&&j<=34&&w.every(k=>k>j&&k<=34));h[i][j]=w}
const tail=Array.from({length:35*35},()=>Array(33).fill(0))
for(const [k,s] of Object.entries(JSON.parse(get('../../burnside-5/code/membership/original/tails.json')))){
 const [j,i]=k.split(',').map(Number);assert(j>=i&&j<=34&&i>=1&&/^[0-4]{33}$/.test(s));tail[35*i+j]=[...s].map(Number)
 if(j>=26)assert.equal(scalar(s),0)
}
// Record counts of the swap and fifth-power rules modulo five.
function collect(w,initial=[]){
 let exps=new Uint8Array(35),extras=new Uint8Array(35*35)
 function add(i,j,r=1){const a=i*35+j;extras[a]=(extras[a]+r+5)%5}
 function insert(i){
    // Each displaced j becomes j followed by h[i][j].
    const rebuild=[]
    for(let j=34;j>i;j--){
       if(!exps[j])continue
       add(i,j,exps[j])
       if(h[i][j].length) rebuild.push(j)
    }
    if(++exps[i]==5){exps[i]=0;add(i,i)}
    if(!rebuild.length)return
    // Rebuild starting at the first j with a nonempty correction.
    const start=rebuild.at(-1),suffix=exps.slice(start);exps.fill(0,start)
    for(let j=start;j<=34;j++)for(let r=0;r<suffix[j-start];r++) {
       insert(j);for(const k of h[i][j])insert(k)
    }
 }
 for(const [j,i] of initial)add(i,j)
 for(const i of w){
    if(i>0)insert(i)
    else {for(let t=0;t<4;t++) insert(-i);add(-i,-i,-1)}
 }
 const z=Array(33).fill(0)
 for(let t=0;t<extras.length;t++)if(extras[t])for(let q=0;q<33;q++)z[q]+=extras[t]*tail[t][q]
 return [exps.join(''),z.map(a=>a%5).join(''),extras]
}
// Compute the rank of the overlap constraints, with 32 defining tails zero.
const rows=[]
function row(a){
 for(let i=0;i<a.length;i++) if(a[i]){
   if(!rows[i]){
     const f=[0,1,3,2,4][a[i]]
     for(let j=i;j<a.length;j++)a[j]=a[j]*f%5
     rows[i]=a;return
   }
   const f=5-a[i],p=rows[i]
   for(let j=i;j<a.length;j++)a[j]=(a[j]+f*p[j])%5
 }
}
const seen=new Set()
for(let i=1;i<=34;i++) for(let j=i+1;j<=34;j++){
 const k=h[i][j][0],t=i*35+j
 if(h[i][j].length!==1 || seen.has(k)||tail[t].some(Boolean)) continue
 const a=new Uint8Array(35*35)
 a[t]=1;row(a);seen.add(k)
}
assert.equal(seen.size,32)
function overlap(a,b){
 assert.deepEqual(a.slice(0,2),b.slice(0,2))
 row(a[2].map((t,j)=>(t+5-b[2][j])%5))
}
let count=0
for(let i=1;i<=34;i++){
 for(let j=i+1;j<=34;j++){
   overlap(collect([j],[[i,i]]),collect([i,j,...h[i][j],i,i,i,i],[[j,i]]));count++
   overlap(collect([i],[[j,j]]),collect([j,j,j,j,i,j,...h[i][j]],[[j,i]]));count++
   for(let k=j+1;k<=34;k++){
      overlap(collect([j,k,...h[j][k],i],[[k,j]]),collect([k,i,j,...h[i][j]],[[j,i]]));count++
   }
 }
}

assert.equal(count,7106)
assert.equal(rows.filter(Boolean).length,562)
console.log('Relation rank',562,'kernel dimension',595-562)
console.log('Mixed overlaps checked:',count)
function coords(w) {
  assert(!/[^xyXY]/.test(w))
  const letters=[...w].map(c=>({x:1,y:2,X:-1,Y:-2})[c])
  const [base,row]=collect(letters)
  assert.equal(base,'0'.repeat(35),w)
  return row
}
for(const [i,r] of roots.entries())
  assert.equal(coords(r.repeat(5)),'0'.repeat(i)+'1'+'0'.repeat(32-i),r)
console.log('Basis checked:',roots.length,'fifth powers')
export {roots,tail,h,collect,coords,scalar}
