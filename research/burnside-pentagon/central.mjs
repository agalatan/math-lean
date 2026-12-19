// research/burnside-pentagon/central.mjs
// Verify the proposed central corrections directly, without solving for them.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { words } from './targets.mjs'
const get = file => readFileSync(new URL(file,import.meta.url),'utf8')
const scalar = v => (2*v[31]+Number(v[32]))%5
const roots='X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY XYxyXy XYxYxyy'.split(' ')
assert.equal(roots.length,33)
const h=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [[j,i],w] of JSON.parse(get('hww.json'))){assert(i<j&&i>0&&j<=34&&w.every(k=>k>j&&k<=34));h[i][j]=w}
const tail=Array.from({length:35*35},()=>Array(33).fill(0))
for(const [k,s] of Object.entries(JSON.parse(get('tails.json')))){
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
 return [exps.join(''),z.map(a=>a%5).join('')]
}
let count=0
for(let i=1;i<=34;i++){
 for(let j=i+1;j<=34;j++){
   assert.deepEqual(collect([j],[[i,i]]),collect([i,j,...h[i][j],i,i,i,i],[[j,i]]));count++
   assert.deepEqual(collect([i],[[j,j]]),collect([j,j,j,j,i,j,...h[i][j]],[[j,i]]));count++
   for(let k=j+1;k<=34;k++){
      assert.deepEqual(collect([j,k,...h[j][k],i],[[k,j]]),collect([k,i,j,...h[i][j]],[[j,i]]));count++
   }
 }
}

assert.equal(count,7106)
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
const expected = {
  targetText:'030134442411030212200000000002000',
  text42:'334012332401031401400000000000000',
  text84:'410014330020414102443442210031401',
  text100:'132323112431331300300000000003000',
  second42:'000000000040004001000000000000000',
  bridge50:'320243323112024441004424401413100',
  square70:'442100034202300000040110000000000',
  'k-2':'334200013404100000030220000000000',
  'k-1':'221300042101400000020330000000000',
  k0:'113400021303200000010440000000000',
  k1:'0'.repeat(33),
  k2:'442100034202300000040110000000000',
  inf:'442100034202300000040110000000000'
}
for(const [key,w] of Object.entries(words)) {
  const v=coords(w)
  assert.equal(v,expected[key],key)
  const weight=[...v].reduce((s,i)=>s+Math.min(i,5-i),0)
  console.log(key,v,v.slice(31)!=='00'?'excluded for 31':'lower bound '+weight)
}
assert.equal(scalar(expected.text84),1)
for(let k=-2;k<=2;k++)
  assert.equal(expected['k'+k],[...expected.inf].map(z=>((k+4)*z)%5).join(''))
