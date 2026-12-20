// research/burnside-star/code/Hww.mjs
// codex-2127, research only.
// Run with Node.js >= 20. No network or npm packages required.
// Finite computation only. Assumes the Havas-Wall-Wamsley table for R(2,5).
// Numeric rows from agalatan/math-lean, research/burnside-5/Burnside5/Core/HWWData.lean.
// The marked subgroup is the one in "Two star products in the same subgroup", main.tex.
// Capitals denote inverses. [x,y] = x^-1 y^-1 x y.
import assert from 'node:assert/strict'
import { rows } from '../../burnside-5/tools/hww.mjs'
assert.equal(rows.length,151)
const mod = i => (i % 5 + 5) % 5
const times = (n, f) => Array.from({length: n}, (_,i) => f(i))
const zero = () => Array(35).fill(0)
const tails = times(35, () => times(35, () => []))
for (const [[j,i],list] of rows) tails[j][i] = list
function push(x,i) {
  x[i] = mod(x[i]+1)
  let k=i+1
  while(k<35 && (x[k]===0 || !tails[k][i].length)) k++
  if (k===35) return
  const rest=x.slice()
  x.fill(0,k)
  for(;k<35;k++) for(let n=0;n<rest[k];n++){
    push(x,k)
    for (const t of tails[k][i]) push(x,t)
  }
}
function mul(x,y) {
  const z=x.slice()
  for(let i=1;i<35;i++) for(let n=0;n<y[i];n++) push(z,i)
  return z
}
const inv = x => {const y=mul(x,x);return mul(y,y)}
const bracket = (x,y) => mul(inv(mul(y,x)),mul(x,y))
const product = xs => xs.reduce(mul,zero())
const power = (x,i) => product(Array(mod(i)).fill(x))
const ad = (x,y) => mul(mul(x,y),inv(x))
const a=zero(), b=zero()
a[1]=b[2]=1
// D^i = a^-1 b^-i a b^-i s^i. The shear s^i acts from the left by a -> a b^-i.
// v0 = a b A B A b a. Compute its five images without any shear-extension code.
const v=times(5,i=>{
  const u=mul(a,power(b,-i))
  const coeff=product([inv(a),power(b,-i),u])
  return ad(coeff,product([u,b,inv(u),inv(b),inv(u),b,u]))
})
assert.deepEqual(product(v),zero())
assert.deepEqual(product(v.slice().reverse()),zero())
// Derive an ordered polycyclic basis of H_R by distinct leading HWW coordinates.
function closure(words, normalizers=[]){
  const pivots=new Map()
  function insert(g){
    for(let i=1;i<35;i++) if(g[i]){
      if(!pivots.has(i)){pivots.set(i,g);return}
      while(g[i]) g=mul(g,pivots.get(i))
    }
  }
  words.forEach(insert)
  for(;;){
    const old=[...pivots.values()]
    for(const x of old) for(const y of [...old,...normalizers]) insert(bracket(x,y))
    if(pivots.size===old.length) return [...pivots].sort((a,b)=>a[0]-b[0]).map(p=>p[1])
  }
}
export { mod,times,zero,mul,inv,bracket,product,power,ad,a,b,v,closure }
