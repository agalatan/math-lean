// Burnside-Collision/Gap.mjs
// Verify the exact gap computation on the two comparison groups.
import assert from 'node:assert/strict'
function product(a,b,mode){
  if(mode==='Heisenberg'){
    const [x,y,z]=Array.from(a,Number),[u,v,w]=Array.from(b,Number)
    return ''+(x+u)%5+(y+v)%5+(z+w+x*v)%5
  }
  let s=a
  for(const c of b){
    if(s&&((Number(s.at(-1))^Number(c))&4)===0){
      const k=((Number(s.at(-1))&3)+(Number(c)&3)+2)%5
      s=s.slice(0,-1)
      if(k)s+=(Number(c)&4)+k-1
    }else s+=c
  }
  return s
}
for(const mode of ['free','Heisenberg']){
  const e=mode==='free'?'':'000'
  const eyes=mode==='free'?[...'01234567']:['100','200','300','400','010','020','030','040']
  const f=new Map([[e,10]])
  for(const g of eyes)f.set(g,7)
  for(const g of eyes)for(const h of eyes){
    const s=product(g,h,mode)
    if(!f.has(s))f.set(s,2)
  }
  assert.equal(f.size,41)
  const d=new Map()
  for(const [w,n] of f)for(const g of [e,...eyes]){
    const s=product(g,w,mode)
    d.set(s,(d.get(s)??0)+(g===e?8:-1)*n)
  }
  let energy=0,norm=0
  for(const [w,m] of d){energy+=m*(f.get(w)??0);norm+=m*m}
  const gap=3*norm-8*energy
  console.log({mode,energy,norm,gap})
  assert.equal(energy,1384)
  assert.equal(gap,mode==='free'?-8:1144)
}
// At t=0,5,10 check the sum of rational squares. Modulo t²-10t+20,
// (5+11(t-5)/5)²+4/5 = 3t²-8t, verified by the coefficient check.
for(const [t,list] of [[0,[]],[5,[5,3,1]],[10,[14,4,2,2]]])
  assert.equal(3*t*t-8*t,list.reduce((a,b)=>a+b*b,0))
assert.deepEqual([121-75,-660+200,900+20],[46,-460,920])
// The larger witness uses no word of more than four syllables.
const spheres=[['']]
for(let i=1;i<=4;i++)spheres.push(spheres.at(-1).flatMap(w=>
  [...'01234567'].filter(a=>!w||((Number(a)^Number(w[0]))&4)).map(a=>a+w)))
assert.deepEqual(spheres.map(s=>s.length),[1,8,32,128,512])
const f3=new Map(),d3=new Map()
for(const [i,sphere] of spheres.entries())for(const w of sphere)f3.set(w,[12,9,4,1,0][i])
for(const [w,n] of f3)if(n)for(const h of ['',...'01234567']){
  const z=h===''?w:product(h,w,'free')
  d3.set(z,(d3.get(z)??0)+(h===''?8:-1)*n)
}
let norm3=0,energy3=0,square3=0
for(const [i,sphere] of spheres.entries())for(const w of sphere){
  const n=f3.get(w),m=d3.get(w)
  assert.equal(m,[24,17,7,1,-1][i])
  norm3+=n*n;energy3+=m*n;square3+=m*m
}
assert.deepEqual([norm3,energy3,square3],[1432,2536,5096])
const gap3=3*square3-8*energy3
assert.equal(gap3,-5000)
assert.equal(179*gap3+625*norm3,0)
console.log({norm3,energy3,square3,gap3})
