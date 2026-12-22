// research/burnside-factors/DisjointRows.mjs
// codex-2127 · #434
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  const stack=[]
  for(const c of w) if(stack.at(-1)===inv(c)) stack.pop()
  else stack.push(c)
  return stack.join('')
}
const pow=(s,j)=>j<0?inv(s).repeat(-j):s.repeat(j)
const cj=(u,g)=>reduce(inv(g)+u+g)
const shear=u=>reduce(u.replace(/[yY]/g,c=>c==='y'?'xy':'YX'))
const row=i=>cj('x',pow('y',i))
for(const i of [-1,0,1,2]) {
  const g=i<0?'X':i>1?row(1):''
  assert.equal(shear(row(i)),cj(row(i),g))
}
const w=readFileSync(new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean',import.meta.url),'utf8')
  .match(/def letters := "([xyXY]+)"/)[1]
let height=0, rewrite=''
for(const c of w) {
  if(c==='y') ++height
  else if(c==='Y') --height
  else {
    assert(height===0||height===-1)
    rewrite+=pow(row(-height),c==='x'?1:-1)
  }
}
assert.equal(height,0)
assert.equal(reduce(rewrite),w)
assert.equal(shear(w),w)
assert.equal(w.length,42)
for(const j of [1,2,-1,-2]) {
  const a=cj(pow(w,j),'Y'), b=cj(pow(w,j),'y')
  const s=cj(a,'X'), t=cj(b,row(1))
  assert.equal(shear(a+b),reduce(s+t))
  // (ab)^-1 sigma(ab) = b^-1 (a^-1 s) (t b^-1) b
  assert.equal(reduce(inv(a+b)+shear(a+b)),reduce(inv(b)+inv(a)+s+t+inv(b)+b))
}
console.log('Free replay: shear on four positions and SecondFortyTwo in the middle pair')

// Unitriangular 4 by 4, stored as the six entries 12,13,14,23,24,34.
const one=[0,0,0,0,0,0], X=[1,0,0,0,0,0], Y=[0,0,0,1,0,1]
function mul([a,b,c,d,e,f],[g,h,i,j,k,l]) {
  return [a+g,b+h+a*j,c+i+a*k+b*l,d+j,e+k+d*l,f+l].map(x=>x%5)
}
const prod=(...args)=>args.reduce(mul,one)
const power=(a,k)=>prod(...Array((k%5+5)%5).fill(a))
const inverse=a=>power(a,-1)
const comm=(a,b)=>prod(inverse(a),inverse(b),a,b)
const shift=(a,b)=>prod(inverse(b),a,b)
function closure(gens) {
  const pending=[one], seen=new Set([one.join('')])
  for(const a of pending) for(const b of gens) {
    const z=mul(a,b), key=z.join('')
    if(!seen.has(key)) {seen.add(key);pending.push(z)}
  }
  return pending
}
const five=[0,1,2,3,4], group=closure([X,Y])
assert.equal(group.length,5**4)
for(const h of group) assert.deepEqual(powerRaw5(h),one)
function powerRaw5(h) { return prod(h,h,h,h,h) }
for(const s of [...five,'vertical']) {
  const [u,v]=s==='vertical'?[Y,X]:[mul(X,power(Y,s)),Y]
  assert.equal(closure([u,v]).length,group.length)
  const b=comm(u,v), c=comm(b,v), d=comm(b,u)
  if(s==='vertical') {
    assert.deepEqual(c,one)
    assert.notDeepEqual(d,one)
  } else {
    assert.notDeepEqual(c,one)
    assert.deepEqual(d,power(c,s))
  }
  for(const z of [c,d]) for(const h of [u,v]) assert.deepEqual(comm(z,h),one)
  const hits=[]
  for(const j of five.slice(1)) {
    const value=prod(power(shift(u,inverse(v)),j),power(shift(u,v),j),power(u,-2*j))
    assert.deepEqual(value,mul(power(c,j),power(d,-j*j)))
    if(value.every(x=>x===0)) hits.push(j)
  }
  assert.deepEqual(hits,typeof s==='number' && s ? five.filter(j=>j*s%5===1) : [])
  console.log({s,hits})
}
