// research/burnside-star/cancellation/CommutationProfiles.mjs
// codex-c94b, #733. Reflected wreath tests on the literal commutators.
import assert from 'node:assert/strict'
import {a,h,inv,mul,pow,one,first} from '../../burnside-pentagon/collect.mjs'

const mod = n => (n%5+5)%5
const t = [a,h,inv(h),inv(a),one], I=Array(5).fill(one)
const E=[I,0], X=[t,0], Y=[I,4]
function mm(...gs) {
  let [v,d]=E
  for (const [w,e] of gs) {
    v=v.map((u,i)=>mul(u,w[mod(i+d)]))
    d=mod(d+e)
  }
  return [v,d]
}
const pp=(g,n)=>mm(...Array(n).fill(g))
const iv=g=>pp(g,24)
const J=([v,d])=>[v.map((_,i)=>v[mod(3-i)]),mod(-d)]
const cj=(x,y)=>mm(iv(y),x,y)
const C=(x,y)=>mm(iv(x),cj(x,y))
function triple(a,b) {
  const c=C(b,a), p=C(b,c)
  return C(C(p,cj(p,c)),cj(p,pp(c,2)))
}
function markers(a,b) {
  const c=C(b,a)
  let d=mm(b,pp(c,3)), x, y, z=c
  for (let i=1;i<=3;i++) {
    x=cj(z,d)
    y=cj(z,iv(d))
    d=mm(iv(x),y)
    z=mm(x,pp(d,3))
  }
  const read=s=>mm(...[...s].map(i=>({a,b,A:iv(a),B:iv(b)})[i]))
  const u="baBAbabABB", v="bABBAAbaBABabbaa", w=C(read(u),read(v))
  const flip=s=>[...s].map(t=>t.toUpperCase()===t?t.toLowerCase():t.toUpperCase()).join('')
  const s=cj(C(read(flip(u)),read(flip(v))),mm(b,a,c,c))
  const W=mm(w,pp(mm(iv(w),s),3))
  return [C(cj(x,W),x),C(cj(x,W),y),C(y,x)]
}

// Differences possible when all cubic vectors lie on a common line.
const rankOne = new Set()
for (let n=0;n<625;n++) {
  const b=Array.from({length:4},(_,j)=>Math.floor(n/5**j)%5)
  b.push(mod(-b.reduce((a,t)=>a+t,0)))
  const l=b.map((y,i)=>[mod(b[mod(i-1)]+y+b[mod(i+1)]),y])
  for (let v=0;v<5;v++) for (let u=0;u<5;u++) {
    rankOne.add(l.flatMap(([x,y])=>[mod(u*x),mod(u*y+v*x),mod(v*y)]).join(''))
  }
}
assert.equal(rankOne.size,3745)
const pairs=Array.from({length:5},(_,r)=>[mm(pp(Y,r),X,pp(Y,r)),Y])
pairs.push([Y,X])
for (const [k,[x,y]] of pairs.entries()) {
  for (const g of [x,y]) {
    assert.deepEqual(pp(g,5),E)
    assert.deepEqual(J(g),iv(g))
  }
  const [diag,mixed,single]=markers(x,y)
  const targets = [diag,mixed,single,triple(x,y)]
  const out=[]
  for (const [j,[v,d]] of targets.entries()) {
    assert.equal(d,0)
    const leads=v.map(first)
    assert.ok(new Set(leads).size>1)
    if (k<5 && j>0) {
      assert.ok(leads.every(i=>i<0 || i>=6))
      const code=v.flatMap((q,i)=>[6,7,8].map(l=>mod(v[mod(i+1)][l]-q[l]))).join('')
      assert.ok(!rankOne.has(code))
    }
    out.push(leads.join(','))
  }
  console.log('Shift',x[1],y[1],out.join(' / '))
}
