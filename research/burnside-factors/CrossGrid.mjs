// research/burnside-factors/CrossGrid.mjs
// codex-2127 · #544. Free word checks for CrossGrid.md.
import assert from 'node:assert/strict'

const inv = w => [...w].reverse().map(c => c===c.toUpperCase()
  ? c.toLowerCase() : c.toUpperCase()).join('')
const pow = (w,i) => (i<0 ? inv(w) : w).repeat(Math.abs(i))
const cj = (w,t) => inv(t)+w+t
const mod = i => (i%5+5)%5

// Save the whole prefix at each deletion. Replay in the free group as
// a product of conjugates of fifth powers followed by the reduced suffix.
function free(w) {
  const stack=[]
  for(const c of w) {
    if(stack.at(-1)===inv(c)) stack.pop()
    else stack.push(c)
  }
  return stack.join('')
}
let deletions=0
function eq(a,b) {
  const input=a+inv(b), stack=[], factors=[]
  for(const c of input) {
    if(stack.at(-1)===inv(c)) stack.pop()
    else stack.push(c)
    if(stack.length>=5 && stack.slice(-5).join('')===c.repeat(5)) {
      stack.length-=5
      const prefix=stack.join('')
      factors.push(prefix+c.repeat(5)+inv(prefix))
    }
  }
  assert.equal(stack.length,0)
  assert.equal(free(factors.join('')),free(input))
  deletions+=factors.length
}
const marks=(u,v,r)=>[1,2].flatMap(i=>{
  const P=pow(u,i)+pow(v,-i), Q=pow(v,-i)+pow(u,i)
  return [pow(P+Q,r),pow(Q+P,r)]
})
const row=(s,p,i)=>cj(s+inv(p),pow(s,i))
const I=[0,1,2,3,4]
for(const r of [1,2,-2,-1]) {
  const [s,p,t,q]=marks('u','v',r)
  for(const [u,v,expected] of [
    ['uu','vv',[t,q,inv(s),inv(p)]],
    ['V','U',[p,s,q,t]],['U','V',[inv(s),inv(p),inv(t),inv(q)]]
  ]) marks(u,v,r).forEach((w,i)=>eq(w,expected[i]))
  eq(cj(s,'uV'),p)
  const inversePower = Math.abs(r)===1 ? r : -r
  const wraps=(r*inversePower-1)/5
  assert(Number.isInteger(wraps))
  eq(pow(s,inversePower),pow('uVVu',5*wraps)+'uVVu')
}
// Test the rotation with integer lifts, then separately reduce indices
// mod 5 (a multiple of five in the conjugator is a whole fifth power).
for(const i of I) {
  eq(row('S','P',i),inv(row('s','p',1-i)))
  assert.equal((mod(1-i)-(1-i))%5,0)
  eq(row('p','s',i),inv(cj('sP',pow('p',i))))
}
eq(cj('uV','u'),inv('uV')+'uVVu')
eq(cj('uV','uuu'),inv('uuVVVVuu'))
eq(pow('uuu',2),'u')
for(const k of [-1,0,1]) {
  // If H contains d_k and d_{k+1}, it contains s^k X s^{-k}.
  const d=i=>pow('s',i)+pow('p',-i)
  eq(d(k+1)+inv(d(k)),cj('sP',pow('s',-k)))
}
for(const i of I) for(const j of I) {
  const z=pow('s',i)+pow('t',-j)
  eq(cj(row('s','p',i),pow('t',-j)),cj('sP',z))
  eq(cj('tQ',inv(z)),cj(row('t','q',j),pow('s',-i)))
}

const counts={repeated:0,matched:0,fixed:0}
for(const i of I) for(const j of I) {
  const orbit=[]
  let x=i,y=j
  do {
    orbit.push([x,y])
    ;[x,y]=[mod(1-y),x]
    assert(orbit.length<=4)
  } while(x!==i||y!==j)
  if(orbit.length===1) {
    assert.deepEqual([i,j],[3,3])
    counts.fixed++
    continue
  }
  assert.equal(orbit.length,4)
  const proj=k=>new Set(orbit.map(pair=>pair[k]))
  if(proj(0).size<4) {
    assert(proj(1).size<4)
    counts.repeated++
  } else {
    for(const k of [0,1]) assert.deepEqual([...proj(k)].sort(),[0,1,2,4])
    for(const [a,b] of orbit) assert.notEqual(a<=1,b<=1)
    counts.matched++
  }
}
assert.deepEqual(counts,{repeated:16,matched:8,fixed:1})
assert.deepEqual(I.filter(j=>j===mod(1-j)),[3])
console.log('Free replay passed, conjugated fifth powers:',deletions)
console.log('Grid starts per orbit type:',counts)
