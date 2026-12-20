// research/burnside-star/lifts/SixLines.mjs
// codex-2127. Paper inputs and interpretation in SixLines.md.
import assert from 'node:assert/strict'
import {v,power,product,closure,mul,ad,inv,bracket,mod} from '../code/Hww.mjs'

// A syllable [i,n] denotes p_i^n. Row 5 is infinity.
const rows=[
  [[[0,2]],[[4,-1],[1,-1]],null],
  [[[1,1],[0,1]],[[1,1],[3,1],[4,1]],[2,4]],
  [[[4,1],[3,1]],[[1,2],[4,1]],[0,4]],
  [[[2,1],[1,1]],[[1,1],[4,2]],[4,3]],
  [[[0,1],[4,1]],[[1,1],[2,1],[4,1]],[1,4]],
  [[[1,-1]],[[3,-1]],[1,3]]
]
const shift=(w,k)=>w.map(([i,n])=>[mod(i+k),n])
function cyclic(w){
  const reduced=[]
  for(let [i,n] of w){
    if(reduced.at(-1)?.[0]===i)n+=reduced.pop()[1]
    if(mod(n))reduced.push([i,mod(n)])
  }
  while(reduced.length>1&&reduced[0][0]===reduced.at(-1)[0]){
    const [i,n]=reduced.shift(),a=mod(n+reduced.pop()[1])
    if(a)reduced.unshift([i,a])
  }
  return reduced
}
const coeff=w=>[0,1,2,3].map(d=>mod(w.reduce((s,[i,n])=>
  s+n*[1,i,i*(i-1)/2,i*(i-1)*(i-2)/6][d],0)))
const x=v[0],r=v.map(z=>mul(z,inv(x)))
const p=v.map((_,i)=>ad(power(x,i),r[1]))
const evaluate=w=>product(w.map(([i,n])=>power(p[i],n)))
assert.equal(closure(v).length,12)
for(const [a,[q,d,pair]] of rows.entries()){
  if(pair){
    const L=[[1,1],...shift(q,2),...shift(d,3)]
    const R=[...d,...shift(q,1),[2,1]]
    const w=cyclic(L.concat(R.reverse().map(([i,n])=>[i,-n])))
    assert.equal(w.length,4)
    for(let i=0;i<2;i++){
      assert.equal(w[i][0],pair[i])
      assert.deepEqual(w[i+2],[pair[i],5-w[i][1]])
    }
  }
  const Q=coeff(q),D=coeff(d)
  const B=Q.map((x,i)=>mod(x-2*(i===0)))
  const C=D.map((x,i)=>mod(x-3*Q[i]+3*(i===0)))
  assert.deepEqual(B.slice(0,2),a===5?[2,4]:[0,a])
  assert.deepEqual(C.slice(0,a===5?2:3),a===5?[0,0]:[0,0,4])
  if(a===5)assert.equal(C[2],mod(-1-B[0]))
  const words=[mul(r[2],inv(evaluate(q))),mul(r[3],inv(evaluate(d)))]
  if(!pair)words.push(bracket(p[0],p[1]))
  const n=11-closure(words,v).length
  assert.equal(n,a===5?2:3)
  console.log('Row',a===5?'infinity':a,'B, C, finite length',B.join(''),C.join(''),n)
}
