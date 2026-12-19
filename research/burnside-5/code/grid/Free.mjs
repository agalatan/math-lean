// Burnside-Grid/Free.mjs
// These identities require only free reduction. This does not test vanishing in B.
import assert from 'node:assert/strict'
const inv = w => [...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
function prod(...terms) {
  const out=[]
  for(const term of terms) for(const c of term) {
    if(out.length&&out.at(-1)===inv(c))out.pop()
    else out.push(c)
  }
  return out.join('')
}
const by=(x,y)=>prod(inv(y),x,y)
const br=(x,y)=>prod(inv(x),by(x,y))
const eq=(a,b)=>assert.equal(a,b)
const d='uvUV',c=by(d,'U'),h=br('s','v'),z=prod(inv(c),'s',h)
const E=by(d,'s'),V=prod(inv(E),by(inv(c),'s'))
eq(by(by(E,h),by(V,h)),by(d,z))
// Use e,v for the two sheared operands, with free g and t.
const P=by('e','v')
const J=t=>br('e',prod('v',br(P,t)))
eq(prod('e',J('t')),by(P,by(P,'t')))
const at=i=>by(P,'g'.repeat(i))
let n=0
for(let j=0;j<5;j++)for(let i=1;i<5;i++)for(let k=0;k<i;k++){
  const m='G'.repeat(j),z='t'+m
  const w=r=>J('g'.repeat(r)+z)
  const R=prod(at(i),inv(at(k)))
  const expected=by(br(at(j),by(R,'t')),prod(m,by(at(k),z)))
  eq(prod(inv(w(k)),w(i)),expected)
  const gap='g'.repeat(i-k)
  eq(R,by(prod(inv(gap),by(gap,inv(P))),'g'.repeat(k)))
  n++
}
eq(n,50)
const Q=by(P,'t')
eq(prod(by(Q,P),inv(Q)),prod(inv(P),by(P,inv(Q))))
// Right insertion in the quantitative proof. Test all good words on four symbols.
let checks=0
for(let z=0;z<625;z++)for(const f of 'abcd'){
  let q=''
  for(const [j,l] of [...'abcd'].entries())q+=l.repeat(Math.floor(z/5**j)%5)
  let m=0
  while(m<q.length&&q[m]<f)m++
  const t=q.slice(m)
  let w=f+t
  for(let i=m-1;i>=0;i--)w=prod(w,by(q[i],q.slice(i+1)))
  eq(w,f+q)
  checks++
}
const B=[0,1],radii=[]
for(let k=1;k<=4;k++){
  radii.push(2*(B[k]+B[k-1]))
  B.push(3*B[k]+2*B[k-1]+1)
}
assert.deepEqual(radii,[2,10,38,138])
console.log('Free identities verified. Grid ratios',n,'Insertion examples',checks,'First radii',radii)
