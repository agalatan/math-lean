// codex-8e3d, #451. Reduction in the free product on u,w and v of order five.
import assert from 'node:assert/strict'
import './Centered.mjs'

const flip=c=>String.fromCharCode(c.charCodeAt(0)^32)
const inv=s=>[...s].reverse().map(flip).join('')
function red(s) {
  let r=''
  for(const c of s) {
    if(r.endsWith(flip(c))) r=r.slice(0,-1)
    else if(c.toLowerCase()==='v' && r.endsWith(c+c)) r=r.slice(0,-2)+flip(c).repeat(2)
    else r+=c
  }
  return r
}
const conj=(x,y)=>red(inv(y)+x+y)
const mod=i=>(i%5+5)%5, V=i=>red('v'.repeat(mod(i)))
const range=n=>Array.from({length:n},(_,i)=>i), five=range(5)
const sub=images=>x=>red([...x].map(c=>c<'a'?inv(images[flip(c)]):images[c]).join(''))
const p=conj('v','u')
const P=i=>conj(V(i),'u')
const phi=sub({u:conj('u','vv'),v:'v',w:'w'})
const eps=sub({u:conj('U','vvw'),v:conj('V','w'),w:'W'})
const beta=sub({u:'U',v:inv(p),w:conj('W','u')})
const f=i=>red('W'+V(-2*i)+'u'+V(2*i-1))
const block=(i,n)=>red(range(n).map(j=>f(i+j)).join(''))
const S=block(0,5), X=conj(S,'VV')
const theta=x=>conj(phi(x),inv(f(0)))
const alpha=sub({u:'u',v:'v',w:conj('w','VV')})
const h=i=>red(V(2*i+2)+'W'+V(-2*i)+'u')
const z=x=>conj(alpha(x),inv(h(0)))
const run=(fn,i,x)=>range(i).reduce(a=>fn(a),x)
const rho=x=>conj(eps(conj(x,'vv')),'VV')
const chars=['u','v','w']
const y=conj('V','u'), Y=i=>conj(V(-i),'u')
const q=conj('v','w')
const flipTheta=x=>conj(theta(conj(x,'vv')),'VV')
for (const c of [...chars,X]) {
  assert.equal(alpha(phi(c)),phi(alpha(c)))
  assert.equal(phi(c),conj(alpha(c),'vv'))
  assert.equal(run(alpha,5,c),c)
  assert.equal(run(phi,5,c),c)
  assert.equal(rho(beta(c)),z(c))
  assert.equal(rho(phi(rho(c))),run(phi,4,c))
  assert.equal(beta(alpha(beta(c))),run(alpha,4,c))
  assert.equal(z(c),flipTheta(c))
  assert.equal(run(z,5,c),conj(c,inv(X)))
}
assert.equal(beta(X),inv(X))
assert.equal(rho(X),inv(X))
assert.equal(z(X),X)
assert.equal(beta('v'),y)
assert.equal(beta(y),'v')
assert.equal(rho('v'),conj(inv(q),'VV'))
for(const c of ['v',y]) assert.equal(alpha(c),c)
for(const c of ['v',q]) assert.equal(phi(c),c)
assert.equal(X,red(five.map(h).join('')))
for(const i of five) {
  assert.equal(alpha(h(i)),h(i+1))
  assert.equal(h(i),red(V(2*i)+h(0)+Y(2*i)))
  assert.equal(red(h(i)+inv(h(0))),conj(red(V(2*i)+conj(V(-2*i),'w')),'VV'))
  assert.equal(run(alpha,i,X),conj(X,red(range(i).map(h).join(''))))
  assert.equal(run(phi,i,X),conj(X,red('vv'+block(0,i)+'VV')))
}
console.log('Both axes, centered reflections, conjugators and the fifth twist checked')

// Wheel normalization. Reduce in C5*C5 on the two signed marks x and y.
function reduce(s) {
  let r=''
  for(const c of s){
    if(r.endsWith(flip(c))) r=r.slice(0,-1)
    else if(r.endsWith(c+c)) r=r.slice(0,-2)+flip(c).repeat(2)
    else r+=c
  }
  return r
}
for(const i of [1,2,3,4]) for(const m of [2,3]) {
  let x=reduce('x'.repeat(i)), y=reduce('y'.repeat(i))
  let a=reduce(x+y.repeat(m)), b=reduce(y+x.repeat(m))
  if(m===3){
    x=reduce(x+x); y=reduce(y+y)
    ;[a,b]=[inv(b),inv(a)]
  }
  assert.equal(a,reduce(x+y+y))
  assert.equal(b,reduce(y+x+x))
  const t=reduce(inv(a)+x+a)
  assert.equal(reduce(t+t+a+inv(t)),reduce(inv(b+a)))
}
console.log('All eight mixed comparisons give the step equation')
