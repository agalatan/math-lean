// codex-8e3d, #447. Reduction in the free product on u,w and v of order five.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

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
const pentagon=five.map(i=>V(2*i)+'W'+V(-2*i)+'uvv').join('')
assert.equal(S,red(pentagon))
assert.equal(eps(S),inv(S))
assert.equal(beta(X),inv(X))
assert.equal(beta('v'),inv(p))
assert.equal(beta(p),'V')
const theta=x=>conj(phi(x),inv(f(0)))
const back=x=>range(4).reduce(t=>phi(t),conj(x,f(0)))
for(const i of five) {
  assert.equal(phi(f(i)),f(i+1))
  assert.equal(eps(f(i)),inv(f(-1-i)))
  assert.equal(eps(theta(eps(f(i)))),back(f(i)))
  assert.equal(conj(block(i,5),f(i)),block(i+1,5))
}
const toFree=sub({u:'b',v:'Aba',w:'AAbaa'})
const literal=readFileSync(new URL('./PrimitivePrefix.cpp',import.meta.url),'utf8')
  .match(/const string J2 = "([aAbB]+)"/)[1]
assert.equal(toFree(S),conj(literal,'baa'))
for(const n of [1,2,3,4]) {
  const k=mod(5-2*n), t=block(0,n), d=block(-n,n)
  assert.equal(conj(red(inv(f(n-1))+f(4)),'VV'),red(V(k)+P(-k)))
  assert.equal(eps(t),inv(d))
  assert.equal(eps(d),inv(t))
  const product=(i,m)=>red(range(m).map(j=>block(i+j*n,n)).join(''))
  const m=[0,1,3,2,4][n]
  for(const i of five) {
    assert.equal(product(i,5),red(block(i,5).repeat(n)))
    assert.equal(product(i,m),red(block(i,5).repeat((m*n-1)/5)+f(i)))
  }
}
console.log('Literal J2, reflections, twist, four collision identities and block recovery checked')

function reduced(x) {
  let r=''
  for(const c of x) {
    if(r.endsWith(flip(c))) r=r.slice(0,-1)
    else if(r.endsWith(c+c)) r=r.slice(0,-2)+flip(c).repeat(2)
    else r+=c
  }
  return r
}
function cyclic(x) {
  let r=reduced(x)
  while(r.length>1&&r[0].toLowerCase()===r.at(-1).toLowerCase()) r=reduced(r.slice(1)+r[0])
  return r
}
const C=[S]
for(const j of [1,2,3,4]) for(const k of five) {
  const b=block(0,mod(k+j)), c=block(0,k), t=red(b+inv(c))
  const y=range(k).reduce(z=>theta(z),block(j,5))
  assert.equal(y,conj(S,t))
  C.push(y)
}
const pairs=[]
for(const [i,x] of C.entries()) for(let j=0;j<i;j++){
 const z=cyclic(toFree(inv(x)+C[j]))
 pairs.push(z.length)
}
assert.equal(pairs.length,210)
const sizes=pairs
assert.equal(Math.min(...sizes),74)
assert.equal(Math.max(...sizes),142)
const short='ABaabAbaBABAbaBaBAbbAbabaBAAbaBBaBABBAbaaBABabAbABababABBABaBabAABabbabAbb'
assert.equal(short.length,74)
assert.equal(cyclic(toFree(inv(theta(block(2,5)))+S)),short)
console.log('210 cyclic lengths, minimum 74, maximum 142. A shortest comparison:',short)
