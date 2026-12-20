// research/burnside-star/code/circuits/StarSupport.mjs
// codex-2127 · research only, task #189
// Node >=20, companion ../Hww.mjs. Computes in H_R, not in H.
import assert from 'node:assert/strict'
import {mod,zero,mul,inv,bracket,product,power,ad,a,b,v,closure} from '../Hww.mjs'

const comm = (xs,ys) => xs.flatMap(x=>ys.map(y=>bracket(x,y)))
const series = g => {
  const bases=[closure(g)]
  while (bases.at(-1).length) {
    const next=closure(comm(bases.at(-1),g),g)
    assert(next.length<bases.at(-1).length)
    bases.push(next)
  }
  return bases
}
const dims = s => s.map(row=>row.length)
const plus = (x,y) => product([power(x,3),y,power(x,3)])
const diff = w => w.slice(1).map((u,i)=>plus(u,inv(w[i])))
const same = assert.deepEqual
function check(h) {
  const G=series(h)
  same(dims(G),[12,8,5,1,0])
  for (const c of comm(G[1],G[1])) same(c,zero())
  const [x,y,z,t]=[h[0],diff(h)[0],diff(diff(h))[0],diff(diff(diff(h)))[0]]
  const [A,B,C]=[y,z,t].map(w=>bracket(x,w))
  const [M,Q,O,P]=[bracket(x,A),bracket(y,A),bracket(x,C),bracket(y,B)]
  const R=bracket(x,Q)
  ;[[x,y,z,t],[A,B,C],[M,Q,O,P],[R]].forEach((row,i)=>{
    same(closure([...row,...G[i+1]]).length,G[i].length)
  })
  // Congruences in gamma_i / gamma_(i+1). G[0] is the whole group.
  function layer(i,g,w=zero()) {
    same(closure([...G[i],mul(g,inv(w))]).length,G[i].length)
  }
  layer(2,bracket(y,z),C)
  layer(3,bracket(y,t),inv(mul(O,P)))
  same(bracket(z,t),zero())
  layer(3,bracket(z,A),mul(P,inv(O)))
  layer(3,bracket(x,B),mul(power(Q,3),power(P,2)))
  for(const g of [bracket(y,C),bracket(z,B),bracket(z,C),...comm([t],[A,B,C])])layer(3,g)
  for(const g of [bracket(x,O),bracket(x,P),...comm([z],[Q,O,P])])same(g,zero())

  // Smallest example, with failure of the lift detected by a balanced relation.
  const T=product([t,power(B,2),inv(M)])
  same(bracket(y,T),bracket(z,A))
  same(dims(series([y,z,T,A])),[7,3,0])

  // An order-5^9 triple, also treated in burnside-star/notes/Local.md.
  const l=ad(inv(h[1]),h[0]), d=h[3], u=mul(h[1],inv(h[2]))
  const triple=(a,b,c)=>bracket(bracket(a,b),c)
  same(bracket(mul(l,inv(d)),u),product([
    inv(triple(l,d,l)),power(triple(l,u,l),2),inv(triple(l,u,u))]))
  same(dims(series([l,d,u])),[9,6,4,1,0])

  // For all 25 hyperplanes not equal to <y,z,t> but containing
  // <t,y+kz>, the full inverse image detects the class.
  for(let k=0;k<5;k++) for(let i=0;i<5;i++){
    const u=mul(y,power(z,k)), w=mul(x,power(z,i))
    same(closure(comm(G[1],[u,w,t])).length,5)
  }
  console.log('Checked H_R layers, sharp order 5^7, order 5^9 triple and all 25 transverse hyperplanes.')
}
check(v)
const c=ad(inv(b),a), l=ad(b,a)
check(Array.from({length:5},(_,i)=>product([power(c,-i),power(a,-i),l,power(a,i-1),power(c,i+1)])))

// f on V in e_0,...,e_3 coordinates
const f=([a,b,c,d],[r,s,t,u])=>mod(a*(s-u)-(b-d)*r)
const y=[-1,1,0,0], z=[1,-2,1,0], t=[-1,3,-3,1]
same([f(y,t),f(z,t),f([1,0,0,-1],[0,1,-1,0])],[4,0,1])
console.log('First marking verified on both witnesses.')

// The second marking uses g = chi wedge (0,1,1,1). Use the same
// forward differences as the group calculation above.
const x=[1,0,0,0], betaPrime=v=>v[1]+v[2]+v[3]
const g=(v,w)=>mod(v[0]*betaPrime(w)-w[0]*betaPrime(v))
same([x,y,z,t].map(v=>v[0]),[1,-1,1,-1])
same([x,y,z,t].map(betaPrime),[0,1,-1,1])
same([mod(g(x,t)-g(y,z)),g(y,t),g(z,t)],[1,0,0])
console.log('Second marking verified on the three area generators.')
