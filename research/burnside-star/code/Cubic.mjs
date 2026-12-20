// research/burnside-star/code/Cubic.mjs
// codex-2127. Run with node code/Cubic.mjs from research/burnside-star.
// The finite input uses HWW arithmetic. The remaining checks are formal in F_5.
import assert from 'node:assert/strict'
import { v, product, zero, mul, inv, power, bracket, closure, mod, ad } from './Hww.mjs'

const lower = [null, closure(v)]
for (let i=1;i<=4;i++) {
  lower.push(closure(lower[i].flatMap(a=>v.map(b=>bracket(a,b))),v))
}
assert.deepEqual(lower.slice(1).map(a=>a.length),[12,8,5,1,0])
const same = (i,g,h=zero()) =>
  assert.equal(closure([...lower[i],mul(g,inv(h))]).length,lower[i].length)
const spanning = (i,gens) =>
  assert.equal(closure([...lower[i+1],...gens]).length,lower[i].length)
for (const k of [2,3]) assert.deepEqual(product(v.map((_,i)=>v[k*i%5])),zero())
assert.deepEqual(product(v.map(a=>power(a,2))),zero())

// The extra generator used to reduce to the case d=3.
const lift = (i,j) => ad(power(v[0],i),v[j])
assert.deepEqual(product([
  inv(lift(4,1)),lift(0,3),inv(lift(1,2)),lift(3,2),
  lift(0,2),inv(lift(0,3)),lift(0,1),inv(lift(4,2))
]),zero())

// A palindromic product adds logarithms modulo the third lower central group.
const plus = (a,b) => product([power(a,3),b,power(a,3)])
const difference = w => w.slice(1).map((u,i)=>plus(u,inv(w[i])))
const [x,y,z,t] = [0,1,2,3].map(n=>{
  let w=v
  while (n--) w=difference(w)
  return w[0]
})
const [A,B,C] = [y,z,t].map(a=>bracket(x,a))
spanning(2,[A,B,C])
same(3,bracket(y,z),C)
same(3,bracket(y,t))
same(3,bracket(z,t))

const [M,Q,O,P] = [bracket(x,A),bracket(y,A),bracket(x,C),bracket(y,B)]
spanning(3,[M,Q,O,P])
same(4,bracket(x,B),mul(power(Q,3),power(P,2)))
for (const g of [bracket(y,C),bracket(z,B),bracket(z,C)]) same(4,g)
same(4,bracket(y,t),mul(power(O,4),power(P,4)))
console.log('HWW. Checked both stars, N, delta, dimensions and all degree-two and degree-three comparisons.')

// Formal class-three calculation, in the order M,Q,O,P,D0,E,F,G.
const basis = n => Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)))
const add = (a,b) => a.map((q,i)=>mod(q+b[i]))
const scale = (k,a) => a.map(q=>mod(k*q))
const sub = (a,b) => add(a,scale(-1,b))
const linear = (a,rows) => a.map((k,i)=>scale(k,rows[i])).reduce(add)
const [m,q,o,p,d0,e,f,g] = basis(8)
const nil = scale(0,m)
const xb = add(d0,add(scale(3,q),scale(2,p)))
// Rows x,y,z,t and columns A,B,C. Four entries follow from Jacobi.
const cubic = [
  [m,xb,o],
  [q,p,e],
  [sub(p,o),f,g],
  [e,g,nil]
]
const action = (u,b) => linear(u,cubic.map(row=>linear(b,row)))
const shift1 = ([i,j,k,l]) => [i,mod(i+j),mod(j+k),mod(k+l)]
const shift2 = ([i,j,k]) => [i,mod(i+j),mod(i+2*j+k)]
const shiftedProducts = basis(4).map(u=>basis(3).map(b=>action(shift1(u),shift2(b))))
const [[tm,txb,to],[tq,tp,te],[,tf,tg]]=shiftedProducts
const td0 = sub(txb,add(scale(3,tq),scale(2,tp)))
const shift3 = u=>linear(u,[tm,tq,to,tp,td0,te,tf,tg])
const delta = u=>sub(shift3(u),u)
assert.deepEqual(cubic.map(row=>row.map(shift3)),shiftedProducts)
assert.deepEqual([o,p,d0,e,f,g].map(delta),[
  e,add(f,add(scale(2,e),scale(2,g))),scale(3,g),g,scale(3,g),nil
])
assert.deepEqual(delta(delta(scale(4,add(o,p)))),scale(4,g))
const killG = v=>v.slice(0,7)
const zt = killG(delta(scale(4,add(o,p))))
assert.deepEqual(zt,killG(add(scale(2,e),scale(4,f))))

// The exterior-square coordinates xy,xz,xt,yz,yt,zt retain the possible
// degree-three parts of the brackets. Nested brackets use only grade two.
const pairs = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
const wedge = (a,b) => pairs.map(([i,j])=>mod(a[i]*b[j]-a[j]*b[i]))
const grade = ([i,j,k,l])=>[i,j,mod(k+l)]
for (const a of basis(4)) for (const b of basis(4))
  assert.deepEqual(grade(wedge(shift1(a),shift1(b))),shift2(grade(wedge(a,b))))
function bch(step) {
  let s=Array(4).fill(0), pair=Array(6).fill(0), third=nil
  for (let i=0;i<5;i++){
    let u=basis(4)[0]
    for(let n=(step*i)%5;n>0;n--) u=shift1(u)
    const w=wedge(s,u)
    // 1/2 = 1/12 = 3 mod 5. The pair variable already includes 1/2.
    third=add(third,scale(3,sub(action(sub(s,u),grade(w)),action(u,grade(pair)))))
    pair=add(pair,scale(3,w))
    s=add(s,u)
  }
  assert.deepEqual(s,[0,0,0,0])
  return [scale(2,pair),killG(third)]
}
const [r1,c1]=bch(1),[r2,c2]=bch(2)
assert.deepEqual(bch(4),[scale(-1,r1),c1])
assert.deepEqual(bch(3),[scale(-1,r2),c2])
assert.deepEqual(r1,[0,0,3,2,3,1])
assert.deepEqual(sub(r2,scale(3,r1)),[0,0,0,0,0,1])
const outputs = [
  add(sub(c2,c1),scale(3,zt)), sub(sub(c2,c1),scale(3,zt)),scale(6,c1)
]
console.log({c1,c2,outputs})
assert.deepEqual(c1,[0,0,0,0,1,1,2])
assert.deepEqual(c2,[0,0,0,0,4,0,1])
assert(outputs.every(row=>row.slice(0,4).every(x=>x===0)))
const matrix = outputs.map(row=>row.slice(4))
assert.deepEqual(matrix,[[3,0,1],[3,3,2],[1,1,2]])
const [[a1,a2,a3],[b1,b2,b3],[c,d,h]] = matrix
assert.equal(mod(a1*(b2*h-b3*d)-a2*(b1*h-b3*c)+a3*(b1*d-b2*c)),2)
console.log('Formal check passed. The cubic spanning matrix has determinant 2 in F_5.')
