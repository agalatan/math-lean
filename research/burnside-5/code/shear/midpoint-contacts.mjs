// codex-8e3d · #799. Run node research/burnside-5/code/shear/midpoint-contacts.mjs
import assert from 'node:assert/strict'
import {a, h as b, first, inv, pow, one, bracket, mul, basis}
  from '../../../burnside-pentagon/collect.mjs'

const by = (x,y) => mul(inv(y),x,y)
const mid = (x,y) => mul(pow(mul(x,y,y,x),2),x,y)
const rec = [0,1,3,2,4] // reciprocal on the four units
const eq = assert.deepEqual

function evaluate(X,Y) {
  const A = mid(X,inv(Y)), C = mid(inv(Y),inv(X))
  const P = mid(pow(X,3),pow(Y,3))
  const h = mul(A,inv(C)), v = mul(inv(P),A), t = by(v,pow(Y,2))
  const V = by(Y,inv(A))
  eq(mid(inv(V),inv(X)),A)
  const E = pow(V,3), D = pow(mul(pow(X,3),E),3)
  eq(pow(mul(D,inv(E)),3),mul(X,pow(Y,3),X))
  return {A,C,P,h,v,t,V}
}

// A triangular generating set for a subgroup of R x R, first factor first.
// A pivot in the second factor means the projection to the first has kernel.
const pivot = ([x,y]) => first(x)>0 ? first(x) : first(y)>0 ? first(y)+34 : -1
const op = (f,[x,y],[z,w]) => [f(x,z), f(y,w)]
const power = ([x,y],i) => [pow(x,i),pow(y,i)]
function graph(gens) {
  const table = [], list = []
  function add(row) {
    for (let j; (j=pivot(row))>0;) {
      const k = j>34 ? row[1][j-34] : row[0][j]
      if (!table[j]) {
        table[j] = power(row,rec[k])
        list.push(table[j])
        return
      }
      row = op(mul,row,power(table[j],5-k))
    }
  }
  for (const g of gens) add(g)
  for (let i=1; i<list.length; ++i)
    for (let j=0; j<i; ++j) add(op(bracket,list[i],list[j]))
  return table.filter(Boolean).map(pivot)
}
const pivots = (...gens) => graph(gens.map(g=>[g,one]))

// Use a,b here as the free coordinates c,u of the note.
const c = a, u = b, X = mul(c,by(c,u)), Y = by(X,c)
for (const [x,y,expected] of [
  [a,b,[7,6,19,-1,-1]], [a,by(a,b),[15,15,-1,-1,-1]],
  [X,Y,[-1,-1,-1,-1,-1]]
]) {
  const {h,t} = evaluate(x,y), k = bracket(h,t)
  const row = [h,t,k,bracket(k,h),bracket(k,t)].map(first)
  eq(row,expected)
  const pos = pivots(t,h)
  eq(pos,expected[0]===7 ? [6,7,19] : expected[0]===15 ? [15,16] : [])
  console.log('pair',row,'subgroup pivots',pos)
}

const {A,C,P,h,v,V} = evaluate(X,Y)
eq(h,one)
eq(v,one)
eq(A,C)
eq(A,P)
eq(A,mid(pow(Y,2),pow(X,3)))
const d = i => mul(c,pow(inv(A),(5+i)%5))
eq(by(X,d(1)),V)
assert.notDeepEqual(Y,V)

const Lrows = [1,3,4,6,9,11,15,16,19,23,24,29,32,34]
const Krows = [1,4,6,16,24,29]
eq(graph([[c,d(1)],[X,X]]),Lrows)
eq(graph([[Y,V],[X,X]]),Krows)
eq(pivots(d(1),X),Lrows)
eq(pivots(V,X),Krows)
console.log('log orders of L and K',Lrows.length,Krows.length)

// Refine C_R(X) inside R' one central coordinate at a time.
// Normalize a pivot to value one and take generators of the kernel.
let gens = Array.from({length:32},(_,i)=>basis(i+3))
for (let i=1; i<=34; ++i) {
  const vals = gens.map(w=>bracket(X,w)[i]), k = vals.findIndex(Boolean)
  if (k<0) continue
  const p = pow(gens[k],rec[vals[k]]), table = []
  function add(w) {
    for (let j; (j=first(w))>0;) {
      if (!table[j]) { table[j] = pow(w,rec[w[j]]); return }
      w = mul(w,pow(table[j],5-w[j]))
    }
  }
  for (const [j,w] of gens.entries()) {
    if (j===k) continue
    let r = mul(w,pow(p,(5-vals[j])%5))
    for (let t=0; t<5; ++t) { add(r); r=by(r,p) }
  }
  gens = table.filter(Boolean)
}
eq(gens.map(first),[11,16,23,25,26,29,32,34])
for (const e of gens) {
  eq(bracket(X,e),one)
  eq(e[12],0)
}
console.log('centralizer pivots in the derived group',gens.map(first))

for (let i=0; i<5; ++i) {
  const x = d(i)
  for (const k of [1,2]) for (const s of [1,-1]) {
    const F = n => mul(pow(X,(n+5)%5),x,pow(X,(5-s*n)%5))
    const M = mul(pow(mul(F(k),inv(F(-k))),2),F(k))
    eq(M,d(i+s*k*k))
  }
  if (i===0) continue
  const z = mul(u,pow(basis(4),2*i%5),pow(basis(6),3*i%5),
    pow(basis(7),i),pow(basis(9),2*i%5),pow(basis(10),2*i%5))
  const error = mul(inv(by(x,z)),inv(x),X)
  eq(first(error),12)
  eq(error[12],5-i)
  eq(Array.from({length:9},(_,j)=>first(bracket(x,basis(j+2)))),
    [3,4,6,7,11,9,10,11,13])
  for (const j of [6,9]) eq(bracket(x,basis(j))[12],0)
  for (let j=11; j<=12; ++j) for (const g of [a,b]) {
    const f = first(bracket(basis(j),g))
    assert.ok(f===-1 || f>12)
  }
  console.log('translation',i,'coordinate 12 discrepancy',error[12])
}

// codex-8e3d, #801. Check the precise class-four coordinates from S177.
const independent = evaluate(a,b)
eq(independent.h.slice(1,9),pow(basis(7),4).slice(1,9))
eq(independent.t.slice(1,9),mul(pow(basis(6),2),pow(basis(8),2)).slice(1,9))

// S178. Now a,b are independent marks c,e of the intermediate group.
// In weight >= 7 multiplication is addition. The tail has dimension 20.
function rank(rows) {
  const T = []
  for (const w of rows) {
    const r = Array.from(w)
    for (let j=0; j<r.length; ++j) {
      if (!r[j]) continue
      if (!T[j]) {
        T[j] = r.map(x=>x*rec[r[j]]%5)
        break
      }
      const k = 5-r[j]
      for (let i=j; i<r.length; ++i) r[i] = (r[i]+k*T[j][i])%5
    }
  }
  return T.filter(Boolean).length
}
const seeds = [], list = [], edges = new Set()
function edge(i,j) {
  assert.ok(i<j && j<list.length)
  edges.add(i+','+j)
}

for (const sign of [1,-1]) {
  const r = a, d = sign===1 ? b : inv(b)
  const x = mul(r,d), y = mul(d,r)
  const {h,v,t} = evaluate(x,y)
  seeds.push(h,t)
  const base = list.length
  const p = [one,r,inv(d),pow(r,2),d]
  const q = p.slice()
  if (sign===1) q[4] = pow(d,2)
  list.push(...q.map(g=>by(h,g)),...p.map(g=>by(v,mul(g,pow(y,2)))))
  eq(list[base],h)
  eq(list[base+5],t)
  for (const j of [base,base+5]) {
    for (const [k,l] of [[1,3],[2,4]]) {
      edge(j,j+k)
      edge(j,j+l)
      edge(j+k,j+l)
    }
  }
  for (const [i,j,z] of [[0,0,pow(y,2)],[1,1,pow(x,2)],[2,2,pow(x,2)],
                         [1,2,x],[2,1,pow(x,3)]]) {
    eq(mul(p[j],pow(y,2),inv(q[i])),z)
    edge(base+i,base+5+j)
  }
  // With independent c,e all length-five left-normed generator
  // brackets on x,y vanish through weight seven.
  let row = [bracket(x,y)]
  for (let j=0; j<3; ++j) row = row.flatMap(z=>[bracket(z,x),bracket(z,y)])
  for (const z of row) assert.ok(first(z)===-1 || first(z)>18)
}
for (const z of list) assert.ok(first(z)>=15)
const vectors = seeds.map(z=>z.slice(15,19))
eq(vectors.map(w=>w.join('')),['4424','1242','1124','4342'])
eq(rank(vectors),4)
eq(list.length,20)
eq(rank(list.map(z=>z.slice(15))),20)
eq(edges.size,34)
console.log('layers',rank(vectors),list.length,'pairs',edges.size)
