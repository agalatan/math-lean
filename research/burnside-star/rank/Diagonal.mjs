// codex-8e3d · task #207. See Diagonal.md for the proof and assumptions.
// Run from research/burnside-star with node rank/Diagonal.mjs.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const h = await import(pathToFileURL(process.cwd() + '/code/Hww.mjs').href)

const mod = n => (n % 5 + 5) % 5
const times = (n, f) => Array.from({length: n}, (_, i) => f(i))
const basis = times(13, i => times(13, j => Number(i === j)))
const [x,y,z,t,a,b,m,u,v,w,r,p,q] = basis
const zero = times(13, () => 0)
const scale = (k,f) => f.map(e => mod(k*e))
const add = (f,g) => f.map((e,i) => mod(e+g[i]))
const sum = (...fs) => fs.reduce(add,zero)
const sub = (f,g) => add(f,scale(-1,g))
const linear = (f,rows) => sum(...f.map((k,i) => scale(k,rows[i])))
const inverse = [0,1,3,2,4] // index zero is unused
const lead = f => f.findIndex(Boolean)
function span(rows) {
  const pivots = []
  for (let f of rows) {
    for (let i=0; i<f.length; i++) if (f[i]) {
      if (!pivots[i]) {
        pivots[i] = scale(inverse[f[i]],f)
        break
      }
      f = sub(f,scale(f[i],pivots[i]))
    }
  }
  return pivots.filter(Boolean)
}
const rank = rows => span(rows).length

// The ordered basis is triangular even though m precedes u.
const table = [
  [x,y,a], [x,z,b], [x,t,sum(u,scale(-1,r),scale(2,w),scale(-1,p))],
  [x,a,m], [x,b,sum(scale(3,v),scale(2,w))], [x,m,sum(scale(-1,p),scale(3,q))],
  [x,u,sub(w,r)], [x,v,p], [x,w,scale(3,q)], [x,r,scale(3,q)],
  [a,b,scale(3,q)], [y,z,u], [y,t,sum(r,scale(3,w),p,q)],
  [y,a,v], [y,b,w], [y,m,p], [z,t,scale(-1,q)], [z,a,r], [z,m,q], [t,a,scale(3,q)]
].map(([f,g,c]) => [lead(f),lead(g),c])
for (const [i,j,c] of table) assert(i < j && j < lead(c))
function br(f,g) {
  const out = zero.slice()
  for (const [i,j,c] of table) {
    const k = mod(f[i]*g[j]-f[j]*g[i])
    if (k) for (let l=j+1; l<c.length; l++) out[l] = mod(out[l]+k*c[l])
  }
  return out
}
for (const f of basis) for (const g of basis) for (const h of basis)
  assert.deepEqual(sum(br(f,br(g,h)),br(g,br(h,f)),br(h,br(f,g))),zero)
const brackets = (A,B) => span(A.flatMap(f => B.map(g => br(f,g))))
const lower = [basis]
for (let i=0; i<4; i++) lower.push(brackets(lower[i],basis))
assert.deepEqual(lower.map(row => row.length), [13,9,6,2,0])
assert.deepEqual(brackets(lower[1],lower[1]), [q])
const A = basis.slice(1)
const Ap = brackets(A,A)
assert.equal(Ap.length,6)
assert.equal(rank([...Ap,u,v,w,r,p,q]),6)
assert.deepEqual(brackets(A,Ap),[])
assert.deepEqual(brackets([q],basis),[])

// All denominators in BCH through class four are units modulo five.
// 1/2 = 1/12 = 3 and -1/24 = 1.
function bch(f,g) {
  const c = br(f,g)
  return sum(f,g,scale(3,c),scale(3,br(sub(f,g),c)),br(g,br(f,c)))
}
const prod = list => list.reduce(bch,zero)
const power = (f,i) => scale(i,f)
const comm = (f,g) => prod([power(f,-1),power(g,-1),f,g])
const marks = times(5,i => sum(x,scale(i,y),scale(i*(i-1)/2,z),
  scale(i*(i-1)*(i-2)/6,t),scale(i===4 ? 2 : 0,q)))
assert.equal(rank([...marks,...lower[1]]),13)
const star = k => prod(times(5,i => marks[k*i%5]))
assert.deepEqual([star(1),star(4),star(2),star(3)],[zero,zero,scale(-1,q),zero])

// T and tau on generators are prescribed by shifting or reflecting the marks.
// Extend on the basis by the indicated brackets, then check every bracket.
function action(X,Y,Z,U) {
  const B1 = br(X,Y), B2 = br(X,Z), M = br(X,B1)
  const rows = [X,Y,Z,U,B1,B2,M,br(Y,Z),br(Y,B1),br(Y,B2),br(Z,B1),br(Y,M),br(Z,M)]
  const op = f => linear(f,rows)
  for (const f of basis) for (const g of basis)
    assert.deepEqual(op(br(f,g)),br(op(f),op(g)))
  return op
}
const c = scale(2,q)
const T = action(add(x,y),add(y,z),add(z,t),add(t,c))
const tau = action(scale(-1,x),sub(add(sub(y,z),t),c),
  sum(scale(-1,z),scale(2,t),scale(-3,c)),add(t,scale(-3,c)))
for (const f of basis) {
  assert.deepEqual(T(T(T(T(T(f))))),f)
  assert.deepEqual(tau(tau(f)),f)
  assert.deepEqual(T(tau(T(tau(f)))),f)
}
for (const [i,f] of marks.entries()) {
  assert.deepEqual(T(f),marks[(i+1)%5])
  assert.deepEqual(tau(f),scale(-1,marks[mod(-i)]))
}

// Central extension check in HWW x BCH. First eliminate the HWW coordinates,
// then the 13 Lie coordinates. All products use group multiplication.
const pair = ([g,f],[h1,f1]) => [h.mul(g,h1),bch(f,f1)]
const one = [h.zero(),zero]
const pow = (g,i) => times(mod(i),() => g).reduce(pair,one)
const commPair = (g,f) => pair(pow(pair(f,g),-1),pair(g,f))
const coords = ([g,f]) => g.slice(1).concat(f)
const paired = marks.map((f,i) => [h.v[i],f])
const pivots = []
function insert(g) {
  for (let i=0; i<47; i++) {
    const k = coords(g)[i]
    if (!k) continue
    if (!pivots[i]) {
      pivots[i] = g
      return
    }
    const l = coords(pivots[i])[i]
    g = pair(g,pow(pivots[i],-k*inverse[l]))
  }
  assert.deepEqual(g,one)
}
paired.forEach(insert)
for (;;) {
  const old = pivots.filter(Boolean)
  for (const a of old) for (const b of old) {
    const d = commPair(a,b)
    if (lead(coords(d)) >= 0)
      assert(lead(coords(d)) > Math.max(lead(coords(a)),lead(coords(b))))
    insert(d)
  }
  if (old.length === pivots.filter(Boolean).length) break
}
const B = pivots.filter(Boolean)
for (const g of B) assert.deepEqual(times(5,() => g).reduce(pair,one),one)
assert.equal(pivots.slice(0,34).filter(Boolean).length,12)
const residuals = pivots.slice(34).filter(Boolean)
assert.deepEqual(span(residuals.map(g => g[1])),[q])
console.log('Paired pivots over G and over 1:',B.length-residuals.length,residuals.length)

// Independent HWW size checks, including the two ranks used in the note.
const G = h.closure(h.v)
const derived = H => h.closure(H.flatMap(f => H.map(g => h.bracket(f,g))),H)
const Gp = derived(G)
const G3 = h.closure(Gp.flatMap(f => G.map(g => h.bracket(f,g))),G)
const AR = h.closure(h.v.flatMap(f =>
  times(5,i => h.ad(h.power(h.v[0],i),h.mul(f,h.inv(h.v[0]))))))
const ARp = derived(AR)
assert.deepEqual([G,Gp,G3,AR,ARp].map(L => L.length),[12,8,5,11,5])
assert.equal(derived(Gp).length,0)

// The same group words in the BCH model and the finite image.
function words(marks,prod,power,comm,same=assert.deepEqual) {
  const x = marks[0]
  const d = [1,2,3,4].map(i => prod([power(x,i),marks[mod(2*i)],power(x,-i-1)]))
  const Y = d[2]
  const Z = prod([d[0],power(Y,-2)])
  const W = prod([power(d[1],-1),d[0],power(Y,2)])
  const W4 = prod([d[3],power(d[0],-3),power(Y,3)])
  const J = prod(d)
  same(J,prod(times(5,i => marks[mod(2*i)])))
  same(d[0],prod([Z,power(Y,2)]))
  same(d[1],prod([d[0],power(Y,2),power(W,-1)]))
  return {d,Y,Z,W,J,comms:[comm(Y,Z),comm(Y,W),comm(Z,W),comm(Z,W4)]}
}
const Q = words(marks,prod,power,comm)
const F = words(h.v,h.product,h.power,h.bracket)
const reflect = f => prod([x,tau(f),power(x,-1)])
for (const [i,f] of Q.d.entries()) assert.deepEqual(reflect(f),power(Q.d[3-i],-1))
assert.deepEqual(Q.comms,[sum(u,v,scale(-1,w),scale(-1,r)),sum(scale(2,w),r,scale(3,p)),zero,zero])
assert.equal(rank([...Q.comms,Q.J]),3)
assert.equal(rank([...Q.d,...Q.comms]),6)
assert.equal(rank([...Q.d.slice(0,3),...Q.comms]),5)
assert.equal(rank([...lower[1],...Q.d.slice(0,3)]),12)
assert.deepEqual(F.J,h.zero())
assert.deepEqual(F.comms.slice(2),[h.zero(),h.zero()])
const D = h.closure(F.d)
const Dp = derived(D)
const U = h.closure(F.d.slice(0,3))
assert.deepEqual([D,Dp,U,h.closure(F.comms.slice(0,2))].map(H => H.length),[5,2,5,2])
for (const f of D) for (const g of Dp) assert.deepEqual(h.bracket(f,g),h.zero())
assert.equal(h.closure([...Gp,...F.d.slice(0,3)]).length,11)
console.log('log_5 orders G, G prime, gamma_3(G), A_R, A_R prime:',G.length,Gp.length,G3.length,AR.length,ARp.length)
console.log('log_5 orders D_R, D_R prime, U_R:',D.length,Dp.length,U.length)
console.log('Lie checks passed. Model ranks d=3, m=6, diagonal rank 4. Both actions and stars checked.')

// The smaller subgroup generated by d1 d2 d3, W, d4 in the finite image.
const B0 = h.product(F.d.slice(0,3))
const small = h.closure([B0,F.W,F.d[3]])
assert.deepEqual([small.length,derived(small).length], [3,1])
assert.notDeepEqual(h.bracket(B0,F.W),h.zero())
assert.equal(h.closure([...Dp,B0,F.W]).length,4)

// The universal central extension over G, in StarLift section 5 coordinates.
// A raw central correction need not vanish before the map "row" to E.
const {verifyUniversal} = await import('../lifts/StarLift.mjs')
const {pcCover:pc,m:lifts,row,indexKernels} = verifyUniversal()
const powLift = (g,i) => i<0 ? pc.power(pc.inv(g),-i) : pc.power(g,i)
const zeros = times(8,() => 0)
const same = (g,f) => assert.deepEqual(row(pc.mul(g,pc.inv(f))),zeros)
const L = words(lifts,pc.prod,powLift,pc.bracket,same)
const digits = s => [...s].map(Number)
const starRow = digits('10000000')
const positive = digits('00100000')
const C = digits('00002113')
const V = digits('00020210')
const triples = L.comms.slice(0,3).flatMap(b =>
  [L.Y,L.Z,L.W].map(g => row(pc.bracket(g,b))))
assert.deepEqual(row(L.J),starRow)
assert.deepEqual(row(L.comms[2]),C)
assert.deepEqual(row(L.comms[3]),C)
assert.deepEqual(triples,[V,...times(8,() => zeros)])
assert.equal(rank([C,V,starRow]),3)
const smallB = pc.prod(L.d.slice(0,3))
const smallComm = pc.bracket(smallB,L.W)
for (const g of [smallB,L.W]) assert.deepEqual(row(pc.bracket(g,smallComm)),zeros)

// Evaluate the eight natural basis words independently in the BCH model.
function kernelWords(marks,prod,power,comm) {
  const next = a => a.map((f,i) => prod([a[(i+1)%5],power(f,-1)]))
  const y = next(marks), z = next(y), t = next(z)
  const star = k => prod(times(5,i => marks[mod(i*k)]))
  const positive = prod([...'aBBCBBdcEBAeDaBcAeedeeCDbe'].map(c =>
    power(marks[c.toLowerCase().charCodeAt(0)-97],c<'a' ? -1 : 1)))
  const letters = {x:marks[0],y:y[0],z:z[0],t:t[0]}
  return [star(2),star(3),positive,...['yxxz','yxyy','yxzx','yxt','zxz'].map(word =>
    [...word].map(c => letters[c]).reduce(comm))]
}
assert.deepEqual(kernelWords(lifts,pc.prod,powLift,pc.bracket).map(row),
  times(8,i => times(8,j => Number(i===j))))
const modelRow = kernelWords(marks,prod,power,comm).map(g => {
  const k = mod(-g[12]) // J is -q
  assert.deepEqual(g,scale(-k,q))
  return k
})
assert.deepEqual(modelRow,digits('10010320'))
const dot = (a,b) => mod(a.reduce((s,c,i) => s+c*b[i],0))
assert.deepEqual([starRow,C,V,positive].map(g => dot(g,modelRow)),[1,0,0,0])

// Each scalar quotient is normalized at J. Requiring a stable kernel under
// reflection adds exactly the positive basis vector to the rows it kills.
function count(annihilated) {
  const n = rank(annihilated)
  assert.equal(rank([...annihilated,starRow]),n+1)
  return 5**(7-n)
}
const counts = killed => [count([...killed,C,V]),count(killed)]
assert.deepEqual(counts([]),[3125,78125])
const byIndex = indexKernels.map(K => counts([...K,positive]))
assert.deepEqual(byIndex,[[5,125],[5,125],[25,625],[125,3125],[625,15625]])
assert.deepEqual(indexKernels.map(K => K.every(r => !dot(r,modelRow))),
  [false,false,false,true,true])
for (let i=1; i<=4; i++) for (let j=0; j<5; j++) {
  const ell = [i,j,0,3,3,4,3,4]
  assert.deepEqual([starRow,C,V,positive].map(r => dot(r,ell)),[i,0,2,0])
}
console.log('Universal kernel coordinates C, V, model functional:',C.join(''),V.join(''),modelRow.join(''))
console.log('Reflection-stable counts [D_*, smaller subgroup] by index bound:',byIndex)
