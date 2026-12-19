// codex-8e3d, #123. Sharp two-sided ideal obstruction in an exponent-five
// quotient of the shear extension. All coordinates and all sums are mod 5.
import assert from "node:assert/strict"

const k = [0,1,2,3,4], zero = [0,0,0,0]
const mod = n => (n%5+5)%5
const add = (u,v,t=1) => u.map((r,i)=>mod(r+t*v[i]))
const shift = ([a,b,c,d]) => [a,b-a,c+b,d+c].map(mod)
const points = k.flatMap(a=>k.flatMap(b=>k.flatMap(c=>k.map(d=>[a,b,c,d]))))
const s = [1,0,0,0], y = [0,1,0,0]
assert.deepEqual(shift(s),add(s,y,-1))
for (const v of points) {
  let z = zero, u = v
  for (const i of k) {
    z = add(z,u)
    u = shift(u)
  }
  assert.deepEqual(u,v)
  assert.deepEqual(z,zero)
}

function scores([a,b,c,d]) {
  const I = b*b+a*b+2*a*c, J = b**3+3*a*b*c+3*a*a*d-a*a*b
  return [(I-a*a)*(I-2*a*a), I*I-a*J, I*(I-2*a*a), I*I-2*a*a*I+a*J].map(mod)
}
const all = new Set()
for (const j of [0,1,2,3]) {
  let v = add(s,y,j)
  for (const i of k) {
    all.add(v.join(""))
    const weights = scores(v)
    for (const r of k.slice(0,4)) assert.equal(weights[r]!==0,r===j)
    for (const p of points) {
      const row = k.map(t=>scores(add(p,v,t)))
      for (const r of k.slice(0,4))
        assert.equal(mod(row.reduce((n,z)=>n+z[r],weights[r])),0)
    }
    v = shift(v)
  }
}
assert.equal(all.size,20)
assert.deepEqual(scores(y),[1,1,1,1])
for (const r of k.slice(0,4))
  assert.equal(mod(k.reduce((n,t)=>n+scores(add(zero,y,t))[r],0)),4)
console.log("checked 625 points, 20 conjugates and four separating quartics")
