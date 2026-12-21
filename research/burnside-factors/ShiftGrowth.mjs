// codex-8e3d, #348. Exact words in C5 * C5. Capitals are inverses.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const flip = c => String.fromCharCode(c.charCodeAt(0)^32)
const inv = w => [...w].reverse().map(flip).join('')
function reduce(w) {
  const runs = []
  for (const c of w) {
    const g = c.toLowerCase()
    assert.ok(g==='a' || g==='b')
    const old = runs.at(-1)?.[0]===g ? runs.pop()[1] : 0
    const n = (old + (c===g ? 1 : 4))%5
    if (n) runs.push([g,n])
  }
  return runs.map(([g,n]) => n<=2 ? g.repeat(n) : flip(g).repeat(5-n)).join('')
}
const eq = (p,q) => assert.equal(reduce(p),reduce(q))
const pow = (w,n) => w.repeat((n%5+5)%5)
const by = (p,q) => inv(q)+p+q
const sub = (w,a,b) => [...w].map(c=>({a,b,A:inv(a),B:inv(b)})[c]).join('')
const x='b', y='abA', z='aabAA'
const indices=[0,1,2,3,4], units=indices.slice(1)
const orbit = (w,i) => by(w,pow(y,-i))
const cells = indices.map(i => by(z+inv(y),pow(y,-3*i)+pow(x,i)))
const line = indices.map(i=>orbit(z,2*i)+inv(orbit(x,-1-i))).join('')
const source = readFileSync(new URL('../burnside-infinity/j2/README.md',import.meta.url),'utf8')
const v = source.match(/^J2 +([abAB]+)$/m)[1]
assert.equal(v.length,42)
eq(v,cells.join(''))
eq(v,line)

const shear3 = w => sub(w,'abbb','b')
const phi = w => by(shear3(w),x)
const tau = w => shear3(sub(w,'a','B'))
eq(tau(z),orbit(inv(z),3))
eq(tau(y),inv(y))
eq(tau(x),inv(x))
eq(tau(v),by(inv(v),x))
eq(phi(v),by(v,z+inv(y)))
for (const i of indices) eq(phi(cells[i]),cells[(i+1)%5])
console.log('J2, two grid products, five rotations and reflection OK')

const word = (X,Y) => [...'byBBYbybYBBybY'].map(c=>
  ({b:X,B:inv(X),y:Y,Y:inv(Y)})[c]).join('')
let tests=0
for (const j of units) {
  const f = w => sub(w,pow(z,-j)+'a',orbit(inv(x),j))
  eq(f(z),inv(z))
  eq(f(y),inv(y))
  for (const l of ['a','b']) eq(f(f(l)),l)
  for (const i of units) {
    const X=pow(x,i), Y=pow(y,j), V=by(X,inv(Y)), u=word(X,Y)
    const p=X+inv(V), q=inv(V)+X
    eq(q,by(p,V))
    eq(u,p+q+inv(p)+inv(q))
    eq(f(p),q)
    eq(f(q),p)
    eq(f(u),inv(u))
    for (const k of units) {
      eq(f(by(u,pow(z,k))),by(inv(u),pow(z,-k)))
      tests++
    }
  }
}
assert.equal(tests,64)
console.log(tests,'shifted reflections OK')
