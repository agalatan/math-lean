// research/burnside-factors/Incidence.mjs
// Test equality in the 24-root bound in Gaps.md, using all projected area sums.
import assert from 'node:assert/strict'

const k = [0,1,2,3,4], good = [0,1,4]
const mod = n => (n%5+5)%5
// IDs 5*x+y are affine, 25+m is the point at infinity of slope m,
// with m=5 denoting the vertical direction.
const points = Array.from({length:31},(_,i)=>i)
const at = (x,y)=>5*x+y
const grid = good.flatMap(x=>good.map(y=>at(x,y)))
const base = [...grid,25,30]
const extra = points.filter(p=>!base.includes(p))
const coords = p=>p<25 ? [Math.floor(p/5),p%5,1] : p===30 ? [0,1,0] : [1,p-25,0]
const lines = []
for(const m of [...k,5]) for(const b of k) {
  lines.push([...k.map(t=>m===5 ? at(b,t) : at(t,mod(m*t+b))),25+m])
}
lines.push([25,26,27,28,29,30])
const tangent = lines.filter(l=>l.filter(p=>base.includes(p)).length===1 && l.some(p=>grid.includes(p)))
assert.equal(tangent.length,6)

// At each allowed point p the unknown is a linear form in three variables.
// Its value on p is given. On a line the sum of the forms vanishes at
// the first two (hence all) points. Use a constant final column.
function consistent(support) {
  const basis = []
  function equation(pts,q,rhs) {
    const row = support.flatMap(p=>pts.includes(p) ? coords(q) : [0,0,0])
    row.push(rhs)
    for(let i=0;i<row.length-1;i++) if(row[i]) {
      if(!basis[i]) {
        const a = [0,1,3,2,4][row[i]]
        basis[i]=row.map(x=>mod(a*x))
        return true
      }
      const c=row[i]
      for(let j=i;j<row.length;j++) row[j]=mod(row[j]-c*basis[i][j])
    }
    return row.at(-1)===0
  }
  for(const p of support) {
    const [x,y,z]=coords(p)
    if(!equation([p],p,mod(z*(1+x*x)*(1+y*y)))) return false
  }
  return lines.every(l=>l.slice(0,2).every(q=>equation(l,q,0)))
}

let covers=0
const solutions=[]
for(const a of extra) for(const b of extra) if(a<b) for(const c of extra) if(b<c) {
  const triple=[a,b,c]
  if(tangent.some(l=>!triple.some(p=>l.includes(p)))) continue
  covers++
  if(consistent([...base,...triple])) solutions.push(triple.join(','))
}
assert.equal(covers,12)
const expected = [2,3].flatMap(h=>[good.map(x=>at(x,h)),good.map(y=>at(h,y))])
assert.deepEqual(solutions.sort(),expected.map(v=>v.join(',')).sort())
console.log('Three-point covers',covers,'compatible extra rows or columns',solutions.length)
