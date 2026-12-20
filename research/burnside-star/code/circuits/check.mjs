// research/burnside-star/code/circuits/check.mjs
// codex-2127 · research only, task #189
// Usage: node check.mjs
import {readFileSync} from "node:fs"
import assert from "node:assert/strict"

const source = readFileSync(process.argv[2] ?? new URL('./Reverse.mjs',import.meta.url), 'utf8')
const mod = i => (i%5+5)%5

// The module element y+z1*z+z2*z²+z3*z³ modulo L has free
// coordinates z1,z2-y,z3+y. Count oriented edge contributions.
function checkColumn(q) {
  let x=0, y=0, z1=0, z2=0, z3=0
  const chain = new Map()
  function record(sign) {
    const key=[x,z1,z2-y,z3+y].map(mod).join('')
    chain.set(key, mod((chain.get(key)??0)+sign))
  }
  for(let i=0;i<5;i++){
    for(const c of q){
      if(c.toLowerCase()==='a'){
        record(-1)
        x=mod(x+(c==='a'?1:-1))
        record(1)
      } else {
        assert.match(c,/[bB]/)
        const sign=c==='b'?1:-1
        y+=sign
        z1+=sign*x
        z2+=sign*x*(x-1)/2
        z3+=sign*x*(x-1)*(x-2)/6
      }
    }
    if(i===0) assert(x!==0 || [z1,z2-y,z3+y].some(t=>mod(t)!==0), 'Root outside the two cases: '+q)
  }
  assert([x,y,z1,z2,z3].every(n=>mod(n)===0), q)
  assert([...chain.values()].some(e=>e!==0), 'Zero column: '+q)
}
checkColumn('abABB')
let tables=0
for(const [,start,n,data] of source.matchAll(/check\((\d),(\d+),\d+,\d+,\x60([^\x60]+)\x60/g)){
  const roots=data.trim().split('\n').map(l=>l.split(' ')[1])
  assert.equal(roots.length,Number(n))
  for(const q of roots) checkColumn(q)
  console.log({table:++tables,start,verifiedRoots:roots.length})
}
assert.equal(tables,4)
export {checkColumn}
