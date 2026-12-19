// product24/compact.mjs
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import * as G from './group.mjs'
const {Z,nodes,roots,product}=JSON.parse(readFileSync('Compact-13-24.json'))
assert.equal(roots.length,24)
assert.deepEqual(nodes[product],roots.map(i=>[i,'5']))
assert.deepEqual(nodes.slice(0,2),['x','y'])
const values=[G.x,G.y]
for (const row of nodes.slice(2)){
  const value=row.reduce((p,[i,k])=>G.prod(p,G.pw(values[i],BigInt(k))),G.unit())
  values.push(value)
}
const goal=G.word(Z)
console.log('Target',G.show(goal))
console.log('Product',G.show(values[product]))
console.log('Final discrepancy',G.show(G.prod(G.inv(values[product]),goal))||'identity')
assert.deepEqual(values[product],goal)
