import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,h as b,one,mul,inv} from '../../../burnside-pentagon/collect.mjs'

const letters = {a,b,A:inv(a),B:inv(b),v:a,w:b}
const value = word => mul(one,...Array.from(word,c=>letters[c]))
const lines = readFileSync(new URL('../Shlepkin-89.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
const keys = lines.shift().split(',')
assert.equal(lines.length,89)
for (const line of lines) {
  // All fields contain only plain letters, digits and underscores.
  const values = line.split(',')
  assert.equal(values.length,keys.length)
  const row = Object.fromEntries(keys.map((k,i)=>[k,values[i]]))
  assert.deepEqual(value(row.left_ab),value(row.right_ab),row.catalogue_id)
  assert.deepEqual(value(row.changed_generators_relator),one,row.catalogue_id)
  const [x,y] = [value(row.left_vw),value(row.right_vw)]
  const first = x.findIndex((e,i)=>e!==y[i])
  assert(first>0)
  assert.equal(first,Number(row.first_different_HWW_index_if_v_w_independent))
  assert.equal(x[first],Number(row.independent_left_exponent))
  assert.equal(y[first],Number(row.independent_right_exponent))
}
console.log('89 identities in R, all 89 independent pairs separated in R')
