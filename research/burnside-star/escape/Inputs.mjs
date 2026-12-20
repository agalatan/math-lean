// codex-2f29. Cross-check data used by the independent implementations.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {rows} from '../../burnside-5/tools/hww.mjs'
import {pass,cs2,act} from './StemConstraints.mjs'
const read = f => readFileSync(new URL(f,import.meta.url),'utf8')
const table = JSON.parse(read('../../burnside-infinity/positive/Checks/HWW.hpp')
  .split('R"hww(')[1].split(')hww"')[0])
assert.deepEqual(rows,table)
const cpp=read('Private.cpp'), lean=read('Cost.lean'), header=read('Projection.hpp')
const numbers = s => s.match(/[0-9]+/g).map(Number)
for (const name of ['countWeights','lengthWeights']) {
  const values=numbers(cpp.split('Prices '+name+'={')[1].split('};')[0])
  assert.equal(values.length,150)
  assert.deepEqual(values,numbers(lean.split('def '+name+' : Weights 75 := ![')[1].split(']')[0]))
}
assert.equal(header.split('const string S="')[1].split('"')[0],pass.join(' '))
assert.equal(header.split('const string T="')[1].split('"')[0],act.join(' '))
assert.equal(cpp.split('const string totals="')[1].split('"')[0],cs2.join(''))
assert.equal(cs2.join(''),'243411444314111433')
console.log('HWW tables, root lists, totals and both weight arrays agree.')
