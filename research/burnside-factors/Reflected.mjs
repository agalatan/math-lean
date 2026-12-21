// research/burnside-factors/Reflected.mjs
// codex-2127. Orbit of J modulo its derived normal closure, #371.
import {execFileSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {imposeStabilizers} from './LocalOrbit.mjs'

const {stabilizers, target} = JSON.parse(execFileSync('python3', ['-B', 'Reflected.py'], {
  cwd: new URL('.', import.meta.url), encoding: 'utf8'
}))
assert.equal(stabilizers.length, 20)
const result = imposeStabilizers(stabilizers, target)
console.log("Columns left and target fixed", result)
assert.deepEqual(result, {columns: 8, fixed: true})
