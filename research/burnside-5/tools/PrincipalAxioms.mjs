// burnside-5/tools/PrincipalAxioms.mjs
// Read the successful, normalized output of scripts/check_axioms.py on stdin.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const required = new Set(readFileSync(new URL('../axioms/required.txt', import.meta.url), 'utf8')
  .split(/\r?\n/).map(x => x.trim()).filter(x => x && !x.startsWith('#')))
const lines = readFileSync(0, 'utf8').trimEnd().split(/\r?\n/)
assert.match(lines.pop() ?? '', /^OK: [0-9]+ theorems of burnside-5, /)
const standard = new Set(['propext', 'Classical.choice', 'Quot.sound', 'no axioms'])
const results = new Map()
for (const line of lines) {
  const [name, facts] = line.split(': ')
  if (!required.has(name)) continue
  assert(!results.has(name), 'duplicate report for ' + name)
  const extra = facts.split(', ').filter(a => !standard.has(a))
  for (const a of extra) assert.match(a, /\._native\.native_decide\.ax_1_\d+$/)
  results.set(name, extra)
}
assert.deepEqual(new Set(results.keys()), required)
assert.deepEqual(results.get('Burnside5.finite_of_exact'), [])
const used = new Set([...results.values()].flat())
const free = [...results.values()].filter(row => row.length === 0).length
for (const a of [...used].sort()) console.log(a)
console.log(required.size + ' principal declarations, ' + free + ' using only standard axioms, ' +
  used.size + ' distinct compiler facts')
assert.deepEqual([required.size, free, used.size], [19, 9, 8], 'check the article trust summary')
