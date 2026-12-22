// research/burnside-5/code/replay/axioms.mjs
// codex-2127, #565. Compare printed dependencies, without running Lean.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const read = file => readFileSync(file, 'utf8').replaceAll('\r\n', '\n')
const note = read(new URL('./Dependencies.md', import.meta.url))
const blocks = [...note.matchAll(/^~~~text\n([\s\S]*?)\n~~~$/gm)].map(m => m[1])
const labels = ['core', 'j2', 'shlepkin']
assert.equal(blocks.length, labels.length)
const inputs = process.argv.slice(2)
assert.ok(!inputs.length || inputs.length === 3, 'expected zero arguments or three output files')

function declarations(text, label) {
  // Both external runners print one progress line per file. Be strict
  // about everything else, including private names and unknown output.
  const progress = {core: null, j2: /^Checking [\w]+\.lean$/, shlepkin: /^checked \w+$/}
  const lines = text.split('\n').filter(line => !progress[label]?.test(line))
  const rows = new Map()
  for (const line of lines.join('\n').trim().replace(/,\n +/g, ', ').split('\n')) {
    const m = /^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\[\]]+)\])$/.exec(line)
    assert.ok(m, label + ' unexpected line ' + line)
    const [, name, deps] = m
    assert.ok(!rows.has(name), label + ' duplicate ' + name)
    rows.set(name, deps ? deps.split(', ').sort() : [])
  }
  return rows
}

const standard = ['propext', 'Classical.choice', 'Quot.sound']
const seen = new Map()
let printed = 0, compiled = 0
for (const [i, label] of labels.entries()) {
  const snapshot = declarations(blocks[i], label)
  assert.equal(snapshot.size, [4, 65, 48][i], label)
  if (inputs.length) assert.deepEqual(declarations(read(inputs[i]), label), snapshot, label)
  for (const [name, deps] of snapshot) {
    if (seen.has(name)) assert.deepEqual(seen.get(name), deps, name)
    seen.set(name, deps)
    printed++
    if (deps.some(a => a.includes('._native.native_decide.'))) compiled++
    for (const a of deps) {
      assert.ok(standard.includes(a) ||
        /^[\w.]+\._native\.native_decide\.ax_1_1✝?$/.test(a), name + ' unexpected axiom ' + a)
    }
  }
}

// Check the standard column against the printed lists, not a prose summary.
const rows = note.split('\n').filter(line => line.startsWith('| `'))
assert.equal(rows.length, 5)
const summarized = new Set()
for (const line of rows) {
  const [, names, column] = line.split('|')
  for (const [, short] of names.matchAll(/`([\w.]+)`/g)) {
    const deps = seen.get('Burnside5.Burnside.' + short)
    assert.ok(deps, short)
    summarized.add(short)
    assert.equal(column.trim(), 'All three', short)
    for (const a of standard) assert.ok(deps.includes(a), short + ' lacks ' + a)
  }
}
assert.equal(summarized.size, 6)
assert.deepEqual([printed, seen.size, compiled], [117, 109, 35])
console.log(inputs.length ? 'Three outputs match' : 'Snapshot only, no comparison',
  {printed, distinctNames: seen.size, withNative: compiled})
