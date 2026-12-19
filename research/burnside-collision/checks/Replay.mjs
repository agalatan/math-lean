// Burnside-Collision/Replay.mjs
// Run all default checks with only built-in Node.js modules.
import {execFileSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
for(const [file,...args] of [['CheckSOS'],['Syllable8'],['Gap'],['Seed'],['Lamp'],['Module'],['Blocks','4'],['Search','3','30000'],['Weights']]){
  console.log('Running',file,...args)
  execFileSync(process.execPath,[fileURLToPath(new URL(file+'.mjs',import.meta.url)),...args],{stdio:'inherit'})
}
const {markers,rows,laplacian}=await import('./Seed.mjs')
const saved=JSON.parse(readFileSync(new URL('seed.json',import.meta.url)))
assert.deepEqual(saved.markers,markers)
assert.deepEqual(saved.rows,rows)
assert.deepEqual(saved.laplacian,laplacian)
assert.deepEqual(saved.polynomial,[0,-8,3])
assert.deepEqual(saved.tree,[10,14,4,22])
console.log('Replay complete')
