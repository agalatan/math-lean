// Replay.mjs
// Each proof runs in a separate process and fails on the first invalid assertion.
import {execFileSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
const cwd=fileURLToPath(new URL('.',import.meta.url))
const jobs=[
 ['Triple52/Replay.mjs'],
 ['FiveTriples.mjs'],
 ['FifteenSplit.mjs'],
 ['CheckQuintuple.mjs'],
 ['Remaining.mjs'],
 ['Discover27.mjs'],
 ['Integral.mjs','Product-11-27.json']
]
for(const job of jobs){
 console.log('Checking',job.join(' '))
 execFileSync(process.execPath,job,{stdio:'inherit',cwd})
}
console.log('PASS through degree eleven. At least 16 nonzero vectors. Upper bounds 26 modulo five and 27 over Z.')
