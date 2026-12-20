// Replay.mjs
import {execFileSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
const cwd=fileURLToPath(new URL('.',import.meta.url))
const jobs=[
  ['Moments.mjs'],
  ['Check.mjs','10'],
  ['Check.mjs','11'],
  ['CheckFourteen.mjs'],
  ['Integral.mjs','Product-10-15.json'],
  ['Integral.mjs','Product-11-49.json']
]
for(const job of jobs) execFileSync(process.execPath,job,{stdio:'inherit',cwd})
console.log('PASS. Degree 10 widths: 14 over F5 and 15 over Z. Degree 11: 15 <= w_F5 <= w_Z <= 49.')
