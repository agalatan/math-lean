// Replay.mjs
// Each script runs in a new Node process. Pass --new to omit the prior packet.
import {execFileSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {mkdtempSync,rmSync,readFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import assert from 'node:assert/strict'
const cwd=fileURLToPath(new URL('.',import.meta.url))
const run=(file,...args)=>{
  console.log('Checking',file)
  execFileSync(process.execPath,[file,...args],{stdio:'inherit',cwd})
}
if(!process.argv.includes('--new'))run('Split52/Replay.mjs')
for(const file of ['Nonzero16','TwoTriples','UniformOrdinary','UniformSpecial',
                   'FourTriples','SixteenSix','TwoExtra'])run(file+'.mjs')
const data='Product-11-23.json'
run('Integral23.mjs',data)
run('Independent.mjs',data)
const tmp=mkdtempSync(join(tmpdir(),'powers52-'))
try{
  const a=join(tmp,'pairs.json'),b=join(tmp,'rebuilt.json')
  run('Discover23.mjs','win11.json',a)
  run('Integral23.mjs','--build',a,b)
  assert.deepEqual(readFileSync(b),readFileSync(join(cwd,data)))
}finally{rmSync(tmp,{recursive:true,force:true})}
run("CubicMeans.mjs","win11.json")
run("Boundary.mjs",data)
run("Higher.mjs")
console.log("PASS. Width 16 excluded. 22 factors over F5 and 23 over Z through degree eleven. Exact file reproduced.")
