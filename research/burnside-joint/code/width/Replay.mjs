// Replay.mjs
// Usage: node Replay.mjs [--new|--products]
import {execFileSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {mkdtempSync,rmSync,readFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import assert from 'node:assert/strict'
const cwd=fileURLToPath(new URL('.',import.meta.url))
const run=(file,...args)=>{
  console.log('Checking',file,...args)
  execFileSync(process.execPath,[file,...args],{stdio:'inherit',cwd})
}
const mode=process.argv[2]??'--all'
assert(['--all','--new','--products'].includes(mode))
const tmp=mkdtempSync(join(tmpdir(),'powers52-'))
try{
  const a=join(tmp,'prefix.json'),b=join(tmp,'rebuilt.json')
  for(const path of ['','Second/']){
    const data=path+'Product-11-18.json'
    run('Independent.mjs',data)
    run(path?path+'Discover17.mjs':'Rebuild17.mjs',a)
    run('Integral18.mjs','--build',a,b)
    assert.deepEqual(readFileSync(b),readFileSync(join(cwd,data)))
    console.log('Reproduced',data,'byte for byte')
  }
}finally{rmSync(tmp,{recursive:true,force:true})}
if(mode!=='--products'){
  if(mode==='--all')run('Sixteen52/Replay.mjs')
  for(const file of ['FiveTriples17','Uniform17','Quartic17','Five17','Eight17',
                     'FivePair','UniformModular17','Higher17'])run(file+'.mjs')
  run('Boundary.mjs')
  run('Barrier12.mjs')
  run('ThreeLines12.mjs')
}
console.log('PASS',mode)
