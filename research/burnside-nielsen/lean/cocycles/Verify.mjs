// Verify.mjs
// Run with lake env node Verify.mjs after fetching the pinned mathlib cache.
import { spawn, execFileSync } from 'node:child_process'
import { readFileSync, readdirSync, mkdirSync, mkdtempSync, rmSync } from 'node:fs'
import { join, resolve, delimiter } from 'node:path'
import { tmpdir } from 'node:os'
const root = 'BurnsideCocycles'
const out = mkdtempSync(join(tmpdir(), 'burnside-lean-'))
mkdirSync(join(out,root))
const env = { ...process.env, LEAN_PATH: [out,...(process.env.LEAN_PATH||'').split(delimiter)
  .filter(p=>p && resolve(p)!==resolve('.lake/build/lib/lean') && resolve(p)!==process.cwd())].join(delimiter),
  LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || '2' }
const read = f=>readFileSync(f,'utf8')
const modules = readdirSync(root).filter(f=>f.endsWith('.lean')).sort().map(f=>root+'/'+f)
modules.push(root+'.lean')
const pending = new Map(modules.map(f=>[f,[...read(f).matchAll(/^import (BurnsideCocycles[.\w]*)$/gm)].map(m=>m[1].replaceAll('.','/')+'.lean')]))
const done = new Set()
const running = new Set()
function run(f, check=false){
  return new Promise((ok,fail)=>{
    const args = ['-DwarningAsError=true', '--root=.']
    if(!check) args.push('-o', join(out,f.replace(/\.lean$/,'.olean')))
    args.push(f)
    const p = spawn('lean',args,{env,stdio:'inherit'})
    p.on('error',fail)
    p.on('close',code=>code===0?ok():fail(Error(f+' failed, exit '+code)))
  })
}
console.log(execFileSync('lean',['--version'],{env,encoding:'utf8'}).trim())
console.log('Building in a fresh directory')
while(pending.size || running.size){
  for(const [f,deps] of pending){
    if(running.size>=Number(process.env.JOBS||3)) break
    if(!deps.every(d=>done.has(d))) continue
    pending.delete(f)
    const task = run(f).then(()=>{running.delete(task);done.add(f);console.log('PASS',f)})
    running.add(task)
  }
  if(!running.size) throw Error('unresolved imports '+[...pending.keys()])
  await Promise.race(running)
}
await run('Audit.lean',true)
console.log('PASS Audit.lean, '+done.size+' modules')
await run('Replay.lean',true)
console.log('PASS Replay.lean')
rmSync(out, { recursive:true, force:true })
