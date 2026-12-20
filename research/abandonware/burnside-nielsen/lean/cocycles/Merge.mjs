// Merge.mjs
import {readFileSync,writeFileSync} from 'node:fs'
const root='BurnsideCocycles'
const seen=new Set(), imports=new Set(), units=[]
function visit(name) {
  if(seen.has(name)) return
  seen.add(name)
  const file=name.replaceAll('.','/')+'.lean'
  const source=readFileSync(file,'utf8')
  for(const [,d] of source.matchAll(/^import ([.\w]+)$/gm)) {
    if(d.startsWith('Mathlib.')) imports.add(d)
    else visit(d)
  }
  let body=source.replace(/^-- [^\n]*\n/,'').replace(/^import .*$/gm,'').replace(/^noncomputable section$/gm,'').trim()
  if(name.endsWith('.OrbitHeat')) body=body.replace(/\b(variance|variance_upper|translate_sq_sum|total_variance)\b/g,'conj_$1')
  units.push('/-! ## '+file+' -/\nsection\n'+body+'\nend')
}
visit(root)
if(seen.size!==39) throw Error('missing module')
const audit=readFileSync('Audit.lean','utf8').split('open Burnside\n').at(-1)
writeFileSync('BoundedExponent.lean', ['-- BoundedExponent.lean', ...Array.from(imports).sort().map(m=>'import '+m),
'','/-! # First cohomology of groups of bounded exponent',
'Standalone version. Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.',
'The only imports are from mathlib. Do not import this together with BurnsideCocycles.',
'-/', 'noncomputable section', '', units.join('\n\n'), 'end', '', 'open Burnside',audit].join('\n'))
