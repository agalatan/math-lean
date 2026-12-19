// build16/finish.mjs
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {least,unit,rep,root,fifth,residue,mul,plus,Z,basisRow} from './support.mjs'
const {rows,keys}=JSON.parse(readFileSync('matrix.json','utf8'))
const C=rows.map(([s,t,r])=>({row:basisRow(s,r),t}))
const sol=readFileSync('solution.txt','utf8').trim().split('').map(v=>least(+v))
assert.equal(sol.length,keys.length)
let count=0
for(const [i,v] of sol.entries())if(v){
 const [k,w]=keys[i]
 C[k].row.push(w==='xy5'?['xy',5*v]:[w,v])
 count++
}
const first=C.map(({row,t})=>rep(row,t))
const now=first.reduce((p,r)=>plus(p,mul(p,fifth(root(r))),1),unit)
assert.deepEqual(now,residue)
console.log(count,'insertions,',first.length,'roots. All mod-five coordinates agree.')
writeFileSync('seed.json',JSON.stringify({Z,first}))
