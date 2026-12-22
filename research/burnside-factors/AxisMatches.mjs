// codex-8e3d, #469 and #480. Check identities and expand the comparison words.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import './ShearGrids.mjs'

const F=[0,1,2,3,4], NZ=F.slice(1)
const flip=c=>String.fromCharCode(c.charCodeAt(0)^32)
const inv=s=>[...s].reverse().map(flip).join('')
// Free reduction, plus the fifth powers only of the indicated letters.
function red(s,law='') {
  let r=''
  for (const c of s) {
    if(r.endsWith(flip(c)))r=r.slice(0,-1)
    else if(law.includes(c.toLowerCase()) && r.endsWith(c+c))r=r.slice(0,-2)+flip(c).repeat(2)
    else r+=c
  }
  return r
}
const pow=(s,j)=>j<0?inv(s).repeat(-j):s.repeat(j)
const eq=(s,t,law='')=>assert.equal(red(s+inv(t),law),'')
const left=(s,g)=>g+s+inv(g)
const right=(s,g)=>left(s,inv(g))
const sub=(s,images)=>[...s].map(c=>images[c]??inv(images[flip(c)])).join('')
const row=(s,i,x='x')=>left(s,pow(x,i))
const c=i=>row('c',i), u=c(2), v=c(3)
for(const m of F) {
  const U=pow(u,m), V=pow(v,m)
  eq(inv(row('r',2))+row('r'+pow('c',m),2)+row('r'+pow('c',m),3)+inv(U+V),
     left(row('r',3),U))
  eq(u+u+v+v+inv(u+v),left(u+v,u))
}
for(const l of F) {
  const X='x'+pow(c(1),l), C=right('c',pow(c(1),l)), B=pow(c(1),-l)+pow('c',-l)
  eq(row(C,-1,X),left(c(-1),B))
  eq(row(C,1,X),c(1))
  eq(row(C,2,X),u)
  eq(X,pow(u,l)+'x')
  eq(X+X,pow(u,l)+pow(v,l)+'xx')
  eq(inv(X+X),B+'XX')
}
for(const m of NZ)
  assert.equal(new Set(F.map(l=>(25-m*l)%5)).size,5)

function cyclic(s) {
  let r=red(s,'ab')
  while(r.length>1&&r[0].toLowerCase()===r.at(-1).toLowerCase())r=red(r.slice(1)+r[0],'ab')
  return r
}
const H='vvWu', p='Uvu', other=left(inv(p),H)
const alpha={u:'u',v:'v',w:'vvwVV'}
const phi={u:'VVuvv',v:'v',w:'w'}
const lit=readFileSync(new URL('./PrimitivePrefix.cpp',import.meta.url),'utf8')
  .match(/const string J2 = "([aAbB]+)"/)[1]
const lift=s=>sub(s,{u:'b',v:'Aba',w:'AAbaa'})
const axes=[['first','v',inv(p),H,alpha],['second',red(other,'v'),'v',H+'vv',phi]]
const out=[], joint=[]
for(const [name,x,y,h,shear] of axes){
  const step=i=>pow(x,2*i)+h+pow(y,2*i)
  const base=red(F.map(step).join(''),'v')
  eq(lift(base),right(lit,'baa'+lift('VV')),'ab')
  let shifted=base
  for(const d of F){
    eq(sub(step(d),shear),step(d+1),'v')
    eq(shifted,F.map(i=>step((i+d)%5)).join(''),'v')
    for(const i of NZ){
      const a=right(base,pow(x,i)), b=right(shifted,pow(y,-i))
      const word=cyclic(lift(inv(a)+b))
      out.push({name,i,d,word,length:word.length})
      for(const [slope,offset] of [[1,4],[3,3]]) {
        if(d!==i*offset%5)continue
        const shiftedRight=right(shifted,pow(y,i*slope%5))
        const target=cyclic(lift(inv(a)+shiftedRight))
        joint.push({name,i,slope,d,word:target,length:target.length})
      }
    }
    shifted=red(sub(shifted,shear),'v')
  }
}
for(const i of F) {
  const h=j=>pow('x',j)+'c'+pow('y',j)
  eq(h(i+1)+inv(h(i)),c(i+1)+row('xy',i)+inv(c(i)))
  eq(h(i+1)+inv(h(i)),row('xcyC',i))
}
// For a same-direction or a mixed match recover x from the row and
// the line stabilizer. In the mixed case the stabilizer contains
// x y^2, y x^2 after rescaling the generators.
eq('XcY'+inv('xY')+'c','XcXc')
eq('XcY'+'yxx'+'xxcyy'+inv('xyy')+'c','XcXcXc','x')
assert.equal(out.length,40)
assert.equal(Math.min(...out.map(r=>r.length)),90)
assert.equal(Math.max(...out.map(r=>r.length)),98)
if(process.argv.includes('--words'))
  for(const {name,i,d,word} of out)console.log(name,i,d,word)
console.log('Transport, both rows, subgroup products and 40 comparison words checked')
assert.equal(joint.length,16)
assert.equal(Math.min(...joint.map(r=>r.length)),91)
assert.equal(Math.max(...joint.map(r=>r.length)),96)
if(process.argv.includes('--joint'))
  for(const {name,i,slope,d,word} of joint)console.log(name,i,slope,d,word)
