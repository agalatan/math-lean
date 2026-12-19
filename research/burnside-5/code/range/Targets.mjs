// Burnside-Range/Targets.mjs
// Exact free-group expansion, with no exponent-five shortcuts.
import assert from 'node:assert/strict'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { createHash } from 'node:crypto'
import { fileURLToPath } from 'node:url'
const opposite={x:'X',X:'x',y:'Y',Y:'y'}
const inv=w=>[...w].reverse().map(x=>opposite[x]).join('')
function mul(...words){
 const a=[]
 for(const w of words)for(const x of w){
  assert(opposite[x])
  if(a.at(-1)===opposite[x])a.pop()
  else a.push(x)
 }
 return a.join('')
}
const pow=(w,n)=>mul((n<0?inv(w):w).repeat(Math.abs(n)))
const by=(w,t)=>mul(inv(t),w,t)
const comm=(w,t)=>mul(inv(w),by(w,t))
function cyclic(w){
 let k=0
 while(k*2<w.length&&w[k]===opposite[w.at(-1-k)])k++
 return w.slice(k,w.length-k)
}
const u='x',v=by(u,'y'),s=by(v,'y'),d=mul(u,v,inv(u),inv(v))
const c=by(d,inv(u)),eta=comm(s,v),z=mul(inv(c),s,eta),b=by(u,z)
const E=by(d,s),V=mul(inv(E),by(inv(c),s)),E1=by(E,eta),V1=by(V,eta)
const p=by(d,z),g=comm(comm(comm(b,p),p),p),q=by(p,g),r=by(p,q)
const L=t=>by(p,t)
assert.equal(p,by(E1,V1))
const input=[['1','','1']]
for(const [name,t,i] of [['g',g,0],['q',q,1],['r',r,1],['R',inv(r),-1]]){
 for(const a of [0,1,2,-2,-1]){
  const h=mul(pow(p,-i-a),t,pow(p,a))
  assert.equal(L(L(h)),by(L(L(t)),pow(p,a)))
  input.push([name+'('+a+')',h,'p^('+(-i-a)+') '+name+' p^('+a+')'])
 }
}
function evaluate([name,t,form]){
 const j=comm(E1,mul(V1,comm(p,t)))
 assert.equal(mul(E1,j),L(L(t)))
 return [name,form,t,j]
}
const values=input.map(evaluate)
assert.equal(new Set(values.map(x=>x[3])).size,21)
const pairs=[]
for(const [i,[name,,,j]] of values.entries())for(const [other,,,l] of values.slice(0,i)){
 const w=cyclic(mul(j,inv(l)))
 assert(w.length)
 pairs.push([name,other,w.length,w])
}
pairs.sort((a,b)=>a[2]-b[2])
assert.equal(pairs.length,210)
const out=process.argv[2]||fileURLToPath(new URL('../../.lake/range-tables/',import.meta.url))
mkdirSync(out,{recursive:true})
const manifest=readFileSync(new URL('original.tsv',import.meta.url),'utf8').trim().split('\n')
const save=(file,rows)=>{
 const table=rows.map(a=>a.join('\t')).join('\n')+'\n'
 const record=manifest.find(line=>line.startsWith(file+'\t'))
 if(record)assert.equal(createHash('sha256').update(table).digest('hex'),record.split('\t')[2])
 writeFileSync(join(out,file),table)
}
save('inputs.tsv',[['id','formula','input','J'],...values])
save('targets.tsv',[['left','right','length','cyclic_word'],...pairs])
console.log('Lengths of p,g,q,r',...[p,g,q,r].map(w=>w.length))
console.log('Five shortest comparisons before imposing exponent five',pairs.slice(0,5).map(a=>a.slice(0,3)))


// #84. The orbit labels are -1 for r, 0 for L(r), and 1..4 for L²(r^i).
const mod=x=>(x%5+5)%5
const orbits=[-1,0,1,4,2,3], U=[1,2,3,4], offsets=[0,1,2,-2,-1]
const label=index=>[orbits[Math.floor((index-1)/5)],offsets[(index-1)%5]]
for(const i of [2,-2])for(const a of offsets){
 const h=mul(pow(p,-i-a),pow(r,i),pow(p,a))
 const name='r^'+i+'('+a+')'
 values.push(evaluate([name,h,'p^('+(-i-a)+') r^'+i+' p^('+a+')']))
}
assert.equal(values.length,31)
assert.equal(new Set(values.map(x=>x[3])).size,31)
for(let n=1;n<values.length;n++){
 const [i,a]=label(n)
 const start=i===-1?r:i===0?L(r):L(L(pow(r,i<=2?i:i-5)))
 assert.equal(mul(E1,values[n][3]),by(start,pow(p,a)))
}
const singles=new Set(readFileSync(new URL('indices.txt',import.meta.url),'utf8').split('\n')
 .map(v=>v.split(' ')[0]).filter(w=>/^\d+$/.test(w)))
function norm(w){
 const variants=[]
 for(const m of U)for(const n of U){
  const v=w.map((x,k)=>mod(x*(k%2?n:m)))
  variants.push(v.join(''),v.reverse().map(x=>5-x).join(''))
 }
 return variants.sort()[0]
}
function reason(i,s,j,t){
 if(i===j)return 'same-orbit'
 if(i===-1||j===-1)return 'direct'
 if(i===0)return reason(j,t,i,s)
 if(j===0){
  const k=mod(s-t)
  if(!k)return 'short'
  const type=norm([-i,1,i,k,-1])
  if(singles.has(type))return 'single-'+type
  assert(i===2||i===3)
  assert(k===2||k===3)
  return 'open-single-'+type
 }
 if(mod(i+j)===0)return 'opposite'
 if(mod(2*i)!==j){
  assert.equal(mod(2*j),i)
  return reason(j,t,i,s)
 }
 return ['B40','plus','open-plus-two','open-minus-two','minus'][mod(s-t)]
}
const extended=[],stats={}
for(let n=1;n<values.length;n++)for(let m=0;m<n;m++){
 const why=m?reason(...label(n),...label(m)):'identity'
 const w=cyclic(mul(values[n][3],inv(values[m][3])))
 assert(w.length)
 if(n<21)assert(!why.startsWith('open-'))
 stats[why]=(stats[why]??0)+1
 extended.push([values[n][0],values[m][0],why,w.length,w])
}
assert.equal(extended.length,465)
const tests=extended.filter(v=>!v[2].startsWith('open-')).sort((u,v)=>u[3]-v[3])
assert.equal(tests.length,405)
save('extended-inputs.tsv',[['id','formula','input','J'],...values])
save('extended-targets.tsv',[['left','right','justification','length','cyclic_word'],...extended])
console.log('31 inputs, 405 sufficient comparisons, 60 undecided',stats)
console.log('Shortest sufficient target',tests[0].slice(0,4))
