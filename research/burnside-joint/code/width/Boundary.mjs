// Boundary.mjs
// Each binary index is 1 followed by the word's bits (x=0, y=1).
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const {degree,roots,last}=JSON.parse(readFileSync(process.argv[2]??'Product-11-18.json','utf8'))
assert.equal(degree,11)
assert.equal(roots.length,17)
const one=Array(8192).fill(0n)
one[1]=1n
// Solve c = a*b or c*b = a. Every nonempty suffix leaves a shorter prefix.
function right(a,b,divide=false){
  const c=a.slice()
  for(let w=2;w<8192;w++)for(let d=2;d<=w;d*=2){
    const j=d+w%d, i=Math.floor(w/d)
    if(b[j])c[w]+=(divide?-c[i]:a[i])*b[j]
  }
  return c
}
const X=one.slice(), Y=one.slice()
X[2]=Y[3]=1n
const word=s=>[...s].reduce((a,c)=>right(a,c.toLowerCase()==='x'?X:Y,c<'a'),one)
const cache=new Map([['x',X],['y',Y],['xxxxx',word('xxxxx')],['yyyyy',word('yyyyy')]])
function basis(w){
  if(!cache.has(w)){
    // The least proper suffix is the longest Lyndon suffix.
    let j=1
    for(let i=2;i<w.length;i++)if(w.slice(i)<w.slice(j))j=i
    assert(/^[xy]+$/.test(w) && w<w.slice(j))
    const a=basis(w.slice(0,j)), b=basis(w.slice(j))
    cache.set(w,right(right(right(right(one,a,true),b,true),a),b))
  }
  return cache.get(w)
}
// Append b^e via the finite binomial series in b-1, of order at least m.
function append(a,b,e,m=1){
  let h=a,k=1n
  for(let n=1;n*m<=12;n++){
    k=k*(BigInt(e)-BigInt(n-1))/BigInt(n)
    if(!k)break
    h=right(h,b).map((v,i)=>v-h[i])
    a=a.map((v,i)=>v+k*h[i])
  }
  return a
}
const root=(s,row)=>Object.entries(row).reduce((a,[w,e])=>
  append(a,basis(w),e,/^(xxxxx|yyyyy)$/.test(w)?1:w.length),word(s))
let z=one
for(const [s,row,k] of roots){
  assert(Number.isSafeInteger(k) && k%5 && /^[xy]+$/.test(s))
  z=append(z,root(s,row),5n*BigInt(k))
}
const p=word('YxyxYXyXYxyxYXyXYxy'), t=word('XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
const goal=right(p,t)
for(const [label,lhs] of [['prefix',right(z,p)],['full',right(append(z,root('',last),5),p)]]){
 const delta=lhs.map((c,i)=>c-goal[i])
 const first=delta.findIndex(c=>label==='prefix'?c%5n!==0n:c!==0n)
 const read=i=>i.toString(2).slice(1).replaceAll('0','X').replaceAll('1','Y')
 assert.equal(first,4097)
 assert.equal(delta[first],label==='prefix'?694518073250791n:367150233240951n)
 console.log(label,read(first),delta[first],Number((delta[first]%5n+5n)%5n))
}
