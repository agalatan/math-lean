// research/burnside-star/code/circuits/VarianceCheck.mjs
// codex-2127 · research only, task #189
// Run node VarianceCheck.mjs. Exact arithmetic in F_5 through degree seven.
import assert from 'node:assert/strict'
const mod = n => ((n % 5) + 5) % 5
const forms = [
  {bb:4, aaaabab:3, aaabaab:2},
  {bb:2, bbb:4, babb:3, abbb:2, aaaab:4, aaabb:3, aabbb:3,
   aaaabb:1, aaabbb:1, aaaabbb:2, aaababb:3},
  {bb:1, bbbb:2, bbabb:3, babbb:2, abbb:4, abbbb:4, aaabb:1,
   aababbb:3, aabbabb:2}
]
const terms = forms.map(l => Object.entries(l))
const value = p => terms.map(l=>mod(l.reduce((s,[u,n])=>s+n*(p[u]||0),0)))
function product(...factors) {
  let p = {'':1}
  for (const q of factors) {
    const z={}
    for (const [u,c] of Object.entries(p)) {
      for (const [v,d] of Object.entries(q)) {
        const w=u+v
        if(w.length>7 || w.includes('aaaaa') || w.includes('bbbbb'))continue
        const n=mod((z[w]||0)+c*d)
        if(n)z[w]=n
        else delete z[w]
      }
    }
    p=z
  }
  return p
}
const pos = {a:{'':1,a:1}, b:{'':1,b:1}}
const encode = w => {
  const p=product(...[...w].map(c=>pos[c]))
  delete p['']
  return p
}
const marks=[]
for(let i=0;i<5;i++){
  const C='aaaaba', L='abaaaa'
  marks.push(encode(C.repeat(mod(-i))+'b'.repeat(mod(-i))+L+'b'.repeat(mod(i-1))+C.repeat(mod(i+1))))
}
const zero=[0,0,0]
let count=0
function checkMarks(p,k){
  if(k>=2){assert.deepEqual(value(p),zero);count++}
  if(k<4) for(const v of marks)checkMarks(product(p,v),k+1)
}
checkMarks({'':1},0)
console.log('Mark products checked',count)
for(const v of marks) {
  assert.deepEqual(Object.fromEntries(Object.entries(v).filter(([w])=>w.length<=2)),{b:1})
  assert(Object.keys(v).every(w=>w.includes('b')))
}
// Every q-1 truncated at degree three is determined by x,y,z=[ab],u=[aab],v=[abb].
const choose2=x=>x*(x-1)/2
const choose3=x=>x*(x-1)*(x-2)/6
function fifth(x,y,z,u,v) {
  const q={a:x,b:y,aa:choose2(x),ab:z,ba:x*y-z,bb:choose2(y),aaa:choose3(x),
    aab:u,aba:(x-1)*z-2*u,baa:choose2(x)*y-(x-1)*z+u,
    abb:v,bab:(y-1)*z-2*v,bba:choose2(y)*x-(y-1)*z+v,bbb:choose3(y)}
  return product(q,q,q,q,q)
}
count=0
const B={b:1}
for(let x=0;x<5;x++)for(let y=0;y<5;y++)for(let z=0;z<5;z++){
  const r=fifth(x,y,z,0,0)
  for(const p of [product(r,B), product(B,r), product(B,r,B), product(B,B,r), product(r,B,B)]) {
    assert.deepEqual(value(p),zero);count++
  }
}
console.log('Mixed products checked',count)
count=0
for(let x=0;x<5;x++)for(let y=0;y<5;y++)for(let z=0;z<5;z++)
for(let u=0;u<5;u++)for(let v=0;v<5;v++){
  const t=mod(y*x**3)
  const m=mod(3*x*y-z)
  const s=mod(x*y*y-(2*y-1)*z+2*v-t*(x*x*y-2*u-z)+t*t*(2*x**3-3*x))
  const h=x?mod(2*(s-x**3*m*m)):0
  assert.deepEqual(value(fifth(x,y,z,u,v)),[h,mod(h*t),mod(h*t*t)])
  count++
}
console.log('Fifth powers checked',count)
