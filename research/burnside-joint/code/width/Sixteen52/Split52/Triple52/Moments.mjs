// Moments.mjs
import assert from 'node:assert/strict'
const X=[['X',1]], Y=[['Y',1]]
const bracket=(u,v)=>u.flatMap(([p,a])=>v.flatMap(([q,b])=>[[p+q,a*b],[q+p,-a*b]]))
const C=bracket(X,Y),B=bracket(X,C),D=bracket(Y,C)
const entries={r:X,s:Y,a:C,b:B,c:D,d:bracket(X,B),e:bracket(Y,B),f:bracket(Y,D)}
// Only the indicated words in the fifth power of the logarithm.
function check(test,monomial) {
  const sums={}
  function visit(w,f,left,vars) {
    if(!left) {
      if(!w){
        const p=[...vars].sort().join('')
        sums[p]=((sums[p]??0)+f%5+5)%5
      }
      return
    }
    for(const [k,L] of Object.entries(entries))for(const [v,c] of L)
      if(w.startsWith(v))visit(w.slice(v.length),f*c,left-1,vars+k)
  }
  for(const [w,f] of Object.entries(test))visit(w,f,5,'')
  const nonzero=Object.entries(sums).filter(([,n])=>n)
  assert.deepEqual(nonzero,[[monomial,1]])
  console.log(test,monomial)
}
check({XXXXXY:1},'arrrr')
check({XYXXXYX:-1,YXXXXXY:-1},'aarrr')
check({XXXYXYXY:1,XYXXXXYY:-1,YXXXXXYY:-2},'aaarr')

// Enumerate all homogeneous binary quadratics in the projective marking.
const profiles={}
for(let i=0;i<125;i++){
  const a=i%5,b=Math.floor(i/5)%5,c=Math.floor(i/25)
  const q=[0,1,2,3,4].map(t=>(a+b*t+c*t*t)%5).concat(c)
  const bin=[0,0,0]
  for(const v of q)bin[Math.min(v,5-v)]++
  profiles[bin]=(profiles[bin]||0)+1
}
assert.deepEqual(profiles,{'6,0,0':1,'2,2,2':60,'1,5,0':12,'1,0,5':12,'0,3,3':40})
console.log('Quadratic profiles (0, square, nonsquare)',profiles)
