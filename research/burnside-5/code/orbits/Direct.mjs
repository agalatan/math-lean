// Burnside-Orbits/Direct.mjs
import assert from "node:assert/strict"
// Exact free-group expansion, with no exponent-five shortcuts.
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
// y now denotes the independent second variable, substituted by x^y in the marked test.
const E=(v,t,n)=>n?comm(E(v,t,n-1),t):v
const list=[]
for(let [x,v,tag] of [['x','y','free'],['x',by('x','y'),'marked']]){
 const p=mul(x,v,inv(x),inv(v)),g=E(x,p,3),L=t=>by(p,t),r=L(L(g))
 const val=[p,...[r,L(r),L(L(r)),L(L(inv(r)))].flatMap(a=>[0,1,2,-2,-1].map(n=>by(a,pow(p,n))))]
 for(let i=1;i<21;i++)for(let j=0;j<i;j++){
   const w=cyclic(mul(inv(val[j]),val[i]))
   if(!w)throw Error('Empty')
   list.push(tag+' '+i+' '+j+' '+w)
 }
}
console.log(list.join('\n'))
