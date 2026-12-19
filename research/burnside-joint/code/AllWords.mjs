// research/burnside-joint/code/AllWords.mjs
// Enumerate all words of at most eight letters equal to w^s in the HWW table.
import assert from 'node:assert/strict'
import {mul,power,inv,bracket} from '../../burnside-collision/checks/Pair.mjs'
const u=[1],y=[2],by=(g,h)=>mul(inv(h),g,h)
const v=by(u,y),s=by(v,y),e=by(u,inv(v))
const d=mul(u,inv(e)),c=by(d,inv(u)),target=by(bracket(d,inv(c)),s)
const indices=[0,1,2,3,4],code=i=>'EaeA'[i%4]+Math.floor(i/4),inverse=i=>i^2
const letters=indices.flatMap(i=>{
  const h=by(s,power(v,i)),a=by(u,h),b=by(e,h)
  return [inv(b),a,b,inv(a)]
})
function recurse(label,g,m,prev,callback){
  callback(label,String.fromCharCode(...g))
  if(!m)return
  for(let j=0;j<20;j++)if(j!==inverse(prev))
    recurse([...label,j],mul(g,letters[j]),m-1,j,callback)
}
const dict=new Map()
recurse([],[],4,99,(l,k)=>{
  if(!dict.has(k))dict.set(k,[])
  dict.get(k).push(l)
})
assert.equal(dict.size,135141)
const answers=[]
recurse([],target,4,99,(l,k)=>{
  for(const j of dict.get(k)??[]){
    const word=[...j,...l.slice().reverse().map(inverse)]
    answers.push(word.map(code).join(''))
  }
})
const expected=indices.flatMap(i=>['eaEEaeAA','aeAAeaEE'].map(w=>[...w].map(c=>c+i).join('')))
assert.deepEqual(answers.sort(),expected.sort())
console.log(dict.size,'distinct first halves. The only matches are',answers)
