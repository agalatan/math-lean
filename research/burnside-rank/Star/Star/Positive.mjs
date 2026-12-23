import {resolve} from "node:path"
import {pathToFileURL} from "node:url"
import assert from "node:assert/strict"
const {v,closure,bracket,zero,product,mul,inv}=await import(pathToFileURL(resolve(process.argv[2],"research/burnside-star/code/Hww.mjs")))
function layers(g) {
 const D=closure(g.flatMap(u=>g.map(v=>bracket(u,v))),g)
 const E=closure(D.flatMap(u=>g.map(v=>bracket(u,v))),g)
 return [closure(g).length,D.length,E.length]
}
const hc=layers(v)
assert.deepEqual(hc,[12,8,5])
console.log("HWW Star log orders H, H', gamma3(H)",hc.join(","))
for(const triple of [[2,3,4],[0,3,1]]){
 let g=triple.map(i=>v[i])
 let data=layers(g)
 console.log("Triple",triple.join(","),"log order, derived, gamma3", data.join(","))
 assert.deepEqual(data.slice(0,2),[11,8])
}
const invert=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join("")
const rho=w=>[...w].map(c=>"BAEDCbaedc"["abcdeABCDE".indexOf(c)]).join("")
const mid=w=> (w+invert(rho(w))).repeat(2)+w
const val=w=>product([...w].map(c=>v["abcde".indexOf(c)]??inv(v["ABCDE".indexOf(c)])))
const ut=[[1,0,0],[0,1,0],[0,0,0],[0,4,0],[4,0,0]]
const prod=([a,b,c],[d,e,f])=>[(a+d)%5,(b+e)%5,(c+f+a*e)%5]
const power=(v,k)=>Array(k).fill(v).reduce(prod,[0,0,0])
const phase=w=>[...w].map(c=>power(ut["abcde".indexOf(c.toLowerCase())],c===c.toLowerCase()?1:4)).reduce(prod,[0,0,0])
const w="adA"+invert("bdBdcB cDCCb".replaceAll(" ",""))
console.log("w",w,"rho(w)",rho(w),"phase",phase(w),phase(rho(w)),"fixed phase",phase(mid(w)))
assert.deepEqual(val(w),zero())
assert.deepEqual(val(rho(w)),zero())
assert.deepEqual(val(mid(w)),zero())
for(const word of [w,rho(w),mid(w)])assert.deepEqual(phase(word),[0,0,4])
