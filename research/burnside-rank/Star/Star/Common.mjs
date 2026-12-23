import {resolve} from "node:path"
import {pathToFileURL} from "node:url"
import assert from "node:assert/strict"
const {v,closure,bracket,zero,product,mul,inv,power}=await import(pathToFileURL(resolve(process.argv[2],"research/burnside-star/code/Hww.mjs")))
const [z,p,q,r,s]=v
const a=mul(z,p),b=r,f=mul(power(a,2),z),g=product([power(a,-2),q,power(b,3)])
const marks={a,b,f,g,A:inv(a),B:inv(b),F:inv(f),G:inv(g)}
const val=w=>product([...w].map(c=>marks[c]))
const rho=w=>[...w].map(c=>({a:"A",A:"a",b:"B",B:"b"}[c]??c)).join("")
const inverse=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join("")
const logrank=ws=>closure(ws.map(val)).length
const plus="FGfg",mc="Fbf",mn="Gag"
const AB=["a","b"]
console.log("AB",logrank(AB),"AB+",logrank([...AB,plus]),"AB mc",logrank([...AB,mc]),"AB mn",logrank([...AB,mn]))
for(let [triple,anti] of [["abg",mc],["abf",mn]])console.log(triple,logrank([...triple]),logrank([...triple,plus,anti]))
const intersect=["a","b","Faf"];console.log("Intersection",logrank(intersect),logrank([...intersect,plus]),logrank([...intersect,mc]),logrank([...intersect,mn]));
const cond=[...intersect,mc,mn];console.log("Conditional",logrank(cond),logrank([...cond,plus]));
assert.deepEqual(val("Faf"),val("BBGAABAA gBB".replace(" ","")))
const tD="Fbf",tE="Gag",tM="Faf"
const d="AbAbb",R=d+inverse(tE)+inverse(rho(d))
const W=tM+tM+"a"+tE+inverse(tM+tM)+inverse(tE)+"A"
assert.deepEqual(val(R),val(tD))
assert.deepEqual(val(W),val(plus))
const mid=(u,v)=>(u+inverse(v)).repeat(2)+u
const minus=mid(tD,inverse(R)),positive=plus+inverse(mid(W,rho(W))),combined=positive+minus
for(const w of [minus,positive,combined])assert.deepEqual(val(w),zero())
console.log("M",tM,"D",tD,"E",tE,"R",R,"W",W)
console.log("HWW D and R",val(tD).slice(1).join(""))
console.log("HWW [f,g] and W",val(plus).slice(1).join(""))
console.log("HWW t+, t-, t all trivial")
const exp=(w,k)=>k<0?inverse(w).repeat(-k):w.repeat(k)
const C="Xyx",L="xyX"
const [zz,pp,qq,rr,ss]=[0,1,2,3,4].map(i=>exp(C,1-i)+exp("y",-i)+L+exp("y",i-1)+exp(C,i))
const aa=zz+pp,bb=rr,ff=exp(aa,2)+zz,gg=exp(aa,-2)+qq+exp(bb,3)
function syll(w){
 const st=[]
 for(const c of w){
    const l=c.toLowerCase(),a=st.at(-1),v=(c===l?1:4)+(a&&a[0]===l?st.pop()[1]:0)
    if(v%5)st.push([l,v%5])
 }
 return st
}
function lit(w){
 const encoded=[...w].map(c=>exp(({a:aa,b:bb,f:ff,g:gg})[c.toLowerCase()],c===c.toLowerCase()?1:-1)).join("")
 return syll(encoded)
}
for(const [k,w] of Object.entries({a:"a",b:"b",f:"f",g:"g",M:tM,D:tD,E:tE,R,W,plus,positive,minus,combined})){
 console.log(k,w.length,"symbols",lit(w).length,"D syllables")
}
