// product24/divide.mjs
// Each straight-line instruction is an ordered list of pairs [previous node, signed exponent].
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
const read=f=>JSON.parse(readFileSync(f))
const sol=read('section.json')
const paths=[process.argv[2]]
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const put=(E,i,j,z)=>{
 if(!z)return
 const k=i+','+j,n=(E.get(k)??0n)+z
 if(n)E.set(k,n);else E.delete(k)
}
function each(E,f){for(const [k,z] of E)f(...k.split(',').map(Number),z)}
function bin(n){
 const b=[1n]; for(let i=1;i<=n;i++)b[i]=b.at(-1)*BigInt(n+1-i)/BigInt(i)
 return b
}
function build(file){
 const {roots,Z}=read(file),n=roots.length,d=Number(process.argv[3]||12)
 const nodes=['x','y'],x=0,y=1
 const edges=[[1,0,new Map()],[0,1,new Map([['0,0',1n]])]]
 function make(row){
   const E=new Map()
   let a=0,b=0
   for(const [j,l] of row){
     const [u,v,H]=edges[j],t=BigInt(l)
     if(!u&&!v){each(H,(i,k,z)=>put(E,a+i,b+k,z*t));continue}
     const e=Number(t)
     assert(Number.isSafeInteger(e)&&Math.abs(e)<1000)
     for(let q=Math.min(0,e);q<Math.max(0,e);q++)each(H,(i,k,z)=>put(E,a+i+q*u,b+k+q*v,e<0?-z:z))
     a+=e*u;b+=e*v
   }
   edges.push([a,b,E])
   return nodes.push(row.map(([i,l])=>[i,String(l)]))-1
 }
 const mul=(...ids)=>make(ids.map(i=>[i,1]))
 const inv=i=>make([[i,-1]])
 const rho=(a,h)=>make([[a,1],[h,1],[a,-1]])
 const delta=(a,h)=>make([[a,1],[h,1],[a,-1],[h,-1]])
 const comm=(a,b)=>make([[a,-1],[b,-1],[a,1],[b,1]])
 const memo=new Map([['x',x],['y',y]])
 function B(w){
   if(memo.has(w))return memo.get(w)
   let k=1;while(!ly(w.slice(k)))k++
   const h=comm(B(w.slice(0,k)),B(w.slice(k)))
   memo.set(w,h);return h
 }
 const A=roots.map(r=>make(r.map(([w,e])=>[B(w),e])))
 const prod=R=>make(R.map(h=>[h,5]))
 const p=prod(A)
 assert.deepEqual(edges[p].slice(0,2),[0,0])
 const target=make([...Z].map(a=>[a.toLowerCase()==='x'?0:1,a===a.toLowerCase()?1:-1]))
 assert.deepEqual(edges[target],[0,0,new Map()])
 const H=edges[p][2],f=new Map()
 let u=0,v=0
 each(H,(i,j)=>{u=Math.max(u,j-i);v=Math.max(v,-j-1)})
 each(H,(i,j,z)=>put(f,i-j+u,j+1+v,-z))
 // Divide in X-1 or Y-1, with remainder evaluated at 1.
 function divide(poly,axis){
   const coeff=new Map(),res=new Map(),quot=new Map()
   each(poly,(i,j,c)=>{
      const [a,b]=axis?[j,i]:[i,j]
      if(!coeff.has(b))coeff.set(b,[])
      coeff.get(b)[a]=c
   })
   for(const [b,z] of coeff){
      let t=0n
      for(let j=z.length-1;j>=0;j--){
        t+=z[j]||0n
        const E=j===0?res:quot, a=Math.max(0,j-1)
        if(axis)put(E,b,a,t);else put(E,a,b,t)
      }
   }
   return [quot,res]
 }
 const ix=A.findIndex(h=>edges[h][0]===1&&edges[h][1]===0)
 const iy=A.findIndex(h=>edges[h][0]===1&&edges[h][1]===1)
 const o=n-1
 assert(ix>=0&&ix<o);assert.deepEqual(edges[A[o]].slice(0,2),[0,0])
 const parts=Array.from({length:n},()=>[])
 assert(iy>=0 && d===13)
 let [q,r]=divide(f,0)
 assert.equal(r.size,0)
 for(let i=0;i<12;i++){
   ;[q,r]=divide(q,0)
   for(let j=0;j<12-i;j++){
     let rem
     ;[r,rem]=divide(r,1)
     assert.equal(rem.size,0)
   }
   if(i>=4)parts[ix].push([i-4,12-i,r])
   else parts[iy].push([i,8-i,r])
 }
 parts[ix].push([8,0,q])
 const c=B('xy')
 const seeds=new Map()
 const sigma=new Map()
 const letters={x,y}
 function V(w){
   if(seeds.has(w))return seeds.get(w)
   const h=w.length===1?comm(comm(c,letters[w]),c):comm(V(w.slice(0,-1)),letters[w.at(-1)])
   seeds.set(w,h);return h
 }
 for(let i=0;i<4;i++){
   let t=c
   for(const a of 'x'.repeat(i)+'y'.repeat(3-i))t=delta(letters[a],t)
   const h=mul(t,inv(make(sol[i].map(([w,e])=>[V(w),e]))))
   sigma.set(i+','+(3-i),h)
 }
 function mon(i,j){
   const key=i+','+j
   if(!sigma.has(key)){
     assert(i+j>3)
     sigma.set(key,i?delta(x,mon(i-1,j)):delta(y,mon(i,j-1)))
   }
   return sigma.get(key)
 }
 // Use the basis T,V=TU. Then V-1=(T-1)+T(U-1).
 const xy=mul(x,y), memo2=new Map()
 function twisted(i,j){
   const key=i+','+j
   if(memo2.has(key))return memo2.get(key)
   let h
   if(i+j===3){
     h=make(bin(j).map((w,k)=>[rho(make([[x,k]]),mon(3-k,k)),w]))
   }else{
     assert(i+j>3)
     h=i?delta(x,twisted(i-1,j)):delta(xy,twisted(i,j-1))
   }
   memo2.set(key,h)
   return h
 }
 const shift=make([[x,-u-v],[y,-v]])
 function lift(list){
   const body=[]
   for(const [a,b,H] of list){
     const t=twisted(a,b)
     each(H,(i,j,z)=>{
       body.push([x,i+j],[y,j],[t,z],[y,-j],[x,-i-j])
     })
   }
   console.log('lift',body.length)
   return rho(shift,make(body.filter(([i,j])=>j)))
 }
 function poly(a,h,s){
   const h1=delta(a,h),h2=delta(a,h1),h3=delta(a,h2)
   return make([[h,1],[h1,2*s],[h2,2],[h3,s]])
 }
 const corrected=A.slice(),T=[]
 for(let i=0;i<n;i++)if(parts[i].length||i===o){
   const prefix=prod(A.slice(0,i)),g=rho(prefix,A[i])
   let h=lift(parts[i])
   if(i===o)h=mul(inv(poly(g,mul(...T),-1)),h)
   else T.push(poly(g,h,1))
   corrected[i]=mul(rho(inv(prefix),h),A[i])
 }
 const final=prod(corrected)
 assert.deepEqual(edges[final],edges[target])
 console.log(file,n,'roots, shift',u,v,'Taylor terms',parts.flatMap((p,i)=>p.length?[[i+1,p.length]]:[]),'nodes',nodes.length)
 writeFileSync('Compact-'+d+'-'+n+'.json',JSON.stringify({Z,nodes,roots:corrected,product:final})+'\n')
}
for(const f of paths)build(f)
