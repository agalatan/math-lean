// research/burnside-star/moments/Scan.mjs
// codex-2127 · #223. Missing vertical direction in Fifteen.md.
import assert from 'node:assert/strict'
const k=[0,1,2,3,4], mod=x=>(x%5+5)%5, inv=[0,1,3,2,4]
const add=(a,b,f=1)=>a.map((x,j)=>mod(x+f*b[j]))
// The 13 entries after removing the zero-vector contribution for Z=3.
const target=[0,4,0,0,0,3,2,4,4,0,4,2,2]
function high(t,h,u,v){
 const x=+(t!==5),y=x?t:1
 const d=mod(x*v-y*u+3*h*h)
 return [d*h*h*x,d*h*h*y,x*x*d*u,x*x*d*v,x*y*d*u,x*y*d*v,y*y*d*u,y*y*d*v,
         d*h**3,d*h*x*u,d*h*x*v,d*h*y*u,d*h*y*v].map(mod)
}
// List multisets of (height,weight) by three moments and size.
const tags=new Map()
function patterns(a=[],i=0){
 if(a.length>=2&&mod(a.reduce((z,[h,s])=>z+s,0))===0){
   const code=[1,2,3].map(j=>mod(a.reduce((z,[h,s])=>z+s*h**j,0))).join('')+a.length
   if(!tags.has(code))tags.set(code,[])
   const r=a.findIndex(([h])=>h!==a[0][0])
   if(r>0)tags.get(code).push([a[0],a[r],...a.slice(1,r),...a.slice(r+1)])
 }
 if(a.length<3)for(let j=i;j<20;j++)patterns([...a,[j>>2,j%4+1]],j)
}
patterns()
// Pick the last cubic vectors and solve U,H for the first two.
function *all(t,n,m1,m2,m3,u,v,r,s){
 for(const a of tags.get([m1,m2,m3,n].join(''))??[]){
  const [[h,f],[g,w],...rest]=a
  for(let j=0;j<25**rest.length;j++){
   let l=j,U=u,V=v,R=r,S=s
   const labels=[]
   for(const [b,z] of rest){
    const c=l%5,d=Math.floor(l/5)%5;l=Math.floor(l/25)
    U-=z*c;V-=z*d;R-=b*z*c;S-=b*z*d;labels.push([b,z,c,d])
   }
   const x=mod((g*U-R)*inv[mod(g-h)]*inv[f]),y=mod((g*V-S)*inv[mod(g-h)]*inv[f])
   labels.push([h,f,x,y],[g,w,mod((U-f*x)*inv[w]),mod((V-f*y)*inv[w])])
   let row=target.map(()=>0)
   for(const [i,z,c,d] of labels)row=add(row,high(t,i,c,d),z)
   yield row
  }
 }
}
const pack=a=>a.reduce((x,y)=>x*5+y,0)
const memo=new Map()
function list(t,n,...a){
 const key=[t,n,...a].join('')
 if(!memo.has(key)){
   const z=new Map()
   for(const x of all(t,n,...a))z.set(pack(x),x)
   memo.set(key,[...z.values()])
 }
 return memo.get(key)
}
function test(){
 let sums=0, total=0
 const shapes=[]
 function sizes(a=[]){
  if(a.length===4){
    const n=a.reduce((s,x)=>s+x,0)
    if(n+Math.max(...a)<=13)shapes.push(a)
  }else for(let i=2;i<=3;i++)sizes([...a,i])
 }
 sizes()
 for(const P of k)for(const Q of k)for(const R of k)
 for(const t of k)for(const ns of shapes){
  const m=k.map(t=>[2,mod(P+t),mod(Q+R*t-t*t)])
  const order=k.filter(j=>j!==t)
  // Resolve ties in favor of the largest slope index.
  const room=13-ns.reduce((a,b)=>a+b,0)
  if(order.some((j,i)=>j>t&&ns[i]===room))continue
  if(order.some((j,i)=>!tags.get(m[j].join('')+ns[i])?.length))continue
  for(const A of k)for(const B of k){
   const aa=k.map(t=>[...m[t],2,mod(3-t),A,mod(B-t+2*t*t)])
   // These seven combinations kill every contribution of direction t.
   const proj=a=>pack([a[1]-t*a[0],a[4]-t*a[2],a[5]-t*a[3],a[6]-t*t*a[2],a[7]-t*t*a[3],a[11]-t*a[9],a[12]-t*a[10]].map(mod))
   const sets=order.map((j,i)=>list(j,ns[i],...aa[j]))
   ++total
   sets.sort((a,b)=>a.length-b.length)
   const idx=new Set(sets.pop().map(proj))
   for(const a of sets[0])for(const b of sets[1])for(const c of sets[2]){
    if(idx.has(proj(add(add(add(target,a,-1),b,-1),c,-1))))++sums
   }
  }
 }
 assert.deepEqual([total,sums],[5625,0])
 console.log('Missing vertical, 5625 cases and no match.')
}
test()
