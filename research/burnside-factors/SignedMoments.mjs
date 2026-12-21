// codex-8e3d, #383. Run from this directory with Node.js 20 or later.
import assert from 'node:assert/strict'
import { cols, lines, prefix, fifth, suffix, projectCubic } from '../burnside-star/lifts/FullCubicLabels.mjs'
import { column } from '../burnside-star/disks/Polar.mjs'
import { target } from '../burnside-star/moments/Target.mjs'
const k=[0,1,2,3,4], inv=[0,1,3,2,4], mod=v=>(v%5+5)%5
const J2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
function mag(w){
 const a=new Uint8Array(4096)
 a[1]=1
 for(const c of w){
  const y=+(c.toLowerCase()==='b')
  if(c==='a'||c==='b')for(let j=2047;j>0;j--)a[2*j+y]=(a[2*j+y]+a[j])%5
  else for(let j=1;j<=2047;j++)a[2*j+y]=(5+a[2*j+y]-a[j])%5
 }
 return a
}

const scale=(v,s)=>v.map(x=>mod(x*s))
function add(a,b,s=1){return a.map((x,i)=>mod(x+s*b[i]))}
function reduce(row,basis){
 for(let i=0;i<row.length;i++)if(row[i]){
  const p=basis[i]
  if(!p)return i
  const s=5-row[i]
  for(let j=i;j<row.length;j++)row[j]=(row[j]+s*p[j])%5
 }
 return -1
}
function insert(row,basis){
 const i=reduce(row,basis)
 if(i>=0)basis[i]=scale(row,inv[row[i]])
 return i
}
const polar=[]
for(const p of lines)
 insert([...projectCubic(fifth(prefix(p))),...p.slice(3),...column(p)],polar)
assert.equal(polar.filter(Boolean).length,54)
assert(polar.length<=cols.length+2)

const mags=new Map()
function visit(g,A,B,C){
 // C is the coefficient of [Y,X] in the class-two log.
 const w=[...g].reverse().join('').toUpperCase()+J2+g
 const u=mag(w)
 assert(!u.slice(2,64).some(Boolean))
 const log=Uint8Array.from(cols.map(i=>u[i]))
 mags.set(g,log)
 const predicted=target.slice()
 function shift(n,pairs){
  for(const [i,t] of pairs)predicted[i]=mod(predicted[i]+n*t)
 }
 shift(A,[[22,3],[32,1],[33,1],[34,2],[35,2],[38,2],[40,2],[45,1],[47,2],[49,3],[50,1],[51,4],[52,1]])
 shift(B,[[23,3],[35,3],[46,1],[51,1],[53,3]])
 shift(C+A*B,[[35,2],[51,4],[53,2]])
 shift(A*B,[[53,2]])
 shift(A*A,[[34,2],[38,4],[47,3],[50,4],[52,4]])
 const row=[...projectCubic(log),mod(2+3*A),mod(2+3*B),...predicted]
 assert.equal(reduce(row,polar),-1,g)
 if(g.length<5){
  visit(g+'a',A+1,B,C+3*B)
  visit(g+'b',A,B+1,C-3*A)
 }
}
visit('',0,0,0)
assert.equal(mags.size,63)
console.log('All 63 conjugate columns verified.')

// Z nonzero and the vertical direction missing. Use the seven
// combinations of Scan.mjs, then check the omitted direction as well.
const pack=row=>row.reduce((x,y)=>5*x+y,0)
const heights=new Map()
function patterns(r=[],i=0){
 if(r.length>=2){
  const [m0,...m]=[0,1,2,3].map(j=>mod(r.reduce((z,[h,s])=>z+s*h**j,0)))
  if(!m0 && m[0]===2){
   const code=pack([...m,r.length])
   if(!heights.has(code))heights.set(code,[])
   const a=r.findIndex(([h])=>h!==r[0][0])
   assert(a>0)
   heights.get(code).push([r[0],r[a],...r.slice(1,a),...r.slice(a+1)])
  }
 }
 if(r.length<3)for(let l=i;l<20;l++)patterns([...r,[l>>2,l%4+1]],l)
}
patterns()
const cache=new Map()
function choices(t,m,n,F,G){
 const code=pack([t,...m,n,F,G])
 if(cache.has(code))return cache.get(code)
 const result=new Map()
 for(const [[h,s],[g,r],...other] of heights.get(pack([...m,n]))??[]){
  for(let i=0;i<(n===3?25:1);i++){
   const [q,w]=other[0]??[0,0], x=i%5,y=Math.floor(i/5)
   const U=2-w*x, V=3-t-w*y
   const u=mod((g*U-F+w*q*x)*inv[mod(g-h)]*inv[s])
   const v=mod((g*V-G+w*q*y)*inv[mod(g-h)]*inv[s])
   const first=scale(column([1,t,h,u,v]).slice(39,52),s)
   const second=column([1,t,g,mod((U-s*u)*inv[r]),mod((V-s*v)*inv[r])])
   const row=add(add(first,second.slice(39,52),r),column([1,t,q,x,y]).slice(39,52),w)
   result.set(pack(row),row)
  }
 }
 const list=[...result.values()]
 cache.set(code,list)
 return list
}
function missing(v){
 const goal=[0,4,0,0,0,3,2,4,mod(4+3*v),0,4,mod(2+4*v),2]
 let count=0,hits=0
 for(const P of k)for(const Q of k)for(const L of k)for(const t of k){
  const m=k.map(j=>[2,mod(P+j),mod(Q+L*j-(1+4*v)*j*j)])
  const order=k.filter(j=>j!==t)
  const proj=a=>pack([a[1]-t*a[0],a[4]-t*a[2],a[5]-t*a[3],
    a[6]-t*t*a[2],a[7]-t*t*a[3],a[11]-t*a[9],a[12]-t*a[10]].map(mod))
  for(let mask=0;mask<16;mask++){
   const ns=order.map((_,i)=>2+((mask>>i)&1)), room=13-ns.reduce((x,y)=>x+y)
   if(order.some((j,i)=>ns[i]+Number(j>t)>room || !heights.has(pack([...m[j],ns[i]]))))continue
   for(const A of k)for(const B of k){
    const select=(j,n)=>choices(j,m[j],n,mod(A-2*v*j),mod(B-j+2*j*j))
    const [u,w,y,z]=order.map((j,i)=>select(j,ns[i])).sort((x,y)=>x.length-y.length)
    const idx=new Set(z.map(proj))
    count++
    for(const a of u)for(const b of w)for(const c of y){
     const need=add(add(add(goal,a,-1),b,-1),c,-1)
     if(!idx.has(proj(need)))continue
     hits++
     assert.equal(room,3)
     for(const d of z)for(const n of [2,3]){
      const key=pack(add(need,d,-1))
      assert(!select(t,n).some(f=>pack(f)===key))
     }
    }
   }
  }
 }
 return [count,hits]
}
const scan=k.map(missing)
assert.deepEqual(scan,[[5625,0],[6250,75],[9500,45],[6250,45],[5625,15]])
console.log('Missing vertical. Cases and projected hits',scan,'no full match.')

// With vertical present, use the leading coefficients in Fifteen §4.
// In a doubleton the height deviations are opposite, with square Q.
const targets=new Map()
for(const v of k)for(const m of k.slice(1))for(const A of k)for(const C of k)for(const e of k){
 const D=-1-A+6*m*C, E=2-e+9*m*C*C
 const K=2*C*E-C*C*D, T=2*C*K-C*C*E
 const jx=(D*(e-2*C*A)+E*A)*inv[m], jy=(D*(2+2*C)-E)*inv[m]
 const mx=(E*(e-2*C*A)+K*A)*inv[m], my=(E*(2+2*C)-K)*inv[m]
 if(mod(jy+3)||mod(my+1-m))continue
 const key=pack([3+m,4+2*m*C,1+4*v+3*m*C*C,A-2,e+2*v,4+K,4+3*v+T,2+jx,m+4*v+mx].map(mod))
 if(!targets.has(key))targets.set(key,[])
 targets.get(key).push([v,m,A,C,e])
}
const points=[],matches=[]
for(const h of k)for(const x of k)for(const s of k.slice(1)){
 const d=3*h*h-x
 const row=[1,h,h*h,h**3,x,h*x,h*h*d,h**3*d,d*x,h*d*x].map(v=>mod(v*s))
 points.push({h,x,s,row})
}
let tested=0
function vertical(a=Array(10).fill(0),j=0,r=[]){
 if(!a[0]){
  tested++
  for(const param of targets.get(pack(a.slice(1)))??[])matches.push({param,r})
 }
 if(r.length<3)for(let i=j;i<points.length;i++)
  vertical(add(a,points[i].row),i,[...r,points[i]])
}
vertical()
assert.equal(tested,33751)
assert.deepEqual(matches.map(({param})=>param).sort(),[
 [0,1,4,1,4],[0,1,4,1,4],[1,1,4,4,3],[1,1,4,4,3]])
assert(matches.every(({r})=>r.length===3))
console.log('Vertical matches',matches.map(({param,r})=>[param,r.map(({h,x,s})=>[h,x,s].join(''))]))

// Reconstruct all labels on the five pairs and the vertical triple.
// Ignore both last coordinates. Invisible labels only supply Z and R.
function* boundary({param:[v,m,A,C,e],r}){
 assert.equal(m,1)
 assert.equal(A,4)
 const want=target.slice(0,52)
 for(const [i,t] of [[34,2],[38,4],[47,3],[50,4]])want[i]=mod(want[i]+v*t)
 const [p,q,l]=r.slice().sort((x,y)=>x.h-y.h)
 // Pick two different heights for solving the two vertical totals.
 const [i,j,o]=p.h===q.h ? [p,l,q] : [p,q,l]
 assert.notEqual(i.h,j.h)
 for(const a of k)for(const b of k)for(const f of k)for(const g of k)for(const u of k)for(const radius of [1,2]){
  const finite=[]
  for(const t of k)for(const offset of [radius,-radius]){
   const c=C*t+a, h=c+offset
   const x=(g+e*t+(h-2*c)*A)*inv[m]
   const y=(u+f*t+2*t*t+(h-2*c)*(b-t))*inv[m]
   finite.push([inv[mod(2*offset)]*m%5,[1,t,h,x,y].map(mod)])
  }
  // m=1, A=4. Invisible totals Z=4, R=(0,-b).
  let need=add(want,column([0,0,1,0,mod(b)]),-4)
  for(const [s,label] of finite)need=add(need,column(label),-s)
  for(const y of k){
   const U=2+b-o.s*y, H=1+f-o.s*o.h*y
   const yi=mod((j.h*U-H)*inv[mod(j.h-i.h)]*inv[i.s])
   const yj=mod((U-i.s*yi)*inv[j.s])
   const vert=[[i,yi],[j,yj],[o,y]].map(([p,c])=>[p.s,[0,1,p.h,p.x,c]])
   let diff=need
   for(const [s,label] of vert)diff=add(diff,column(label),-s)
   if(!diff.some(Boolean))yield [v,finite.concat(vert)]
  }
 }
}

// Keep the actual fixed-label changes through degree ten.
// The signed conjugators are allowed to contribute any orbit difference.
const cap=cols.findIndex(x=>x>=2048), initial=[], raw=mags.get('').slice(0,cap)
for(const [g,col] of mags)if(g.length<=4)insert(add(col.slice(0,cap),raw,-1),initial)
const rhs=add(raw,fifth(prefix([0,0,1,0,0])),-4)
const known=new Map()
function info(label){
 const key=pack(label)
 if(!known.has(key)){
  const a=prefix(label), base=fifth(a).slice(0,cap),changes=[]
  for(const [w,c] of suffix)if(c<=5)
   insert(add(fifth(a+w).slice(0,cap),base,-1),changes)
  known.set(key,[base,changes.filter(Boolean)])
 }
 return known.get(key)
}
const count=[0,0]
for(const row of matches)for(const [v,list] of boundary(row)){
 count[v]++
 let residual=rhs
 const basis=initial.slice()
 for(const [s,label] of list){
  const [base,diffs]=info(label)
  residual=add(residual,base,-s)
  for(const d of diffs)insert(d.slice(),basis)
 }
 assert.equal(basis.filter(Boolean).length,134)
 const pivot=reduce(residual,basis)
 assert(pivot>=0)
}
assert.deepEqual(count,[2500,2500])
console.log('Degree ten, fixed supports with all orbit differences',count,'excluded.')
