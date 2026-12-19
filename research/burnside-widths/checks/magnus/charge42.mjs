// charge.mjs
import assert from 'node:assert/strict'
const high=9
const N=2<<high,top=high-4
const Z='YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx'
function mul(a,b,d=top){
 const limit=2<<d,z=new Int32Array(limit),J=[]
 for(let j=1;j<Math.min(b.length,limit);j++)if(b[j])J.push(j)
 for(let i=1;i<Math.min(a.length,limit);i++)if(a[i])for(let t=0;t<J.length;t++){
    const j=J[t],k=((i-1)<<(31-Math.clz32(j)))+j
    if(k>=limit)break
    z[k]+=a[i]*b[j]
 }
 for(let k=1;k<limit;k++)z[k]%=5
 return z
}
const one=new Int32Array(N);one[1]=1
const x=one.slice(),y=one.slice();x[2]=y[3]=1
function inv(a,lim=top){
 const u=a.map(v=>(5-v)%5);u[1]=0
 let q=one;for(let i=0;i<lim;i++){q=mul(u,q,lim);q[1]=1}
 return q
}
const gen={x,y,X:inv(x,high),Y:inv(y,high)}
const word=(w,d=top)=>[...w].reduce((r,s)=>mul(r,gen[s],d),one)
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const memo=new Map()
function B(w){
 if(w.length===1)return gen[w]
 if(memo.has(w))return memo.get(w)
 let i=1;while(!ly(w.slice(i)))i++
 const a=B(w.slice(0,i)),b=B(w.slice(i))
 const v=mul(inv(mul(b,a)),mul(a,b))
 memo.set(w,v);return v
}
const labels=d=>Array.from({length:2**d},(_,i)=>i.toString(2).padStart(d,'0').replaceAll('0','x').replaceAll('1','y')).filter(ly)
const idx=w=>parseInt('1'+w.replaceAll('x','0').replaceAll('y','1'),2)
const lifts=Array.from({length:top-1},(_,i)=>i+2).flatMap(d=>[...labels(d).map(w=>[d,w,B(w)]),...(d===5?[['x'],['y']].map(([a])=>[5,a+'5',word(a.repeat(5))]):[])])
const mod=x=>(x%5+5)%5
function h(A,i,j){
 const coeff=(r,s)=>A[idx('x'.repeat(r)+'y'+'x'.repeat(s)+'y')]
 return coeff(i-1,j)-coeff(i,j-1)
}
function phi(A){
 let u=0
 for(let t=1;t<=4;t++)u+=[0,1,2,2,1][t]*(h(A,8-t,1)+h(A,3,6-t))
 return u
}
function theta(R){
 const a=R.slice();a[1]=0
 let q=a,z=0
 for(const c of [1,2,2,1]){z+=c*h(q,3,1); q=mul(q,a,9)}
 return mod(z-phi(q))
}
assert.equal(mod(-phi(word(Z,9))),1)
for(const s of ['x','xy','xY','xyy','xYY','y']){
 const table=new Map()
 function run(r,cost,left,last){
   if(cost===total){
   const value=theta(r)
   let base=0
   function expand(i,t,f){
    if(i===14){base+=f*(table.get(t.join(''))??0);return}
    for(let j=0;j<=left[i];j++){
     const C=[[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1]][left[i]][j]
     expand(i+1,t.concat([j]),f*C)
    }
   }
   expand(0,[],1)
   const z=mod(value-base)
   if(z)table.set(left.join(''),z)
   }
   for(let i=last;i<14;i++){
    const [w,,b]=lifts[i]
    if(cost+w>5)break
    left[i]++;run(mul(r,b),cost+w-1,left,i);left[i]--
   }
 }
 let total;for(total=0;total<=4;total++)run(word(s),0,Array(14).fill(0),0)
 console.log(s,table)
 if(s!=='y')assert.equal(table.size,0)
 else assert.deepEqual(Object.fromEntries(table),{
   '10000000000000':3,'01000000000000':4,'00100000000000':3,
   '11000000000000':2,'00010000000000':1,'00000001000000':2,'00000000100000':1
 })
}
