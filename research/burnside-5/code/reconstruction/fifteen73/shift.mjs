// fifteen73/shift.mjs
import {writeFileSync} from 'node:fs'
const high=Number(process.argv[2]||12)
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
lifts.push([10,'xy5',word('')]);lifts.at(-1)[2]=Array(5).fill(B('xy')).reduce((a,b)=>mul(a,b),one)
const vars=Array.from({length:high-4},(_,i)=>i+5).flatMap(labels)
const loc=vars.map(idx)
const cx=v=>loc.map(i=>v[i]).join('')
const d=B('xxy'),e=B('xyy')
function power(a,b,k){while(k--)a=mul(a,b);return a}
const targets=[]
const step=(z,a,b)=>mul(mul(b,z,high),a,high)
for(let u=0;u<5;u++)for(let v=0;v<5;v++)for(let w=0;w<5;w++)for(let r=0;r<5;r++){
 const a=power(power(x,d,u),e,r),b=power(power(y,d,v),e,w)
 const s={x:a,y:b,X:inv(a,high),Y:inv(b,high)}
 let h=[...Z].reduce((z,t)=>mul(z,s[t],high),one)
 for(let i=0;i<5;i++){
  let t=h
  for(let j=0;j<5;j++){
   targets.push(cx(t))
   t=step(t,y,gen.Y)
  }
  h=step(h,x,gen.X)
 }
}
writeFileSync('shift'+high+'.json',JSON.stringify(targets))
