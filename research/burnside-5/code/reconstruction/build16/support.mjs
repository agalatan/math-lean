// build16/support.mjs
// F_5 Magnus expansions. Index 1 is the empty word, X appends 0 and Y appends 1.
import assert from 'node:assert/strict'
const n=16,N=2<<n,L=2<<(n-4)
const mod=a=>(a%5+5)%5,least=a=>mod(a+2)-2
const one=new Int32Array(L);one[1]=1
const unit=new Int32Array(N);unit[1]=1
const l=Uint8Array.from({length:N},(_,i)=>31-Math.clz32(i))
function mul(a,b,n=a.length) {
 const o=new Int32Array(n),J=[]
 for(let j=1;j<Math.min(n,b.length);j++)if(b[j])J.push(j)
 for(let i=1;i<Math.min(n,a.length);i++)if(a[i]){
  const stop=n>>l[i]
  for(let k=0;k<J.length;k++){
   const j=J[k]
   if(j>=stop)break
   o[((i-1)<<l[j])+j]+=a[i]*b[j]
  }
 }
 for(let i=1;i<n;i++)o[i]=mod(o[i])
 return o
}
const x=one.slice(),y=one.slice();x[2]=y[3]=1
const inv=a=>{
 const v=a.map((u,i)=>i===1?0:mod(-u))
 let r=a,depth=1
 while(depth<v.length&&!v[depth])depth++
 if(depth>=v.length)return a.slice()
 const low=l[depth]
 for(let j=low;j<=l[a.length-1];j+=low){
  r=j===low?v.slice():mul(r,v)
  r[1]=1
 }
 return r
}
const gen={x,y,X:inv(x),Y:inv(y)}
const power=(a,k)=>{
 if(k<0)return power(inv(a),-k)
 let r=one
 while(k){if(k%2)r=mul(r,a);k=k>>1;if(k)a=mul(a,a)}
 return r
}
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const labels=n=>Array.from({length:2**n},(_,i)=>i.toString(2).padStart(n,'0').replaceAll("0","x").replaceAll("1","y")).filter(ly)
const memo=new Map()
function Lyndon(w){
 if(w.length===1)return gen[w]
 if(memo.has(w))return memo.get(w)
 let i=1;while(!ly(w.slice(i)))i++
 const a=Lyndon(w.slice(0,i)),b=Lyndon(w.slice(i))
 let c=mul(inv(mul(b,a)),mul(a,b))
 memo.set(w,c);return c
}
const idx=w=>parseInt('1'+w.replaceAll('x','0').replaceAll('y','1'),2)
const Z="YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx"
const whole={x:unit.slice(),y:unit.slice()};whole.x[2]=whole.y[3]=1;whole.X=inv(whole.x);whole.Y=inv(whole.y)
const residue=[...Z].reduce((a,c)=>mul(a,whole[c]),unit)
const words=Array.from({length:n-4},(_,i)=>i+5).flatMap(labels)
const Ix=words.map(idx)
const project=a=>Uint8Array.from(Ix,i=>a[i])
const powerMemo=new Map()
function root(row){
 let r=one
 for(const [w,k] of row)if(k){
  const key=w+','+k
  if(!powerMemo.has(key))powerMemo.set(key,power(Lyndon(w),k))
  r=mul(r,powerMemo.get(key))
 }
 return r
}
function fifth(u){
 let v=u.slice();v[1]=0
 let q=v
 for(let j=1;j<=4;j++)q=mul(q,v,L<<j)
 return q
}
const plus=(a,b,t)=>a.map((v,i)=>mod(v+t*b[i]))
const rep=(v,k)=>Array.from({length:Math.abs(k)},()=>k>0?v:v.slice().reverse().map(([w,t])=>[w,-t])).flat()
const pitch=[2,3,4,5].flatMap(labels).concat(['x5','y5'],labels(6))
const fromWord=s=>[...s].map(c=>[c.toLowerCase(),c===c.toLowerCase()?1:-1])
function basisRow(s,r){
 assert(['x','xy','xY','y','xyy','xYY','0','cubic'].includes(s))
 assert(r.length===23 && r.every(Number.isSafeInteger))
 let row
 if(s==='0'||s==='cubic'){
  assert.equal(mod(r[0]),0)
  row=s==='0'?[['xy',1]]:[]
 }else row=fromWord(s)
 for(const [j,h] of r.entries())if(mod(h)){
  row.push(j===12||j===13?[j===12?'x':'y',5*least(h)]:[pitch[j],least(h)])
 }
 return row
}
// Undo the suffix correction in weight six by triangular collection.
// In F_5, [a,b^5] is a Lie polynomial, so the residual must vanish.
function undo(rows){
 const suffix=new Int32Array(64),base=labels(6)
 const out=[]
 for(const [s,t,r0] of rows.slice().reverse()){
  assert(Number.isSafeInteger(t)&&mod(t))
  const r=r0.slice(),a=root(basisRow(s,r))
  const h=new Int32Array(128)
  for(const i of [2,3])for(let j=32;j<64;j++){
   const k=3*a[i]*suffix[j]
   h[(i-1)*32+j]-=k
   h[(j-1)*2+i]+=k
  }
  for(const [k,w] of base.entries()){
   const c=mod(h[idx(w)])
   if(!c)continue
   r[14+k]=mod(r[14+k]+c)
   const z=Lyndon(w)
   for(let j=64;j<128;j++)h[j]-=c*z[j]
  }
  assert(h.every(x=>mod(x)===0),'weight-six correction did not collect')
  for(let j=32;j<64;j++){
   let c=t
   for(let mask=1;mask<32;mask*=2)c*=a[j&mask?3:2]
   suffix[j]=mod(suffix[j]+c)
  }
  out.push([s,t,r])
 }
 return out.reverse()
}
export {mod,least,one,unit,power,fromWord,rep,pitch,labels,words,Ix,root,fifth,residue,mul,Lyndon,project,plus,Z,basisRow,undo}
