// NextThin.mjs
// Test the first omitted monomial X^c Y using 2 by 2 affine triangular matrices.
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
const target="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY";
for(const d of process.argv.slice(2).map(Number)){
 const factors=JSON.parse(readFileSync("thin"+d+".json"));
 const bin=(a,n)=>{let b=1n;for(let i=1;i<=n;i++)b=b*(a+1n-BigInt(i))/BigInt(i);return b;};
 const arr=f=>Array.from({length:d+1},(_,i)=>f(i));
 const binCache=new Map();
 function shift(p,u){
   if(!p||u===zero)return u;
   if(!binCache.has(p))binCache.set(p,arr(i=>bin(p,i)));
   const row=binCache.get(p);
   if(u===one)return row;
   return arr(i=>{let total=0n;for(let j=0;j<=i;j++)total+=row[i-j]*u[j];return total;});
 }
 const zero=arr(()=>0n),one=arr(i=>i?0n:1n);
 const id=[0n,zero];
 function mul([a,u],[b,v]){const q=shift(a,v);return [a+b,arr(i=>u[i]+q[i])];}
 function inv([a,u]){return [-a,shift(-a,u).map(x=>-x)];}
 const gen={x:[1n,zero],y:[0n,one]};gen.X=inv(gen.x);gen.Y=inv(gen.y);
 const word=w=>[...w].reduce((s,c)=>mul(s,gen[c]),id);
 function power(key,v){
   if(key==='x')return [v,zero];
   if(key==='y')return [0n,one.map(x=>v*x)];
   if(/[y]/.test(key.slice(2)))return id;
   const core=[...key].map(t=>gen[t]).reduce((a,b)=>mul(mul(inv(a),inv(b)),mul(a,b)));
   assert.equal(core[0],0n);return [0n,core[1].map(x=>x*v)];
 }
 let f=id;
 for(const [w,g]of factors){
   const h=g.reduce((s,[key,v])=>mul(s,power(key,BigInt(v))),id);
   f=mul(f,mul(mul(h,word(w.repeat(5))),inv(h)));
 }
 const t=word(target);assert.equal(t[0],f[0]);assert.deepEqual(t[1].slice(0,d),f[1].slice(0,d));
 const e=t[1][d]-f[1][d];assert.notEqual(e,0n);
 console.log("class",d,"X^"+d+"Y","target minus product",e.toString());
}
