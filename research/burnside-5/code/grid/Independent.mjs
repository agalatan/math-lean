// Burnside-Grid/Independent.mjs
// Dual certificates in the augmentation algebra F5<P,G,T> through degree n.
// Bit order 1,2,4,8 is C10,C11,C20,C21. No elimination or group library.
import assert from 'node:assert/strict';
const mod=n=>(n%5+5)%5;
const low='GPGTP GPGPT GGPTP GGPPT GPPT GGPP GPP'.split(' ');
const high='GPGGTP GPGGPT GGTPGP GGTGPP GGPTGP GGPGTP GGPGPT GGGPTP GGGPPT GGPGP GGGPP'.split(' ');
const rows=[
 // mask, coefficients on low, coefficients on high (if present)
 [1,'0122141'],[2,'0122140'],[4,'0122144'],[8,'0122143'],
 [3,'1040020'],[5,'1112111'],[6,'1234200'],[9,'1423434'],[10,'1112110'],[12,'1040022'],
 [7,'0203040','12432213214'],[11,'4213020','12432213214'],
 [13,'2422212','12432213214'],[14,'1432240','12432213214']
];
const certificates=rows.map(([mask,a,b=''])=>{
 assert.equal(a.length,low.length);
 assert(!b||b.length===high.length);
 const f=Object.fromEntries([...(a+b)].map((t,i)=>[[...low,...high][i],+t]));
 return [mask,b?6:5,f];
});
certificates.push([15,6,{GPGPGT:1,GPGGTP:3,GPGGPT:4,GGPPGT:2,GGPGTP:4,GGGPTP:3,
 GGGPPT:3,GPPGT:1,GPGTP:1,GPGPT:4,GGPTP:2,GGPPT:2,GGPGP:2,GGGPP:3,GGPP:4}]);

// Words h of total length <= bound, split at every cut into left/right factors.
function* contexts(bound,a=''){
 for(let i=0;i<=a.length;i++)yield [a.slice(0,i),a.slice(i)];
 if(a.length<bound)for(const z of 'PGT')yield*contexts(bound,a+z);
}
function powerIdeal(n,f){
 // Write a positive-degree polynomial as L+Q+..., with degrees 1,2.
 // (L+Q+...)^5 = L^5 + sum_i L^i Q L^(4-i) mod degree 7.
 // Check every coefficient formally in the entries of L and Q.
 const values=new Map();
 function add(key,k){values.set(key,mod((values.get(key)||0)+k));}
 const sym=s=>s.split('').sort().join('');
 for(const [w,k] of Object.entries(f)){
  if(w.length===5)add('5:'+sym(w),k);
  if(w.length===6){
   assert.equal(n,6);
   add('left:'+w[0]+sym(w.slice(1)),k);
   add('right:'+sym(w.slice(0,-1))+w[5],k);
   for(let i=0;i<5;i++)add('6:'+w.slice(i,i+2)+sym(w.slice(0,i)+w.slice(i+2)),k);
  }
 }
 for(const [key,value] of values)assert.equal(value,0,key);
}
function relations(n){
 const sum=(...terms)=>{
  const result={};
  for(const [w,k] of terms){
   if(w.length>n)continue;
   const a=mod((result[w]||0)+k);
   if(a)result[w]=a;else delete result[w];
  }
  return result;
 };
 const mul=(...args)=>args.reduce((a,b)=>sum(...Object.entries(a).flatMap(
  ([w,k])=>Object.entries(b).map(([z,l])=>[w+z,k*l]))));
 const minusOne=a=>sum(...Object.entries(a),['',-1]);
 function inv(a){
  const z=minusOne(a),terms=[['',1]];
  let b={'':1};
  for(let i=1;i<=n;i++){
   b=mul(b,z);
   for(const [w,k] of Object.entries(b))terms.push([w,i%2?-k:k]);
  }
  return sum(...terms);
 }
 const by=(a,b)=>mul(inv(b),a,b),br=(a,b)=>mul(inv(a),by(a,b));
 const el=z=>({'':1,[z]:1}),P=el('P'),g=el('G'),T=el('T');
 const B=by(P,g),C=by(B,g),r=mul(B,inv(P)),r2=mul(C,inv(P));
 const X=by(r,T),Y=by(r2,T),Y1=by(by(r,g),T);
 const tests=[br(P,X),br(B,X),br(P,Y),br(B,Y),br(r,X),br(r,Y1),br(P,r),br(r,by(r,g)),r];
 return tests.map(t=>Object.entries(minusOne(t)));
}
certificates.push([0,3,{PPG:1}]);
const tests={3:relations(3),5:relations(5),6:relations(6)};
for(const [mask,n,f] of certificates.sort((a,b)=>a[0]-b[0])){
 powerIdeal(n,f);
 const apply=(a,l='',r='')=>mod(a.reduce((s,[w,k])=>s+k*(f[l+w+r]||0),0));
 const out=tests[n].map(a=>apply(a));
 for(let i=0;i<4;i++){
  const a=tests[n][i];
  assert(a.every(([w])=>w.length>=3));
  if(mask&(1<<i)){
   for(const [l,r] of contexts(n-3))assert.equal(apply(a,l,r),0);
  }else assert.notEqual(out[i],0);
 }
 if(n===6&&(mask&3)!==3)assert.notEqual(out[4],0);
 if(n===6&&mask!==15)assert.notEqual(out[5],0);
 if(n===5&&(mask&3)&&(mask&12))assert(out[4]&&out[5]);
 if(n===5&&[1,2,4,8].includes(mask))assert(out[4]&&out[5]);
 if(mask===15)assert(out[6]&&out[7]&&out[8]);
 console.log('mask',mask,'class <=',n,'C10 C11 C20 C21 D0 D1 [P,r] [r,r^g] r:',out.join(' '));
}
