//  Burnside-Nielsen/Thresholds.mjs
import assert from 'node:assert/strict';
// Degree 5,6,7 relations in F5<X,Y>. Index words lexicographically.
function rank(rows){
  const piv=[];
  for(const row of rows){
    const a=row.slice();
    for(let i=0;i<a.length;i++)if(a[i]){
      if(!piv[i]){
        piv[i]=a.map(x=>x*[0,1,3,2,4][a[i]]%5);
        break;
      }
      const t=5-a[i];
      for(let j=i;j<a.length;j++)a[j]=(a[j]+t*piv[i][j])%5;
    }
  }
  return piv.filter(Boolean).length;
}
const product=(x,y)=>x.flatMap(a=>y.map(b=>a*b%5));
const minus=(x,...ys)=>ys.reduce((z,y)=>z.map((v,i)=>(v+5-y[i])%5),x);
const br=(x,y)=>minus(product(x,y),product(y,x));
const X=[1,0], Y=[0,1];
const fifth=x=>[1,2,3,4].reduce(z=>product(z,x),x);
const r5=[1,2,3,4].map(t=>minus(fifth([1,t]),fifth(X),fifth([0,t])));
const next=rows=>rows.flatMap(v=>[br(v,X),br(v,Y)]);
const r6=next(r5),r7=next(r6);
for(const V of [X,Y])for(let t=0;t<5;t++){
 let z=br(br(Y,X),V);
 for(let i=0;i<4;i++)z=br(z,[1,t]);
 r7.push(z);
}
console.log("Ranks in degrees 5, 6, 7", [r5,r6,r7].map(rank));
const r8=next(r7);
console.log("bracket",rank(r8));
for(const V of [X,Y])for(const W of [X,Y])for(let t=0;t<5;t++){
 let z=br(br(br(Y,X),V),W);
 for(let i=0;i<4;i++)z=br(z,[1,t]);
 r8.push(z);
}
console.log("all",rank(r8));
assert.equal(rank(r8),26);
const roots=new Map([[1,'x']]);
for(const w of roots.values())for(const [x,y] of [['x','yx'],['xY','y']]){
  const inv=s=>[...s].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('');
  const word=[...w].map(c=>({x,y,X:inv(x),Y:inv(y)})[c]).join('');
  let a=0,b=0;
  for(const c of word){a=(a+(c==='x')+4*(c==='X'))%5;b=(b+(c==='y')+4*(c==='Y'))%5}
  if(!roots.has(a+5*b))roots.set(a+5*b,word);
}
assert.equal(roots.size,24);
const phase=[0,0,0,3,2];
for(let r=1;r<=2;r++){
 const counts=[0,1].map(()=>[0,1].map(()=>[0,0,0,0,0]));
 for(const w of roots.values())for(const i of [0,1]){
  let j=i,t=0;
  for(const c of w.repeat(r)){
   j=(j+(c==='x')+4*(c==='X'))%5;
   t=(t+phase[j]*((c==='y')+4*(c==='Y')))%5;
  }
  if(j<2){
   counts[i][j][t]++;
   counts[j][i][(5-t)%5]++;
  }
 }
 const d=r===1?[4,0,2,2,0]:[4,2,0,0,2];
 const e=r===1?[10,0,0,0,0]:[0,0,5,5,0];
 assert.deepEqual(counts,[[d,e],[e,d]]);
 console.log('Verified the two-dimensional compression for power',r);
}
