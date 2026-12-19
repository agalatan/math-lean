// high/factors.mjs
// Unitriangular matrices in UT(4,5), entries ordered 12,23,34,13,24,14.
import assert from 'node:assert/strict';
const I=[0,0,0,0,0,0];
function mul([a,b,c,d,e,f],[g,h,i,j,k,l]){
  return [a+g,b+h,c+i,d+j+a*h,e+k+b*i,f+l+a*k+d*i].map(t=>t%5);
}
const inv=x=>{const q=mul(x,x);return mul(q,q)};
const cj=(x,y)=>mul(mul(inv(y),x),y);
const M=(a,b)=>[a,a,b,0,0,0];
function evaluate(X,s){
  const row=[...X,...X.slice(0,3).map(t=>cj(t,s))];
  let w=row;
  for(let i=1;i<=6;i++) w=w.slice(1).map((v,j)=>mul(inv(w[j]),v));
  const e7=mul(inv(w[0]),w[1]);
  return [w[0],e7];
}
const X=[M(1,0),M(0,1),I,I,I];
const Y=[M(1,0),M(0,1),M(4,2),I,M(1,3)];
// Both row sums have first superdiagonal (1,1,1).
for(let t=0;t<5;t++){
  const counts=[new Set(),new Set()];
  for(let d=0;d<5;d++)for(let e=0;e<5;e++)for(let f=0;f<5;f++){
    const s=[t,t,t,d,e,f];
    const [w,r]=evaluate(t?X:Y,s);
    counts[0].add(w.slice(0,5).join(''));
    counts[1].add(r.slice(0,t?5:6).join(''));
    if(t){
      assert.deepEqual(w.slice(0,3),[0,0,0]);
      assert.equal(r[4],(3*t)%5);
    }else{
      assert.deepEqual(w.slice(0,5),I.slice(0,5));
      assert.deepEqual(r,[0,0,0,0,0,2]);
    }
  }
  console.log(t,...counts);
}
