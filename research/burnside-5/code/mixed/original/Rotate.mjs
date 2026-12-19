// Burnside-Mixed/Rotate.mjs
// Check a cyclic reduction and every cut of its short representative.
import assert from 'node:assert/strict';
const inv=w=>[...w].reverse().map(v=>v.toUpperCase()===v?v.toLowerCase():v.toUpperCase()).join('');
const comm=(u,v)=>inv(u)+inv(v)+u+v;
const p=comm('y','x'), q=comm(p,'x'), c='XX'+q+'xx', d='XXX'+q+'xxx';
const t='Y'+d+'y', w=inv(d)+c+d+inv(c);
const word=comm(w,t);
const short='xxYxyXYXyXYxyxxYXyXYxyXYXYxyxYXyyxYXyxYxyXXYXyxYxyxYXyXXYxYxyXYXyy';
function reduce(s){
  const v=[];
  for(const a of s){
    if(v.at(-1)===inv(a))v.pop();
    else if(v.at(-1)===a&&v.at(-2)===a){
      v.pop();v.pop();v.push(inv(a),inv(a));
    }else v.push(a);
  }
  return v.join('');
}
assert.equal(short.length,66);
const cuts=[];
for(let j=0;j<short.length;j++){
 const rot=short.slice(j)+short.slice(0,j);
 let ok=false;
 for(let i=0;i<word.length;i++){
   const h=word.slice(0,i);
   if(reduce(inv(h)+word+h)===rot){cuts.push(i);ok=true;break;}
 }
 if(!ok){
   const parts=[c,inv(d),inv(c),d,inv(t),inv(d),c,d,inv(c),t];
   assert.equal(parts.join(''),word);
   for(let a=0;a<parts.length&&!ok;a++)for(const g of [c,d,t,inv(c),inv(d),inv(t)]){
     for(let i=0;i<g.length;i++){
       const h=parts.slice(0,a).join('')+g.slice(0,i);
       if(reduce(inv(h)+word+h)===rot){
          cuts.push([a,g,i]);ok=true;break;
       }
     }
     if(ok)break;
   }
 }
 assert(ok,'missing '+j);
}
console.log({raw:word.length,short:short.length,cuts});
assert.equal(cuts.length,66);
