// Expand.mjs
// Exact length in the free product of two cyclic groups of order 5.
// a is the fixed generator, b the other generator. Capitals are inverses.
import assert from 'node:assert/strict';
const inv = w => [...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
function reduce(w) {
  const s=[];
  for(const c of w){
    const C=String.fromCharCode(c.charCodeAt(0)^32);
    if(s.at(-1)===C)s.pop();
    else if(s.at(-1)===c&&s.at(-2)===c)s[s.length-1]=s[s.length-2]=C;
    else s.push(c);
  }
  return s.join('');
}
function cyclic(w) {
  let s=reduce(w);
  while (s.length>2 && s.at(-1).toLowerCase()===s[0].toLowerCase()){
    const k=s[1]===s[0]?2:1;
    s=reduce(s.slice(k)+s.slice(0,k));
  }
  return s;
}
function shrink(s){
  for(;;){
    let best=0, step;
    const t=s+s, n=s.length;
    for(let i=0;i<n;++i)for(let k=2;5*k<2*n;++k){
      const root=t.slice(i,i+k), fifth=root.repeat(5);
      let j=k;
      while(j<Math.min(5*k,n)&&t[i+j]===fifth[j])++j;
      if(2*j-5*k>best){
        best=2*j-5*k;step={i,k,j,root};
      }
    }
    if(!step)return s;
    const {i,k,j,root}=step;
    const z=cyclic(inv(root.repeat(5).slice(j))+t.slice(i+j,i+n));
    console.log(s.length,i,root,j,z.length);
    s=z;
  }
}
const marks=['aBAAcdCEADCaD','aBBCBBdcEBAeD','aBcAeedeeCDbe','aCCBcEcAECDAe','acebd','adbec','abcde','aedcb'];
function alpha(s,i){
  return reduce(s.replace(/[aA]/g,c=>c==='a'?'a'+'b'.repeat((i+10)%5):'B'.repeat((i+10)%5)+'A'));
}
const v=reduce("AA"+alpha("ABBAA",-1)),V=Array.from({length:5},(_,i)=>alpha(v,-i));console.log(V);
const expand=s=>reduce([...s].map(c=>{let w=V[c.toLowerCase().charCodeAt()-97];return c>='a'?w:inv(w)}).join(''));
import fs from 'node:fs';
let data=[];
for(let w of marks){
 let m=expand(w); let u=cyclic(m),best=u;
 for(let i=0;i<5;i++)for(let j of [1,2])for(let k of [1,2]){
 let t=cyclic(alpha(u,i).replace(/[aAbB]/g,c=>c.repeat(c.toLowerCase()==='a'?j:k)));if(t.length<best.length)best=t;
 }
 let h=shrink(best);console.log(w,m.length,u.length,best.length,h.length,h);data.push({w,u,h})
}
fs.writeFileSync('start.json',JSON.stringify(data,null,2))
