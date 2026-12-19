// Shorten.mjs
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
function test(path){
  let a='b';
  for(const [j,i,z] of path.split(' ')){
    const v=reduce(a.repeat(i)),w=reduce('A'.repeat(j)+v+'a'.repeat(j));
    a=reduce({D:inv(v)+w,P:v+inv(w),H:v+w+v+w+v}[z]);
  }
  const s=cyclic(inv(a)+'A'+a+'a');
  const z=shrink(s);
  console.log(path,z.length,z);
}
for (const r of 'DP')for(const s of 'DP')for(const t of 'DP')test('21'+r+' 21H 11'+s+' 11'+t);
