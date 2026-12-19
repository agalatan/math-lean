// FourLength.mjs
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
const winners=[];
let count=0,min=Infinity;
function walk(a,path) {
  if(path.length===4) {
    ++count;
    const w=cyclic(inv(a)+'A'+a+'a');
    if(w.length<min) {min=w.length;winners.length=0;}
    if(w.length===min)winners.push(path.join(' '));
    if(path.join(' ')==='11D 11H 11D 11D')assert.equal(w.length,128);
    return;
  }
  for(const j of [1,2])for(const i of [1,2]){
    const v=reduce(a.repeat(i)),w=reduce('A'.repeat(j)+v+'a'.repeat(j));
    const forms={D:inv(v)+w,P:v+inv(w),H:v+w+v+w+v};
    for (const z of path.length===1?['H']:['D','P','H'])
      walk(reduce(forms[z]),[...path,''+j+i+z]);
  }
}
walk('b',[]);
assert.deepEqual([count,min,winners.length],[6912,104,8]);
assert(winners.every(p=>/^21[DP] 21H 11[DP] 11[DP]$/.test(p)));
console.log({count,min,winners});
