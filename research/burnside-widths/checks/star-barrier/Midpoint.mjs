// Midpoint.mjs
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
import {writeFileSync} from 'node:fs';
const power=(w,n)=>reduce(n<0?inv(w).repeat(-n):w.repeat(n));
const by=(w,x)=>reduce(inv(x)+w+x);
const br=(w,x)=>reduce(inv(w)+by(w,x));
const t='a',y='b',d=br(y,t),c=reduce((d+by(d,t)).repeat(2)+d),z=br(c,t),e=br(z,t),u=br(br(d,t),t);
function ratio(i){
 let W=i=>reduce(by(u,power(t,-i))+by(u,power(t,i)));
 return reduce(W(i)+inv(W(5-i)))
}
const words=[br(e,z),br(e,t),ratio(1),ratio(2)].map(cyclic);
console.log(words.map(w=>w.length));writeFileSync('mid.txt',words.join('\n')+'\n');
