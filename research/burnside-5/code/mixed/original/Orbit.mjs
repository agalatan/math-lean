// Burnside-Mixed/Orbit.mjs
// Install alongside Pair.mjs and HWW.json from the Collision packet.
import {mul,power,inv,bracket} from './Pair.mjs';
import assert from 'node:assert/strict';
const x=[1], y=[2], p=bracket(y,x), q=bracket(p,x), r=bracket(q,x);
const conj=(v,g)=>mul(inv(g),v,g);
const invert=s=>[...s].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('');
const pw=(s,k)=>(k<3?s.repeat(k):invert(s).repeat(5-k));
const xshift=(s,k)=>pw('X',k)+s+pw('x',k);
const comm=(a,b)=>invert(a)+invert(b)+a+b;
const P=comm('y','x'),Q=comm(P,'x'),R=comm(Q,'x');
function cyclic(s) {
  const stack=[];
  function append(c){
    const i=c.toLowerCase(), e=i===c?1:4;
    if(stack.at(-1)?.[0]!==i)stack.push([i,e]);
    else if(!(stack.at(-1)[1]=(stack.at(-1)[1]+e)%5))stack.pop();
  }
  for(const c of s)append(c);
  while(stack.length>1&&stack[0][0]===stack.at(-1)[0][0]){
    const [i,e]=stack.shift();for(let j=0;j<e;j++)append(i);
  }
  return stack.map(([i,e])=>pw(i,e)).join('');
}
function run(label,base,marker,ix,baseText,markerText,step=1){
  const first=conj(base,power(x,ix)), second=conj(first,power(x,step));
  const ele=[first,second].flatMap(a=>Array.from({length:5},(_,i)=>power(a,i)));
  const texts=[ix,(ix+step)%5].flatMap(k=>Array.from({length:5},(_,j)=>pw(xshift(baseText,k),j)));
  const markers=Array.from({length:5},(_,k)=>'Y'+xshift(markerText,k)+'y');
  const seen=new Map(), answers=new Set();
  let count=0,pairs=0,best={len:Infinity};
  function visit(u,k,name,side){
    const key=u.join(',');count++;
    if(!seen.has(key))seen.set(key,[]);
    const rows=seen.get(key);
    for(const old of rows){
      pairs++;
      let w=old.concat(name.slice().reverse().map(i=> i<5?5-i:15-i)),t=[];
      for(const i of w){
        if(!t.length||Math.floor(i/5)!==Math.floor(t.at(-1)/5)) t.push(i);
        else{const e=(i+t.pop())%5;if(e)t.push(i-i%5+e)}
      }
      assert(t.length>0&&t.length<=8);
      const code=t.join('');
      if(answers.has(code))continue;
      answers.add(code);
      const word=t.map(i=>texts[i]).join('');
      for(let j=0;j<5;j++){
         const eq=cyclic(comm(word,markers[j]));
         if(eq.length<best.len)best={len:eq.length,w:code,j,eq};
      }
    }
    rows.push(name);
    if(k) for(let j=0;j<=1;j++) if(j!==side) for(let i=1;i<=4;i++){
      const n=5*j+i;
      visit(conj(u,ele[n]),k-1,name.concat(n),j);
    }
  }
  visit(conj(marker,y),4,[],-1);
  assert.equal(count,681);
  console.log({label,ix,step,images:seen.size,pairs,unique:answers.size,best});
}
run('p',p,p,0,P,P);
run('q',q,q,2,Q,Q);
