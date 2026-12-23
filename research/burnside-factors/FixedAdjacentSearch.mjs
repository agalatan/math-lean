// research/burnside-factors/FixedAdjacentSearch.mjs
// Exploratory reflected-index fixedness search in the index-five kernel.
const c=(i,e)=>4*((i%5+5)%5)+(e%5+5)%5;
const ix=a=>Math.floor((a-1)/4),exp=a=>(a-1)%4+1;
function red(...ws){const o=[];for(const w of ws)for(const a of w){if(o.length&&ix(o.at(-1))===ix(a)){const e=(exp(o.pop())+exp(a))%5;if(e)o.push(c(ix(a),e))}else o.push(a)}return o;}
const inv=w=>w.slice().reverse().map(a=>c(ix(a),-exp(a)));
const sig=w=>w.map(a=>c(1-ix(a),exp(a)));
const norm=(r,d)=>red(...Array.from({length:5},(_,k)=>r.map(a=>c(ix(a)+k*d,exp(a)))));
const mu=w=>red(w,inv(sig(w)),w,inv(sig(w)),w);
const k=w=>String.fromCharCode(...w);
const powers=[1,2,3,4];
function trim(w){let i=0,j=w.length;while(i<j&&ix(w[i])===3)i++;while(i<j&&ix(w[j-1])===3)j--;return w.slice(i,j)}
function canon(w){
 w=trim(w);if(!w.length)return w;
 let best=[],bkey=null;
 for(const v of [w,w.slice().reverse()])for(const a of powers)for(const b of powers){
  const q=v.map(u=>c(3+a*(ix(u)-3),b*exp(u))),z=k(q);if(bkey===null||z<bkey){bkey=z;best=q}
 }
 return best;
}
const fixed=w=>k(w)===k(sig(w));
const root1=Array.from({length:20},(_,i)=>[i+1]);
const roots2=root1.flatMap(([a])=>root1.flatMap(([b])=>ix(a)!==ix(b)?[[a,b]]:[]));
const mids=[...new Map([...root1,...roots2].map(r=>[k(mu(r)),mu(r)])).values()].filter(w=>w.length);
const rels=[...root1.flatMap(r=>powers.map(d=>norm(r,d))),...roots2.flatMap(r=>[0,...powers].filter(d=>(ix(r[0])+d)%5!==ix(r[1])).map(d=>norm(r,d)))];
const relSet=[...new Map(rels.map(r=>[k(r),r])).values()].filter(w=>w.length);
const cap=Number(process.argv[2]??12),limit=Number(process.argv[3]??100000);
const seed=canon([c(0,1),c(1,1),c(0,-1),c(1,-2),c(0,-2),c(1,-2),c(0,-1),c(1,1),c(0,1)]);
let seen=new Map([[k(seed),{w:seed,parent:null}]]),frontier=[seed],depth=0,short=seed.length;
function* moves(w){
 // Fixed multipliers on either end. Reversal canonicalization suffices for right, but do both.
 for(const m of mids)if(m.length<=cap+w.length){yield [red(m,w),{mid:m,side:'L'}];yield [red(w,m),{mid:m,side:'R'}];}
 for(let i=0;i<=w.length;i++){
  const p=w.slice(0,i),q=w.slice(i);
  for(const r of relSet)if(r.length<=cap+w.length+2){
   yield[red(p,r,q),{root:r,i}];
   if(i<w.length)for(const f of powers){const x=c(ix(w[i]),f);yield[red(p,[x],r,inv([x]),q),{root:r,i,split:f}];}
  }
 }
}
while(frontier.length&&seen.size<limit){
 let next=[];
 for(const w of frontier){
  for(const [a,move] of moves(w)){
   const t=trim(a);if(t.length>cap)continue;
   const q=canon(t),id=k(q);if(seen.has(id))continue;
   seen.set(id,{w:q,parent:k(w),move});next.push(q);
   if(q.length<short){short=q.length;console.log(JSON.stringify({improved:short,depth:depth+1,word:q,seen:seen.size}))}
   if(fixed(q)){console.log("FOUND");let t=id;while(t!==null){let q=seen.get(t);console.log(JSON.stringify(q));t=q.parent}process.exit(0)}
   if(seen.size>=limit)break;
  }if(seen.size>=limit)break;
 }
 ++depth;console.log(JSON.stringify({cap,depth,seen:seen.size,frontier:next.length,short}));frontier=next;
}
console.log(JSON.stringify({cap,complete:!frontier.length,total:seen.size,short}));
