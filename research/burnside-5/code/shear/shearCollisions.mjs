// codex-8e3d, #150. Exact row search under I alone. See SHEARV.md.
import assert from 'node:assert/strict';
import {cm,cj,inv,show,parse,reduce,shift,pow,relators} from './shearRows.mjs';
// codex-8e3d, #156. Use the same search with the m-row and the two
// evaluation maps of PROJECTION.md when --growth is given.
const growth=process.argv[2]==='--growth';
const a=[0],left=parse('ADAedb');
const rels=growth ? relators([show([...cm(a,[2,2]),...inv(cm([6,6],[5]))])])
                  : relators([show(reduce(cm(left,a),true))]);
assert.equal(rels.length,282);
assert(rels.every(w=>w.length>=5&&w.length<=15));

// Index all cyclic starts in both directions. The prefix length
// guarantees the maximum charge before any free cancellation.
function index(cap){
  const rules=Array.from({length:9},()=>new Map());
  for(const z of rels)for(const y of [z,inv(z)])for(let t=0;t<z.length;t++){
    const v=y.slice(t).concat(y.slice(0,t)),l=Math.ceil((v.length-cap)/2);
    const k=show(v.slice(0,l));
    if(!rules[l].has(k))rules[l].set(k,[]);
    rules[l].get(k).push(show(v));
  }
  return rules;
}
function moves(a,rules,room,add){
  const w=a+a;
  for(let j=1;j<=Math.min(a.length,8);j++)for(let i=0;i<a.length;i++){
    const z=rules[j].get(w.slice(i,i+j));
    if(!z)continue;
    for(const v of z){
      let h=j;
      while(h<Math.min(v.length,a.length)&&w[i+h]===v[h])h++;
      const price=Math.max(0,v.length-2*h);
      if(price>room)continue;
      add(show(reduce([...inv(parse(v.slice(h))),...parse(w.slice(i+h,i+a.length))],true)),price);
    }
  }
}
const greedyRules=index(0);
function shorten(w){
  for(;;){
    let best=w;
    moves(w,greedyRules,0,next=>{if(next.length<best.length)best=next});
    if(best===w)return w;
    w=best;
  }
}
const expanded=index(4);
function search(s){
  const q=Array.from({length:5},()=>new Set());
  let best=s;
  function put(a,cost){
    let h=a+a,b=a;
    for(let i=1;i<a.length;i++){
      const k=h.slice(i,i+a.length);
      if(k<b)b=k;
    }
    q[cost].add(b);
    if(b.length<best.length)best=b;
  }
  put(s,0);
  for(let c=0;c<=4;c++)for(const a of q[c])
    moves(a,expanded,4-c,(v,price)=>put(v,c+price));
  return [best.length,best,q.map(x=>x.size)];
}

function projected(){
  const b=[2],c=[4],d=[6];
  let count=0, shortest=Infinity;
  const lift=i=>[0,1,2,-2,-1][(i%5+5)%5];
  const probe=(r,t,j)=>reduce([
    ...cj(pow(d,r),pow(c,lift(-j))),...pow(b,lift(t*r)),...inv(cj(pow(a,r),pow(b,lift(j))))
  ]);
  for(const r of [1,2,-2,-1])for(const t of [0,-1])
  for(let j=0;j<5;j++)for(let k=j+1;k<5;k++)if(lift(j+k-1-t*r)===0){
   const target=show(reduce([...probe(r,t,k),...inv(probe(r,t,j))],true));
   const [n,best,sizes]=search(target);
   assert(n>0);
   count++;
   shortest=Math.min(shortest,n);
   console.log(r,t,j,k,target,n,best,sizes);
  }
  assert.equal(count,16);
  assert.equal(shortest,7);
}
if(growth)projected();else original();

function original(){
  const lifts=[0,1,2,-2,-1];
  let targets=[];
  const inside=(d,i,r,s,u)=>{
   const k=[...pow(a,lifts[r]),...pow(left,lifts[s])],p=pow(left,lifts[(u-s+5)%5]);
   const x=pow(shift(a,4*d),i),y=pow(shift(a,2*d),-i);
   return reduce([...cm(x,inv(p)),...inv(cj(cm(y,shift(p,d)),[...shift(k,d),...k]))],true)
  }
  for(let d=1;d<=4;d++)for(let i of [1,2,-1,-2])for(let r=0;r<5;r++)for(let s=0;s<5;s++)for(let u=s+1;u<5;u++){
    const w=inside(d,i,r,s,u);
    targets.push([w.length,[d,i,r,s,u],show(w)]);
  }
  targets.sort((a,b)=>a[0]-b[0]);
  assert.equal(targets.length,800);
  const short=targets.map(([,id,w])=>{
    const v=shorten(w);
    return [v.length,id,v];
  }).sort((a,b)=>a[0]-b[0]);
  assert.equal(short[0][0],18);
  const candidates=short.filter(x=>x[0]===18);
  assert.equal(candidates.length,4);
  for(const [,id,w] of candidates){
    const [length,best,sizes]=search(w);
    const a=id[0]===1||id[0]===4;
    assert.equal(length,a?14:18);
    assert.deepEqual(sizes,a?[10,112,668,3519,18008]:[1,16,119,644,3351]);
    console.log(id,w,best,sizes);
  }
}
