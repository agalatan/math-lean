// research/burnside-factors/FixedHalfSearch.mjs
// Exploratory bounded twisted-rotation search. Not asserted to exhaust every proof.
const W="xYxyXYXXyXXYXXyXYxyxY";
const mode=process.argv[4]??'expanded';
if(!['basic','nielsen','expanded'].includes(mode))throw Error('unknown mode');
const mod=k=>(k%5+5)%5;
const color=k=>k>0?1:-1;
const red=(...ws)=>{const o=[];for(const w of ws)for(const k of w){if(!o.length||color(o.at(-1))!==color(k))o.push(k);else{const q=(o.pop()+k)%5;if(q)o.push(q)}}return o};
const wi=w=>w.slice().reverse().map(k=>color(k)*(5-Math.abs(k)));
const si=w=>w.map(k=>color(k)*(5-Math.abs(k)));
const encode=str=>red([...str].map(c=>({x:1,X:4,y:-1,Y:-4})[c]));
const invMod=[0,1,3,2,4];
function trim(w){let a=w.slice();while(a.length>1&&color(a[0])===color(a.at(-1))){let q=red(a.slice(1),si([a[0]]));a=q}return a}
function normalize(w){ // twisted rotations, factor swap, nonzero scalings, reversal
 let a=trim(w);if(a.length<=1)return [];
 let best=null, id=null;
 for(const base of [a,wi(a)])for(let k=0;k<a.length;k++){
  const p=[...base.slice(k),...si(base.slice(0,k))];
  const sign=color(p[0]), s0=invMod[Math.abs(p[0])],s1=invMod[Math.abs(p[1])];
  const q=p.map(v=>sign*color(v)*mod(Math.abs(v)*(color(v)===sign?s0:s1)));
  const key=q.map(t=>String.fromCharCode(65+t+4)).join('');
  if(id===null||key<id){best=q;id=key}
 }
 return best;
}
const key=w=>w.map(t=>String.fromCharCode(65+t+4)).join('');
function* moves(w,cap){
 // Palindromic changes of free Burnside marks; each has an explicit inverse.
 if(mode!=='basic')for(const c of [1,-1])for(let i=1;i<=4;i++)for(const type of [0,1]){
  const other=-c*i,img=type?[c,other,c]:[other,c,other];
  const a=trim(red(...w.map(t=>color(t)===c?red(...Array(Math.abs(t)>2?5-Math.abs(t):Math.abs(t)).fill(Math.abs(t)>2?wi(img):img)):[t])));
  if(a.length<=cap)yield{a,type,c,i};
 }

 const n=w.length,slack=cap-n;
 for(let i=0;i<n;i++){
  const p=[...w.slice(i),...si(w.slice(0,i))], c=color(p[0]);
  if(mode==='expanded')for(const z of [1,-1])for(let f=1;f<=4;f++)for(let g=1;g<=4;g++){
   const r=[z*f,-z*g],rel=[...r,...r,...r,...r,...r],a=trim(red(wi(rel),p));
   if(a.length<=cap)yield{a,i,r,f,rem:0};
  }
  for(let l=2;l<=n&&5*l<=2*n+Math.max(0,slack)+2;l+=2)for(let f=1;f<=4;f++)for(const e of mode==='expanded'?[1,2,3,4]:[Math.abs(p[l-1])]){
   const r=[c*f,...p.slice(1,l-1),-c*e],rem=mod(Math.abs(p[0])-f);
   if(r.length!==l)continue;
   const rel=[...r,...r,...r,...r,...r],u=[...(rem?[c*rem]:[]),...wi(rel),c*f,...p.slice(1)];
   const a=trim(red(u));
   if(a.length<=cap)yield{a,i,r,f,rem};
  }
 }
}
const cap=Number(process.argv[2]??26),limit=Number(process.argv[3]??100000);
const seed=normalize(encode(W)),seen=new Map([[key(seed),{w:seed,parent:null}]]);let frontier=[seed],depth=0,short=seed.length,small=seed;
while(frontier.length&&seen.size<limit){
 let next=[];
 for(const w of frontier){
  for(const move of moves(w,cap)){
   const a=normalize(move.a),k=key(a);if(seen.has(k))continue;
   seen.set(k,{w:a,parent:key(w),move});next.push(a);
   if(a.length<short){short=a.length;small=a;console.log(JSON.stringify({improved:short,depth:depth+1,word:a,seen:seen.size}));}
   if(!a.length){console.log("FOUND");let t=k;while(t!==null){let q=seen.get(t);console.log(JSON.stringify(q));t=q.parent}process.exit(0)}
   if(seen.size>=limit)break;
  }
  if(seen.size>=limit)break;
 }
 ++depth;console.log(JSON.stringify({cap,depth,seen:seen.size,frontier:next.length,short}));frontier=next;
}
console.log(JSON.stringify({cap,complete:!frontier.length,total:seen.size,short,small}));
