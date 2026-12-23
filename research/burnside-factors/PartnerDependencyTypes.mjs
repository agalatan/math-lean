// research/burnside-factors/PartnerDependencyTypes.mjs
// codex-2127, #663. Exact C5*C5 replays on the dependency output.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const color = s => s >> 3;
const exp = s => s & 7;
const syll = (c,e) => c*8 + e;
const red = (...words) => {
  const r=[];
  for(const w of words) for(const t of w){
    let e=exp(t), c=color(t);
    if(!e) continue;
    if(r.length && color(r.at(-1))===c)e=(e+exp(r.pop()))%5;
    if(e)r.push(syll(c,e));
  }
  return r;
};
const inv=w=>w.toReversed().map(t=>syll(color(t),5-exp(t)));
const pow=(w,n)=>n<0?pow(inv(w),-n):red(...Array.from({length:n},()=>w));
const conj=(g,w)=>red(g,w,inv(g));
const eq=(a,b)=>a.length===b.length && a.every((t,i)=>t===b[i]);
const parse=s=>{
  assert(/^(?:[xy][1-4])+$/.test(s));
  const w=[...s.matchAll(/([xy])([1-4])/g)].map(([,c,e])=>syll(c==='y'?1:0,+e));
  assert(eq(red(w),w));
  return w;
};
const show=w=>w.map(t=>(color(t)?'y':'x')+exp(t)).join('');
const y=[syll(1,1)];
const cyclic=w=>{
  let core=w.slice(), tail=[];
  while(core.length>1 && color(core[0])===color(core.at(-1))){
    const a=core.shift();
    tail=red(tail,[a]);
    core=red(core,[a]);
  }
  assert(eq(conj(tail,core),w));
  return {core,tail};
};
const fifthRoot=w=>{
  if(!w.length)return [];
  const {core,tail}=cyclic(w);
  if(core.length<2 || core.length%5)return null;
  const p=core.slice(0,core.length/5);
  if(!eq(pow(p,5),core))return null;
  const r=conj(tail,p);
  assert(eq(pow(r,5),w));
  return r;
};
const conjugators=(w,v)=>{
  const a=cyclic(w), b=cyclic(v), result=[];
  if(a.core.length!==b.core.length)return result;
  for(let i=0;i<a.core.length;++i){
    const pre=a.core.slice(0,i);
    if(eq(red(inv(pre),a.core,pre),b.core)){
      const g=red(b.tail,inv(pre),inv(a.tail));
      assert(eq(conj(g,w),v));result.push(g);
    }
  }
  return result;
};
const perms=a=>a.length===0?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(w=>[v,...w]));
const triangle=terms=>{
  for(const [a,b,c] of perms(terms)){
    if(red(a,b,c).length)continue;
    const x=red(inv(a),b), root=fifthRoot(x);
    if(root===null)continue;
    const X=[],Y=[];
    for(let i=1;i<=5;++i){
      X.push(conj(pow(a,i),x));Y.push(conj(pow(a,2*i),x));
      const j=2*i%5||5, k=(2*i-j)/5;
      assert(eq(Y.at(-1),conj(pow(a,5*k),conj(pow(a,j),x))));
    }
    const A=pow(a,5);
    assert(eq(pow(b,5),red(...X,A)));
    assert(eq(pow(inv(c),5),red(...Y,A,A)));
    return {a,b,c,x,root,A,X,Y};
  }
  return null;
};
const torsionPair=terms=>{
  for(const [a,back] of perms(terms)){
    const b=inv(back), s=red(a,inv(b));
    if(!s.length || cyclic(s).core.length!==1)continue;
    assert(eq(pow(s,5),[]));
    for(let k=2;k<5;++k){
      const v=red(pow(s,-k),a);
      const root=fifthRoot(v);
      if(root===null)continue;
      assert(eq(a,red(pow(s,k),v)) && eq(b,red(pow(s,k-1),v)));
      const X=Array.from({length:5},(_,i)=>conj(pow(s,i),v));
      for(const [w,j] of [[a,k],[b,k-1]]){
        assert(eq(pow(w,5),red(...Array.from({length:5},(_,i)=>X[(i+1)*j%5]))));
      }
      return {a,b,s,v,root,X};
    }
  }
  return null;
};
const exponent=(w,c)=>w.reduce((s,t)=>(s+(color(t)===c?exp(t):0))%5,0);
const yexp=w=>exponent(w,1);
const normalizedRoot=w=>w.length && color(w[0])===1?red(w.slice(1),[w[0]]):w;
const shortFifth=(w,n)=>{
  const r=fifthRoot(w);
  return r!==null && normalizedRoot(r).length<=n;
};
// A control against extending the homogeneous relation claim to the
// complete list instead of the accepted list.
const mod=n=>(n%5+5)%5;
const x=[syll(0,1)];
const t=red(x,y);
const W=red(x,pow(t,5));
const U=Array.from({length:5},(_,i)=>conj(pow(x,i+1),t));
assert(W.length===10 && U.every(w=>w.length<=3));
assert(eq(pow(W,5),red(...U.map(w=>pow(w,5)))));
const ut3=w=>{
  let a=0,b=0,c=0;
  for(const s of w){
    const e=exp(s);
    if(color(s)){c=mod(c+a*e);b=mod(b+e);}else a=mod(a+e);
  }
  return [a,b,c];
};
const cyclicLabel=w=>Array.from({length:4},(_,i)=>ut3(pow(w,i+1)).join(',')).sort().join(';');
assert(new Set([W,...U].map(cyclicLabel)).size===6);
// x-incidence chains in the quotient by the abelianization kernel.
// All five right-hand powers have nonzero chains there, modulo five.
const abelianChain=w=>{
  const z=Array(25).fill(0);let a=0,b=0;
  for(const s of w){
    const e=exp(s);
    if(color(s))b=mod(b+e);
    else {z[5*a+b]++;a=mod(a+e);z[5*a+b]--;}
  }
  assert(a===0 && b===0);
  return z.map(mod);
};
const controlChains=U.map(w=>abelianChain(pow(w,5)));
assert(controlChains.every(z=>z.some(c=>c!==0)));
assert(eq(abelianChain(pow(W,5)),Array.from({length:25},(_,i)=>mod(controlChains.reduce((s,z)=>s+z[i],0)))));
console.log('complete-list control: six distinct cyclic labels, all five right-hand classes nonzero');
const lines=fs.readFileSync(process.argv[2]??0,'utf8').split('\n').filter(l=>l.startsWith('dependency '));
// The relation matrix itself, in the original accepted-root coordinates,
// can be eliminated by private signed-monomial variables. First remove
// new-only pairs, then mixed pairs/triangles, then old-only relations.
const supports=lines.map(l=>l.split(' ').slice(1).map(tok=>tok.split(':')[0]));
const old=supports.filter(ws=>ws.every(w=>w.length<=20));
const mixed=supports.filter(ws=>ws.some(w=>w.length<=20) && ws.some(w=>w.length===22));
const recent=supports.filter(ws=>ws.every(w=>w.length===22));
assert(old.length===152 && mixed.length===265 && recent.length===5);
assert(old.filter(ws=>ws.length===2).length===24);
assert(mixed.filter(ws=>ws.length===2).length===78);
assert(recent.every(ws=>ws.length===2));
const remaining=new Set(supports), pivots=new Set();
for(const [rows,minLength] of [[recent,22],[mixed,22],[old,0]]){
  for(const ws of rows){
    const choices=ws.filter(w=>w.length>=minLength && [...remaining].filter(row=>row.includes(w)).length===1);
    assert(choices.length);
    // Prefer a longest pivot, and resolve ties in the original order.
    const pivot=choices.sort((a,b)=>b.length-a.length)[0];
    assert(!pivots.has(pivot));
    pivots.add(pivot);
    remaining.delete(ws);
  }
}
assert(remaining.size===0 && pivots.size===422 && [...pivots].filter(w=>w.length===22).length===270);
if(process.argv[5])fs.writeFileSync(process.argv[5],[...pivots].join('\n')+'\n');
console.log('triangular root-coordinate pivots: old=152 new=270; old-only=152 mixed=265 new-only=5');
const counts={};
const inc=k=>counts[k]=(counts[k]??0)+1;
const queries=new Map(), primitiveQueries=new Map();
const radius=Number(process.argv[4]??11);
assert(lines.length===422 && (radius===10 || radius===11));
const query=(label,w,primitive=false)=>{
  assert(yexp(w)===0 && exponent(w,0)===0);
  if(primitive && w.length && !primitiveQueries.has(show(w)))primitiveQueries.set(show(w),label);
  if(!w.length || shortFifth(w,radius)){inc('short fifth membership');return;}
  if(!queries.has(show(w)))queries.set(show(w),label);
};
for(const [id,line] of lines.entries()){
  const terms=[];
  for(const tok of line.split(' ').slice(1)){
    const [w,coeff]=tok.split(':');
    assert(/^(?:-?1|0)(?:,(?:-?1|0)){4}$/.test(coeff));
    const a=coeff.split(',').map(Number);
    assert(a.reduce((s,c)=>s+Math.abs(c),0)===1);
    a.forEach((a,i)=>{
      for(let j=0;j<Math.abs(a);++j)terms.push(conj(pow(y,i),pow(parse(w),Math.sign(a))));
    });
  }
  inc('mass '+terms.length);
  const label='r'+id;
  if(terms.length===2){
    const t=torsionPair(terms);
    if(t){assert(cyclic(t.root).core.length===2);assert(!recent.includes(supports[id]));inc('pair torsion norm');for(const w of t.X)query(label,w,true);continue;}
    const cs=conjugators(terms[0],inv(terms[1]));
    if(cs.length){
      assert(recent.includes(supports[id]));
      // A conjugator can be multiplied on the right by a power of
      // the source root, or by the source root's primitive root.
      const {core,tail}=cyclic(terms[0]);
      const p=Array.from({length:core.length},(_,i)=>core.slice(0,i+1)).find(p=>core.length%p.length===0 && eq(pow(p,core.length/p.length),core));
      const primitive=conj(tail,p);
      assert(eq(pow(primitive,core.length/p.length),terms[0]));
      const candidates=cs.flatMap(g=>Array.from({length:5},(_,i)=>red(g,pow(primitive,i)))).filter(g=>yexp(g)===0 && exponent(g,0)===0);
      assert(candidates.length);
      const g=candidates.sort((a,b)=>a.length-b.length)[0];
      assert(eq(conj(g,terms[0]),inv(terms[1])));
      console.log('conjugate',label,show(g),terms.map(show).join(' '));
      inc('pair conjugate roots');query(label,g,true);continue;
    }
  }
  if(terms.length===3){
    const t=triangle(terms);
    if(t){assert(cyclic(t.root).core.length===2);inc('norm triangle');query(label,t.A);for(const w of t.X)query(label,w,true);continue;}
  }
  throw Error('unclassified '+line);
}
assert(counts['mass 2']===107 && counts['mass 3']===315);
assert(counts['pair torsion norm']===102 && counts['pair conjugate roots']===5 && counts['norm triangle']===315);
assert(queries.size===(radius===11?1054:1336));
console.log('dependency types',counts);
console.log('membership queries',queries.size);
if(process.argv[3])fs.writeFileSync(process.argv[3],[...queries].map(([w,k])=>k+' '+w).join('\n')+'\n');

if(process.argv[6])fs.writeFileSync(process.argv[6],[...primitiveQueries].map(([w,k])=>k+" "+w).join("\n")+"\n");
assert(primitiveQueries.size===1592);
const example=parse('x4y1x1y1x3y4x4y4x4y4x4y4x4y4x1y4x4y4x1');
const h=fifthRoot(example);
assert(eq(h,parse('x4y1x1y1x3y4x1y4x4y4x1')) && cyclic(h).core.length===2);
assert(primitiveQueries.has(show(example)));
console.log("primitive auxiliary queries",primitiveQueries.size);
