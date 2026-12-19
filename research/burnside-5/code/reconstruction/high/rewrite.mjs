// high/rewrite.mjs
// Node.js 20+.  All coefficients are in F_5.  No external packages.
import assert from 'node:assert/strict';

// Polynomials modulo x^4 = y^4 = 0. No other words are discarded.
const zeroWord = w => /xxxx|yyyy/.test(w);
function plus(p,w,t) {
  t=((p.get(w)??0)+t)%5;
  if(t) p.set(w,t); else p.delete(w);
}
function axpy(p,q,t=1,l='',r='') {
  for(const [w,c] of q) if(!zeroWord(l+w+r)) plus(p,l+w+r,t*c);
  return p;
}
function mul(p,q) {
  const z=new Map();
  for(const [w,c] of p) axpy(z,q,c,w);
  return z;
}
const E=(x,t)=>new Map([['',1],[x,t],[x+x,3*t*t%5],[x+x+x,t*t*t%5]]);
function projected(x,y) {
  const p=new Map([['',1]]);
  const a=mul(E(x,1),E(y,1)), b=mul(E(y,4),E(x,4));
  for(const q of [a,b,mul(a,a),mul(b,b)]) axpy(p,q);
  const out=Array.from({length:16},()=>new Map());
  for(const [w,c] of p) {
    const i=w.replaceAll('y','').length;
    out[(i%4)*4+(w.length-i)%4].set(w,c);
  }
  return out;
}
const seed=[...projected('x','y'),...projected('y','x')];
function sym(w,j) {
  if(j&1) w=[...w].map(c=>c==='x'?'y':'x').join('');
  if(j&2) w=[...w].reverse().join('');
  return w;
}
function transform(p,j) { return new Map([...p].map(([w,c])=>[sym(w,j),c])); }
function factor(c) {return E(c.toLowerCase(),c===c.toLowerCase()?1:4);}
function inverse(w) {
  return [...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('');
}
function engel(n) {
  let w='x';
  for(let i=0;i<n;++i) w=inverse(w)+'Y'+w+'y';
  return w;
}

// A certificate consists of a list of zero polynomials and a transition table.
// Each new zero polynomial is a scaled sum of earlier relations in contexts,
// optionally starting with a seed or a symmetry of an earlier relation.
// The search below is independent of the verification at the end.
function generate() {
  const runs=w=>(w.match(/x+|y+/g)??[]).length;
  const cmp=(v,w)=>runs(v)-runs(w)||v.length-w.length||(v>w)-(v<w);
  function lead(p) {
    let v;
    for(const w of p.keys()) if(v===undefined||cmp(v,w)<0) v=w;
    return v;
  }
  let rules=[];
  const derived=[], pending=[];
  function match(a,w) {
    const k=w.indexOf(a.u);
    if(k<0) return -1;
    const l=w[k-1]??'', r=w[k+a.u.length]??'', key=l+'+'+r;
    if(!a.ok.has(key)) {
      let ok=true;
      for(const v of a.b.keys()) if(!zeroWord(l+v+r)&&cmp(l+v+r,l+a.u+r)>=0) {
        ok=false; break;
      }
      a.ok.set(key,ok);
    }
    return a.ok.get(key)?k:-1;
  }
  function reduce(p,uses) {
    const q=new Map();
    nextWord: while(p.size) {
      const w=lead(p), t=p.get(w);
      p.delete(w);
      for(const a of rules) {
        const k=match(a,w);
        if(k<0) continue;
        const l=w.slice(0,k), r=w.slice(k+a.u.length);
        uses.push([a.id,t,l,r]);
        axpy(p,a.b,t,l,r);
        continue nextWord;
      }
      q.set(w,t);
    }
    return q;
  }
  function queue(n,a,b,l,r) { (pending[n]??=[]).push([a,b,l,r]); }
  function overlaps(a,b) {
    const u=a.u, w=b.u;
    for(let k=1;k<=Math.min(u.length,w.length);++k) {
      if(!u.endsWith(w.slice(0,k))||(a===b&&k===u.length)) continue;
      const l=u.slice(0,-k), r=w.slice(k);
      if(!zeroWord(u+r)) queue(runs(u+r),a,b,l,r);
    }
  }
  function insert(p,source,uses=[]) {
    const q=reduce(p,uses);
    if(!q.size) return;
    const u=lead(q), scale=[0,4,2,3,1][q.get(u)];
    q.delete(u);
    const b=axpy(new Map(),q,scale);
    const rel=new Map(b);
    rel.set(u,4);
    const a={id:derived.length,u,b,ok:new Map()};
    derived.push({source,uses,scale,rel});
    const old=rules.filter(z=>match(a,z.u)>=0);
    for(const z of old) z.retired=true;
    rules=rules.filter(z=>!z.retired);
    rules.push(a);
    queue(runs(u),a,null,u[0],'');
    queue(runs(u),a,null,'',u.at(-1));
    for(const z of rules) {
      overlaps(a,z);
      if(a!==z) overlaps(z,a);
    }
    for(const z of old) insert(new Map(derived[z.id].rel),{id:z.id,s:0});
    return a;
  }
  function orbit(p,source,uses) {
    const a=insert(p,source,uses);
    if(a) for(let s=1;s<=3;++s) insert(transform(derived[a.id].rel,s),{id:a.id,s});
  }
  const order=seed.map((_,i)=>i).sort((i,j)=>cmp(lead(seed[i]),lead(seed[j])));
  for(const i of order) orbit(new Map(seed[i]),{seed:i});
  let steps=0;
  while(steps<1800) {
    const stack=pending.find(q=>q?.length);
    if(!stack) break;
    const [a,b,l,r]=stack.pop();
    if(a.retired||b?.retired) continue;
    steps++;
    const uses=b?[[a.id,1,'',r],[b.id,4,l,'']]:[[a.id,1,l,r]];
    const p=new Map();
    for(const [id,t,v,w] of uses) axpy(p,derived[id].rel,t,v,w);
    orbit(p,null,uses);
  }
  // Compute just the transitions reachable from the formal unit.
  const table=new Map(), todo=[''];
  for(const w of todo) for(const c of 'xyXY') {
    const uses=[];
    const image=reduce(axpy(new Map(),factor(c),1,w),uses);
    table.set(w+c,{image,uses});
    for(const v of image.keys()) if(!table.has(v+'x')&&!todo.includes(v)) todo.push(v);
  }
  // Remove derivations never used in the final check.
  const live=new Set();
  function visit(id) {
    if(live.has(id)) return;
    live.add(id);
    const {source,uses}=derived[id];
    if(source?.id!==undefined) visit(source.id);
    for(const [i] of uses) visit(i);
  }
  for(const {uses} of table.values()) for(const [i] of uses) visit(i);
  for(let i=0;i<derived.length;++i) if(!live.has(i)) derived[i]=null;
  console.log('Active rewrite rules',rules.length);
  return {derived,table};
}

// Verification uses no ordering, pivot tests, confluence, or dimension claim.
function verify({derived,table}) {
  const proved=new Map();
  let shifted=0;
  function combine(p,uses) {
    for(const [id,t,l,r] of uses) {
      assert(proved.has(id));
      axpy(p,proved.get(id),t,l,r);
      shifted++;
    }
    return p;
  }
  for(let i=0;i<derived.length;++i) {
    if(!derived[i]) continue;
    const {source,uses,scale,rel}=derived[i];
    let p=new Map();
    if(source?.seed!==undefined) p=new Map(seed[source.seed]);
    else if(source) p=transform(proved.get(source.id),source.s);
    const q=axpy(new Map(),combine(p,uses),scale);
    assert.deepEqual(q,rel);
    proved.set(i,q);
  }
  console.log('Verified relations and shifted summands',proved.size,shifted);
  shifted=0;
  for(const [key,{image,uses}] of table) {
    const p=axpy(new Map(),factor(key.at(-1)),1,key.slice(0,-1));
    assert.deepEqual(combine(p,uses),image);
  }
  console.log('Verified transitions and shifted summands',table.size,shifted);
  function apply(v,w) {
    for(const c of w) {
      const z=new Map();
      for(const [m,t] of v) axpy(z,table.get(m+c).image,t);
      v=z;
    }
    return v;
  }
  for(const [i,d] of [[3,3],[4,2],[7,1]]) {
    const w=engel(i);
    let p=new Map([['',1]]);
    for(let j=0;j<d;++j) p=axpy(apply(p,w),p,4);
    assert.equal(p.size,0);
    console.log('(e'+i+' - 1)^'+d+' = 0');
  }
}
verify(generate());
