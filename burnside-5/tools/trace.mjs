// burnside-5/tools/trace.mjs
// node tools/trace.mjs <case> writes a candidate to stdout. --check checks all seven.
import {readFileSync} from "node:fs"
import {createHash} from "node:crypto"
// Todd-Coxeter enumeration with proof recording. The verifier need not trust
// the order of scans, enumeration heuristics, or the absence of further folds.
import assert from "node:assert/strict";
const opp=c=>String.fromCharCode(c.charCodeAt(0)^32);
const inv=w=>[...w].reverse().map(opp).join("");
const cyc=w=>{while(w && w[0]===opp(w.at(-1))) w=w.slice(1,-1);return w};
const reduce=w=>{
  const st=[];
  for(const c of w) { if(st.at(-1)===opp(c)) st.pop(); else st.push(c); }
  return st.join("");
};
const reduce5=w=>{
  const st=[];
  for(const c of w) {
    const t=c.toLowerCase(), v=c===t?1:4, top=st.at(-1);
    if(top && top[0]===t) { top[1]=(top[1]+v)%5; if(!top[1]) st.pop(); }
    else st.push([t,v]);
  }
  return st.map(([t,m])=>(m>2?opp(t):t).repeat(Math.min(m,5-m))).join("");
};
function local() {
  const comm=(u,v)=>reduce5(inv(u)+inv(v)+u+v);
  const pair=n=>{
    const x="a".repeat(n), c=reduce5(inv(x)+"ac".repeat(n));
    const D=reduce5(inv(x)+c+x), T=comm(c,D), q=reduce5(c+D);
    return {T,q,rel:cyc(comm(T,q))};
  };
  const {T,q}=pair(1), targets=[];
  const shift=i=>reduce5("A".repeat(i)+"c"+"a".repeat(i));
  for(let i=0;i<5;i++) for(let j=0;j<5;j++) targets.push(comm(comm("c",shift(i)),shift(j)));
  return {alphabet:"aAcC",base:[pair(1).rel,pair(2).rel],subgroup:[q,T],targets,powerLength:3};
}
function square(name) {
  const comm=(u,v)=>reduce(inv(u)+inv(v)+u+v), conj=(u,v)=>reduce(inv(v)+u+v);
  const pair=(u,v)=>[comm(comm(u,v),u),comm(comm(u,v),v)];
  const a="a",b="b",d="c",e="d", v={b,d,e}[name], rel=[];
  assert(v);
  for(const tri of [[a,b,d],[a,b,e],[a,d,e],[conj(b,a),d,e]]) {
    for(const u of tri) for(const t of tri) if(u!==t) {
      rel.push(...pair(u,t),...pair(conj(u,t),tri.find(z=>z!==u&&z!==t)));
    }
  }
  rel.push(...pair(b+a,e+d),...pair(a+d,b+conj(e,inv(a))));
  const subgroup=[a,v];
  for(const u of [a,v]) for(const w of [b,d,e]) if(w!==v) subgroup.push(comm(u,w));
  return {alphabet:"aAbBcCdD",base:rel.map(cyc),subgroup,targets:[],powerLength:2};
}
function compute(name,def) {
  const {alphabet,base,subgroup,targets,powerLength}=def, n=alphabet.length;
  const enc=w=>[...w].map(c=>{const i=alphabet.indexOf(c); assert(i>=0); return i;});
  const dec=w=>w.map(c=>alphabet[c]).join("");
  const pool=new Set();
  for(const word of base) for(const s of [word,inv(word)]) {
    for(let i=0;i<s.length;i++) pool.add(s.slice(i)+s.slice(0,i));
  }
  function powers(s) {
    if(s && s[0]!==opp(s.at(-1))) pool.add(s.repeat(5));
    if(s.length<powerLength) for(const c of alphabet) if(!s || opp(c)!==s.at(-1)) powers(s+c);
  }
  powers("");
  const indexed=Array.from(alphabet,()=>[]);
  for(const s of [...pool].sort()) {const v=enc(s); indexed[v[0]].push(v);}
  const paths=[],reps=[""],parent=[0],eq=[],proofs=[],notes=new Map(),todos=[],folds=[];
  const relid=s=>{assert(pool.has(s)); if(!notes.has(s)) notes.set(s,notes.size); return notes.get(s);};
  function proof(a,l,b,k,refs) {
    const id=proofs.length; proofs.push({a,l,b,k,refs}); return 2*id;
  }
  function vertex(word) {
    const id=paths.length; parent[id]=id; reps[id]=word; paths.push(new Int32Array(n).fill(-1));
    return id;
  }
  vertex("");
  const root=i=>{while(parent[i]!==i)i=parent[i];return i;};
  const tgt=r=>r&1?proofs[r>>1].a:proofs[r>>1].b;
  function link(a,l,b,p) {
    const t=paths[a][l],v=paths[b][l^1];
    if(t>=0) {
      if(tgt(t)!==b) folds.push([tgt(t),b,proof(tgt(t),8,b,1,[p^1,t])]);
    } else if(v>=0) {
      if(tgt(v)!==a) folds.push([tgt(v),a,proof(tgt(v),8,a,1,[p,v])]);
    } else {
      paths[a][l]=p; paths[b][l^1]=p^1; todos.push(a*n+l);
    }
  }
  function fresh(a,l) {
    const b=vertex(reps[a]+alphabet[l]);
    link(a,l,b,proof(a,l,b,0,[]));
    return b;
  }
  function merge() {
    while(folds.length) {
      let [u,v,p]=folds.pop(),a=root(u),b=root(v);
      if(a===b) continue;
      if(u!==a||v!==b) {
        const iu=[],iv=[];
        while(u!==a) {iu.push(eq[u]);u=parent[u];}
        while(v!==b) {iv.push(eq[v]^1);v=parent[v];}
        p=proof(a,8,b,1,[...iv.reverse(),p^1,...iu]);
      }
      if(a>b) {[a,b]=[b,a];p^=1;}
      // p identifies a -> b. eq always points from an old name to its parent.
      parent[b]=a; eq[b]=p^1;
      for(let l=0;l<n;l++) {
        const t=paths[b][l]; if(t<0)continue;
        const x=tgt(t);
        assert.equal(paths[x][l^1],t^1);
        paths[x][l^1]=paths[b][l]=-1;
        const y=root(x),refs=y===x?[t^1,p^1]:[p,t^1,p^1];
        assert(y===x || x===b);
        link(a,l,y,proof(a,l,y,1,refs));
      }
    }
  }
  function scan() {
    const f=[],r=[];
    while(todos.length) {
      const id=todos.pop(), a=Math.floor(id/n), l=id%n;
      if(root(a)!==a)continue;
      for(const w of indexed[l]) {
        if(root(a)!==a || paths[a][l]<0)break;
        let b=a,d=a,i=0,j=w.length;
        f.length=r.length=0;
        while(i<j && paths[b][w[i]]>=0) {
          const t=paths[b][w[i++]]; f.push(t); b=tgt(t);
        }
        while(i<j && paths[d][w[j-1]^1]>=0) {
          const t=paths[d][w[--j]^1];r.push(t^1);d=tgt(t);
        }
        if(i+1===j) {
          const s=dec(w.slice(i).concat(w.slice(0,i)));
          link(b,w[i],d,proof(b,w[i],d,3+relid(s),r.reverse().concat(f)));
        } else if(i===j && b!==d) {
          folds.push([b,d,proof(b,8,d,3+relid(dec(w.slice(i).concat(w.slice(0,i)))),r.reverse().concat(f))]);
        }
        if(folds.length)merge();
      }
    }
  }
  for(const s of subgroup) {
    let a=0;
    const refs=[],w=enc(s);
    for(const [i,l] of w.entries()) {
      if(i+1===w.length) link(a,l,0,proof(a,l,0,2,refs));
      else {
        if(paths[a][l]<0)fresh(a,l);
        const t=paths[a][l]; refs.push(t); a=tgt(t);
      }
    }
    merge();
  }
  function targetPaths() {
    const result=[];
    for(const w of targets) {
      let a=0; const refs=[];
      for(const l of enc(w)) {
        const t=paths[a][l]; if(t<0)return null;
        refs.push(t); a=tgt(t);
      }
      if(a!==0)return null;
      result.push(refs);
    }
    return result;
  }
  for(let a=0; a<paths.length;) {
    scan();
    if(targets.length && a%1000===0 && targetPaths())break;
    if(root(a)!==a) {a++;continue;}
    const l=paths[a].indexOf(-1);
    if(l<0) {a++;continue;}
    fresh(a,l);
  }
  scan();
  const live=[],hits=[],ends=targetPaths();
  assert(ends);
  if(!targets.length) {
    for(let a=0;a<paths.length;a++) if(root(a)===a) {
      live.push(a);
      for(let l=0;l<n;l+=2) {const t=paths[a][l];assert(t>=0&&root(tgt(t))===tgt(t));hits.push(t);}
    }
    assert.equal(live.length,(name==="e"||name==="triple")?125:625);
  }
  // Drop every fact outside of the transitive dependency graph.
  const keep=new Uint8Array(proofs.length), verts=new Set([0,...live]), used=new Set();
  for(const r of [...hits,...ends.flat()]) keep[r>>1]=1;
  for(let i=proofs.length-1;i>=0;i--) if(keep[i]) {
    const {a,b,k,refs}=proofs[i];
    verts.add(a);verts.add(b);
    if(k>=3)used.add(k-3);
    for(const t of refs) {assert((t>>1)<i);keep[t>>1]=1;}
  }
  const compact=list=>new Map(list.map((v,i)=>[v,i]));
  const vmap=compact([...verts].sort((a,b)=>a-b)),rmap=compact([...used].sort((a,b)=>a-b));
  const relators=[...notes.keys()].filter((_,i)=>rmap.has(i));
  const bytes=[];
  const nat=a=>{assert(Number.isSafeInteger(a)&&a>=0);while(a>=32){bytes.push(80+(a&31));a>>>=5;}bytes.push(48+a);};
  const list=xs=>{nat(xs.length);for(const x of xs)nat(x);};
  const words=ws=>{nat(ws.length);for(const w of ws)list(enc(w));};
  words([...vmap.keys()].map(a=>reps[a])); words(relators); words(subgroup);
  const pmap=new Int32Array(proofs.length).fill(-1), ref=r=>2*pmap[r>>1]+(r&1);
  let np=0;nat(keep.reduce((x,y)=>x+y,0));
  const walk=(start,finish,refs)=>{
    let a=start,word="";
    for(const t of refs) {
      assert(pmap[t>>1]>=0);
      assert.equal(tgt(t^1),a);
      const l=proofs[t>>1].l;
      if(l!==8)word+=alphabet[l^(t&1)];
      a=tgt(t);
    }
    assert.equal(a,finish);
    return word;
  };
  for(let i=0;i<proofs.length;i++)if(keep[i]) {
    const {a,l,b,k,refs}=proofs[i],letter=alphabet[l]??"";
    if(k===0) {assert.equal(reps[a]+letter,reps[b]);assert(!refs.length);}
    if(k===1) {const w=letter+walk(b,a,refs);assert(!w||w.length===2&&w[0]===opp(w[1]));}
    if(k===2) {assert.equal(b,0);assert(subgroup.includes(walk(0,a,refs)+letter));}
    if(k>=3)assert.equal(letter+walk(b,a,refs),relators[rmap.get(k-3)]);
    nat(vmap.get(a));nat(l);nat(vmap.get(b));nat(k<3?k:3+rmap.get(k-3));list(refs.map(ref));pmap[i]=np++;
  }
  if(targets.length) {
    nat(ends.length);
    for(const [i,refs] of ends.entries()) {assert.equal(walk(0,0,refs),targets[i]);list(refs.map(ref));}
  } else {
    list(live.map(a=>vmap.get(a)));list(hits.map(ref));
  }
  return Buffer.from(bytes)
}
function twelve(name){
  const axis=name==="axis"?"xxyxYYXXYXyy":"xyxyXyXYXYxY";
  const comm=(a,b)=>reduce(inv(a)+inv(b)+a+b);
  let targets=[comm("x","y")];
  for(let i=0;i<3;i++)targets=targets.flatMap(w=>["x","y"].map(l=>comm(w,l)));
  return {alphabet:"xXyY",base:[axis],subgroup:[],targets,powerLength:4};
}
function triple(){
  return {alphabet:"xXyY",base:[],subgroup:["x","Yxy","YYxyy"],targets:[],powerLength:5}
}
function tripleLiteral(){
  const source=readFileSync(new URL("../Burnside5/Core/Triple.lean",import.meta.url),"utf8")
  const match=source.match(/^private def table := decode false (".*")$/m)
  assert(match,"missing triple certificate literal")
  return Buffer.from(JSON.parse(match[1]))
}
const checksums = {
  "triple": "226ad1ff2c967ddacee7d4a169536692b46deb9c626176a9b1ad087a999cc70d",
  "axis": "9e80d169634fa7f77746147d1d0ddb6aa5179f9f4642d843943557c78ed17074",
  "axis2": "2867cd6e0b91792f8a4cf7fa6fbe3db8a3d2a524e1f628eb4db7a95c5d25e13b",
  "local": "64e62a5b3b136d5de67f72202b5f4b656b2df047f1584b6ec5f7d6260dac2b61",
  "b": "f0f5e0ac3bfce5395d484613d79d1b8da455ddeda251a3c30b6bcc06c639a6ad",
  "d": "f171ba1d8a63dba4de67e171737e4aba4f337b6273dea82ad375bed93effa0c3",
  "e": "0dc0b55de873a3f75a4aebc69d541643d4d3704db97a165bc761ab853c3d2b5f"
}
const arg=process.argv[2]
assert(arg==="--check" || Object.hasOwn(checksums,arg),"expected local, axis, axis2, b, d, e, triple or --check")
for (const name of arg==="--check"?Object.keys(checksums):[arg]){
  const buf=compute(name,name.startsWith("axis")?twelve(name):name==="local"?local():name==="triple"?triple():square(name))
  assert.equal(createHash("sha256").update(buf).digest("hex"),checksums[name])
  if(name==="triple" && arg==="--check")assert(buf.equals(tripleLiteral()),"triple table and trace differ")
  if(arg==="--check")console.log(name,buf.length,"bytes, OK")
  else process.stdout.write(buf)
}
