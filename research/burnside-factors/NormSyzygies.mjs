// research/burnside-factors/NormSyzygies.mjs
// Exact F5 controls for the norm-syzygy marker theorem.
import assert from 'node:assert/strict';

const p = 5, mod = x => ((x % p) + p) % p;
const z = n => new Uint8Array(n);
const unit = (n, i) => { const v = z(n); v[i] = 1; return v; };
const axpy = (v, w, a) => { for (let i=0;i<v.length;i++) v[i] = mod(v[i]+a*w[i]); };
const equal = (u,v) => u.every((a,i)=>a===v[i]);
const inv = a => [0,1,3,2,4][a];
const first = v => v.findIndex(a=>a!==0);
const translate = (v, perm) => {const w=z(v.length);v.forEach((a,i)=>w[perm[i]]=a);return w;};
const delta = (v,perm) => {const w=translate(v,perm);axpy(w,v,-1);return w;};

function eliminate(cols, rows, track=false) {
  const basis = new Map(), kernel=[];
  for (let i=0;i<cols.length;i++) {
    const v=cols[i].slice(), e=track?unit(cols.length,i):null;
    for (;;) {
      const j=first(v);
      if (j<0) { if(track)kernel.push(e); break; }
      const u=basis.get(j);
      if(u){const c=v[j];axpy(v,u.v,-c);if(track)axpy(e,u.e,-c);continue;}
      const c=inv(v[j]);
      for(let k=0;k<v.length;k++)v[k]=mod(v[k]*c);
      if(track)for(let k=0;k<e.length;k++)e[k]=mod(e[k]*c);
      basis.set(j,{v,e});break;
    }
  }
  function solve(rhs){
    assert(track);
    const v=rhs.slice(), out=z(cols.length);
    for(;;){
      const j=first(v);if(j<0)return out;
      const u=basis.get(j);if(!u)return null;
      const c=v[j];axpy(v,u.v,-c);axpy(out,u.e,c);
    }
  }
  return {rank:basis.size,kernel,solve};
}
function orbits(perm){
  const seen=new Set(),out=[];
  for(let i=0;i<perm.length;i++)if(!seen.has(i)){
    const o=[];let j=i;
    do{o.push(j);seen.add(j);j=perm[j];}while(j!==i);
    assert([1,5].includes(o.length));out.push(o);
  }
  return out;
}

function control(nonabelian){
  const G=[];
  for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<(nonabelian?5:1);c++)G.push([a,b,c]);
  const key=g=>g.join(','), ids=new Map(G.map((g,i)=>[key(g),i]));
  const mul=(g,h)=>[mod(g[0]+h[0]),mod(g[1]+h[1]),nonabelian?mod(g[2]+h[2]+g[0]*h[1]):0];
  const x=[1,0,0],y=[0,1,0],one=[0,0,0], id=g=>ids.get(key(g));
  const pow=(g,n)=>{let r=one;for(let i=0;i<n;i++)r=mul(r,g);return r;};
  const left=G.map(g=>id(mul(y,g))), right=(i,g)=>id(mul(G[i],g));
  const vPerm=left.slice(), vCosets=[], edges=[], adj=[];
  function cosets(t){
    const map=Array(G.length).fill(-1), reps=[];
    for(let i=0;i<G.length;i++)if(map[i]<0){
      const j=reps.length;reps.push(i);
      for(let n=0;n<5;n++)map[right(i,pow(t,n))]=j;
    }
    return {map,reps};
  }
  for(const t of [x,y]){
    const {map,reps}=cosets(t),off=vPerm.length;
    for(const i of reps)vPerm.push(off+map[left[i]]);
    vCosets.push(map.map(j=>off+j));
  }
  for(let i=0;i<vPerm.length;i++)adj.push([]);
  for(let g=0;g<G.length;g++)for(let c=0;c<2;c++){
    const i=edges.length, v=vCosets[c][g];
    edges.push([g,v]);adj[g].push([v,i,1]);adj[v].push([g,i,-1]);
  }
  const ePerm=edges.map(([g],i)=>2*left[g]+i%2);
  const base=vCosets[1][0],paths=Array(vPerm.length).fill(null),tree=new Set(),q=[base];
  paths[base]=z(edges.length);
  for(let j=0;j<q.length;j++)for(const [v,i,s] of adj[q[j]])if(paths[v]===null){
    paths[v]=paths[q[j]].slice();paths[v][i]=mod(paths[v][i]+s);tree.add(i);q.push(v);
  }
  assert.equal(q.length,vPerm.length);
  const boundary=c=>{const out=z(vPerm.length);c.forEach((a,i)=>{const [u,v]=edges[i];out[u]=mod(out[u]-a);out[v]=mod(out[v]+a);});return out;};
  const C2=[],fPerm=[],fundamental=new Map();
  // Attach all five translates of every fundamental graph cycle. This
  // is a test control, NOT a presentation by ordinary fifth powers only.
  edges.forEach(([u,v],i)=>{
    if(tree.has(i))return;
    const c=paths[u].slice();c[i]=mod(c[i]+1);axpy(c,paths[v],-1);
    assert.equal(first(boundary(c)),-1);
    const off=C2.length;fundamental.set(i,off);
    let d=c;for(let j=0;j<5;j++){C2.push(d);fPerm.push(off+(j+1)%5);d=translate(d,ePerm);}
    assert(equal(d,c));
  });
  // Add actual fifth-power polygons, with both fixed and free y-orbits
  // of cells. Root x y^2 x^-1 y^-1 has image conjugate to y.
  const word=[[0,1],[1,2],[0,4],[1,4]];
  let t=one;
  for(const [color,e] of word)t=mul(t,pow([x,y][color],e));
  assert.notEqual(id(t),0);assert.equal(id(pow(t,5)),0);
  const {map,reps}=cosets(t),off=C2.length;
  for(const h of reps){
    const c=z(edges.length);let g=h;
    for(let j=0;j<5;j++)for(const [color,e] of word){
      const k=right(g,pow([x,y][color],e));
      c[2*g+color]=mod(c[2*g+color]+1);
      c[2*k+color]=mod(c[2*k+color]-1);g=k;
    }
    assert.equal(g,h);C2.push(c);fPerm.push(off+map[left[h]]);
  }
  for(let j=0;j<C2.length;j++){
    assert.equal(first(boundary(C2[j])),-1);
    assert(equal(translate(C2[j],ePerm),C2[fPerm[j]]));
  }
  const fo=orbits(fPerm),free=fo.filter(o=>o.length===5);
  const fixedV=orbits(vPerm).filter(o=>o.length===1).map(o=>o[0]);
  assert(fixedV.includes(base));
  const NCoords=v=>Uint8Array.from(free,o=>o.reduce((s,j)=>mod(s+v[j]),0));
  const NBoundary=free.map(o=>{const c=z(edges.length);for(const j of o)axpy(c,C2[j],1);return c;});
  const e=eliminate(C2,edges.length,true);
  assert.equal(e.rank,edges.length-vPerm.length+1);
  // ker(d2) has exact kernel basis; norm image is represented by its
  // coefficients on one cell in each free orbit.
  const norms=e.kernel.map(NCoords), den=eliminate(norms,free.length).rank;
  const numerator=free.length-eliminate(NBoundary,edges.length).rank;
  // Invert delta orbit by orbit, choosing the first coordinate zero.
  // Its ambiguity is exactly a norm on the free edge module.
  const recover = rhs => {
    const c=z(edges.length);
    for(const o of orbits(ePerm)){
      assert.equal(o.length,5);
      for(let j=1;j<5;j++)c[o[j]]=mod(c[o[j-1]]-rhs[o[j]]);
    }
    assert(equal(delta(c,ePerm),rhs));return boundary(c);
  };
  const combine=coeff=>{const c=z(edges.length);coeff.forEach((a,i)=>axpy(c,C2[i],a));return c;};
  const fixedPoly=fo.filter(o=>o.length===1);
  const nonzeroFixedPolygons=fixedPoly.filter(o=>first(C2[o[0]])>=0).length;
  for(const [j] of fixedPoly)assert(fixedV.every(v=>recover(C2[j])[v]===0));

  // Also lift the markers over Z. The chosen graph fundamental cycles
  // have signed coefficients -1,0,1. An integral cycle has its unique
  // coefficients on the nontree edges. No integer rank heuristic.
  const signed=v=>Array.from(v,a=>a===4?-1:a);
  const markers=[];
  for(const v of fixedV)if(v!==base){
    const dc=delta(paths[v],ePerm);
    const fill=e.solve(dc);assert(fill);
    const recovered=recover(combine(fill));
    for(const w of fixedV)assert.equal(recovered[w],mod(Number(w===v)-Number(w===base)));
    const pathZ=signed(paths[v]),dcZ=Array(edges.length).fill(0);
    for(let i=0;i<edges.length;i++){dcZ[ePerm[i]]+=pathZ[i];dcZ[i]-=pathZ[i];}
    const qZ=Array(C2.length).fill(0),reconstructed=Array(edges.length).fill(0);
    for(const [i,j] of fundamental){
      qZ[j]=dcZ[i];const c=signed(C2[j]);
      for(let k=0;k<c.length;k++)reconstructed[k]+=qZ[j]*c[k];
    }
    assert.deepEqual(reconstructed,dcZ);
    const fillZ=Uint8Array.from(qZ,mod), normZ=NCoords(fillZ);
    const n=NCoords(fill), check=z(edges.length);
    n.forEach((a,j)=>axpy(check,NBoundary[j],a));assert.equal(first(check),-1);
    const difference=normZ.slice();axpy(difference,n,-1);
    // Difference of two fillings is a syzygy, hence the norm classes agree.
    assert.equal(eliminate([...norms,difference],free.length).rank,den);
    markers.push(n);
  }
  assert.equal(numerator-den,fixedV.length-1);
  assert.equal(eliminate([...norms,...markers],free.length).rank,numerator);
  assert.equal(eliminate([...norms,...markers],free.length).rank-den,markers.length);
  assert(fixedPoly.length>0);
  console.log(JSON.stringify({group:nonabelian?'UT3(F5)':'C5^2',vertices:vPerm.length,edges:edges.length,
    polygonCells:C2.length,fixedPolygons:fixedPoly.length,nonzeroFixedPolygons,freePolygonOrbits:free.length,
    graphFixedVertices:fixedV.length,rankD2:e.rank,dimZ:e.kernel.length,
    normCycleNumerator:numerator,normSyzygyDenominator:den,ghostDimension:numerator-den,
    independentMarkerLifts:markers.length}));
}
control(false);control(true);
