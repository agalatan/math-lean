// research/burnside-star/disks/QuadraticFive.mjs
// Exact linear systems for degree-five monomial representations of D_j^*.
import { strict as assert } from "node:assert";

const k = [0,1,2,3,4];
const mod = n => ((n%5)+5)%5;
const zero = () => Array(25).fill(0);
const dot = (a,b) => mod(a.reduce((s,x,i) => s+x*b[i],0));
const diff = (a,b) => a.map((x,i) => mod(x-b[i]));
const values = f => k.flatMap(i => k.map(x => mod(f(i,x))));

function eliminate(rows) {
  const basis = new Map();
  for (const raw of rows) {
    const row = raw.map(mod);
    for (let i=0; i<row.length; i++) {
      const c = row[i];
      if (!c) continue;
      if (!basis.has(i)) {
        const inv = mod(c**3);
        basis.set(i, row.map(x => mod(inv*x)));
        break;
      }
      const b = basis.get(i);
      for (let t=i; t<row.length; t++) row[t] = mod(row[t]-c*b[t]);
    }
  }
  return basis;
}

// A signed letter [i,s] denotes h_i^s. Products act from the rightmost letter.
function phase(theta, word, x) {
  const row = zero();
  for (let l=word.length-1; l>=0; l--) {
    const [i,s] = word[l];
    if (s<0) x = mod(x-theta[i]);
    row[5*i+x] += s;
    if (s>0) x = mod(x+theta[i]);
  }
  return row.map(mod);
}

function equations(j,theta) {
  const pentagon = d => k.map(r => [mod(d*r),1]);
  const norm = (a,b) => k.flatMap(r =>
    [[mod(a-j*r),1], [mod(b-j*r),-1], [mod(-j*r),1]]
  );
  const ref = phase(theta,pentagon(-j),0);
  const rows = [];
  for (const i of k.slice(1)) {
    rows.push(values(l => Number(l===i)-Number(l===0)));
  }
  for (const x of k) {
    for (const d of [-j,1-j,-1-j]) rows.push(diff(phase(theta,pentagon(d),x),ref));
    for (const a of k) for (const b of k) {
      rows.push(diff(phase(theta,norm(a,b),x),ref));
    }
  }
  return {rows,ref};
}

for (const j of [2,3]) {
  const counts = new Map();
  for (const a of k) for (const b of k) for (const c of k) for (const d of k) {
    if (!b && !c && !d) continue;
    const theta = k.map(i => mod(a+b*i+c*i*i+d*i**3));
    const {rows,ref} = equations(j,theta);
    const rank = eliminate(rows).size;
    const extra = [];
    for (const i of k) for (const l of k) if (i<l) {
      const gap = x => diff(phase(theta,[[i,1],[l,1]],x),
                            phase(theta,[[l,1],[i,1]],x));
      for (const x of k.slice(1)) extra.push(diff(gap(x),gap(0)));
    }
    const drop = eliminate(rows.concat(extra)).size-rank;
    const exceptional = c!==0 && !d && k.some(r =>
      k.every(i => mod(c*((i-r)**2-1))===theta[i]));
    assert.equal(drop,Number(exceptional));
    assert.equal(25-rank, exceptional || (!c && !d) ? 10 : 9);
    const key = JSON.stringify({nullity:25-rank, exceptional});
    counts.set(key,(counts.get(key)??0)+1);
    if (!k.every(i => theta[i]===mod(i*i-1))) continue;

    const eps = j===2 ? -1 : 1;
    const q = values((i,x) => x*x+eps*(i**3+i)*x);
    const candidates = [
      ...k.map(i => values(l => Number(l===i))),
      ...k.map(t => values((i,x) => Number(mod(x+theta[i])===t)-Number(x===t))),
      values((i,x) => x), q
    ];
    for (const f of candidates) assert(rows.every(row => dot(row,f)===0));
    assert.equal(eliminate(candidates).size,10);
    assert.equal(25-rank,10);
    assert.equal(dot(ref,q),3);
    for (const u of k.slice(1)) {
      const f = values((i,x) => u*q[5*i+x]-(1+3*u)*Number(i===0));
      assert.equal(dot(ref,f),4);
      assert(rows.every(row => dot(row,f)===0));
      assert(extra.some(row => dot(row,f)!==0));
    }
  }
  console.log(j,Object.fromEntries(counts));
}

// Section 5. Conjugations and differences on the two noncentral entries.
for (const j of [2,3]) {
  const eps=j===2?-1:1;
  const R=i=>[2*i+1,eps*(3*i*i+3*i+2)].map(mod);
  const exponents=[];
  for(const sign of [1,-1]){
    const D=f=>i=>f(i+sign);
    const V=f=>i=>{
      const [a,b]=f(i-sign*j);
      return [a,mod(b+2*sign*a)];
    };
    const f=sign===1?R:V(D(R)), s=g=>i=>diff(V(g)(i),g(i)), t=g=>i=>diff(D(g)(i),g(i));
    const cols=[f,s(f),t(f),s(s(f)),s(t(f)),t(t(f))].map(g=>g(0));
    const [a,b,c,h,l,w]=cols;
    const br=([x,y],[u,v])=>y*u-x*v;
    const e=mod(br(a,w)+2*br(a,l)-br(a,h)-br(c,b));
    console.log({j,sign,cols,e});
    exponents.push(e);
  }
  assert.deepEqual(exponents,j===2?[1,1]:[4,2]);
  assert.notEqual(mod(exponents[0]+exponents[1]),0);
}
