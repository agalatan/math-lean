// research/burnside-star/rank/PlacementExterior.cjs
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const p = __dirname;
const source = name => fs.readFileSync(path.join(p, name + '.cjs'), 'utf8');

function probeExterior() {
  const index = Array.from({length: 20}, () => Array(20).fill(-1));
  const pairs = [];
  for (let i=0;i<20;++i) for (let j=i+1;j<20;++j) {
    index[i][j] = pairs.length;
    pairs.push([i,j]);
  }
  const initial = translation('a');
  const sparse = Array.from({length: 125}, (_, f) => {
    const v = coRank(act(initial,Math.floor(f/25),Math.floor(f/5)%5,f%5));
    return v.flatMap((x,n) => x ? [[n,x]] : []);
  });
  function exterior(word, i=0,j=0,k=0) {
    const start = 25*i+5*j+k, e = Array(190).fill(0), v = Array(20).fill(0);
    for (const c of word) {
      if (c === 'b') { j = (j+1)%5; continue; }
      if (c === 'B') { j = (j+4)%5; continue; }
      if (c === 'A') { i = (i+4)%5; k = (k+5-j)%5; }
      const step = sparse[25*i+5*j+k], sign = c === 'a' ? 1 : -1;
      for (const [r,d] of step) {
        const x = sign*d;
        for (let s=0; s<r; ++s) e[index[s][r]] += v[s] * x;
        for (let s=r+1; s<20; ++s) e[index[r][s]] -= v[s] * x;
      }
      for (const [r,d] of step) v[r] += sign*d;
      if (c === 'a') { i = (i+1)%5; k = (k+j)%5; }
    }
    assert.equal(25*i+5*j+k,start);
    return {v,e};
  }
  const witness = JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));
  const edits = new Map();
  const corrections = (witness.fifthCorrections ?? []).map(([id,e]) => {
    const n = id%125, s = id%250 < 125 ? 'aab' : 'abb';
    const h = power('a',Math.floor(n/25)) + power('b',Math.floor(n/5)%5) + power(L('ab'),n%5);
    return [7+Math.floor(id/250),s,5*e,h+L(s)+inverse(h)];
  });
  for (const [c,s,e,word] of [...witness.plan,...corrections])
    edits.set(c,(edits.get(c)||'') + power(word??L(s),e));
  const candidate = reduce(inverse(J)+product(cellsRank.map(([g,w,k],i) =>
    [(edits.get(i)||'')+g,w,k])));
  assert.equal(candidate.length, witness.freeResidualLength ?? 990085);
  const goal = exterior(candidate);
  assert(goal.v.every(x => x === 0));
  assert(goal.e.every(Number.isSafeInteger));
  assert.equal(goal.e[index[1][2]]-goal.e[index[0][2]],area(candidate)[2]);
  const lawValues = new Map();
  const lawWords = new Map();
  function visit(w) {
    if (w) {
      for (let i=0;i<5;++i) for (let j=0;j<5;++j) for (let k=0;k<5;++k) {
        const {v,e} = exterior(w.repeat(5),i,j,k);
        assert(v.every(x=>x===0));
        if (e.some(Boolean)) {
          const key = e.join(',');
          lawValues.set(key,e);
          lawWords.set(key,[w,i,j,k]);
        }
      }
    }
    if (w.length < 4) for (const c of 'abAB') visit(w+c);
  }
  visit('');
  const certificate = [
    [0,8,-1],[0,9,4],[0,10,-1],[0,11,-1],
    [0,12,-1],[0,13,-1],[0,14,-1],[0,15,-1],
    [1,8,-1],[1,9,-1],[1,10,-1],[1,11,4],
    [1,12,-1],[1,13,4],[1,14,-1],[1,15,-1],
    [2,8,4],[2,9,-1],[2,10,-1],[2,11,-1],
    [2,12,-1],[2,13,-1],[2,14,-1],[2,15,4],
    [3,8,-1],[3,9,-1],[3,10,4],[3,11,-1],
    [3,12,4],[3,13,-1],[3,14,-1],[3,15,-1],
    [4,17,5],[4,19,-5],[5,17,-5],[5,19,5],[6,16,5],
  ];
  const score = e => certificate.reduce((a,[i,j,c])=>a+c*e[index[i][j]],0);
  assert([...lawValues.values()].every(e=>score(e)===0));
  if (!witness.freeResidualLength) assert.equal(score(goal.e),453800);
  console.error({integerCertificate:score(goal.e), terms:certificate.length});
  const broad = process.argv.includes('--broad');
  const placementColumns = [];
  let baseline;
  if (broad) {
    const gamma3 = [];
    for (const s of ['aab','abb']) for (let i=0;i<5;++i) for (let j=0;j<5;++j) for (let k=0;k<5;++k)
      gamma3.push(coRank(act(translation(L(s)),i,j,k)));
    for (const d of oldRank.slice(7)) for (const t of gamma3)
      placementColumns.push(pairs.map(([i,j])=>2*(t[i]*d[j]-t[j]*d[i])));
    assert.equal(placementColumns.length,19000);
    baseline = exterior(reduce(inverse(J)+product(cellsRank))).e;
  }
  if (process.argv.includes('--export')) {
    console.log(JSON.stringify({pairs, laws: [...lawValues.values()], candidate: goal.e,
      baseline, placementColumns, lawWords: [...lawWords.values()]}));
    return;
  }
  console.log({laws: lawValues.size, candidateNonzero:goal.e.filter(Boolean).length,
    maxCoefficient: Math.max(...goal.e.map(Math.abs))});
  for (const prime of [2,3,5,7,101,1009]) {
    const mod=x=>(x%prime+prime)%prime;
    const rows = new Map();
    const rem = values => {
      const a=values.map(mod);
      for (let j=0;j<a.length;++j) {
        const x=a[j], b=rows.get(j);
        if (x && b) for(let k=j;k<a.length;++k) a[k]=mod(a[k]-x*b[k]);
      }
      return a;
    };
    function insert(values) {
      const a = rem(values), p = a.findIndex(Boolean);
      if(p<0)return;
      const inverse = Array.from({length:prime},(_,i)=>i).find(i=>mod(i*a[p])===1);
      rows.set(p,a.map(x=>mod(x*inverse)));
    }
    for (const values of lawValues.values()) insert(values);
    const r=rem(goal.e);
    console.log({prime,rank:rows.size,remainderSize:r.filter(Boolean).length,
      first:r.findIndex(Boolean),firstPair:pairs[r.findIndex(Boolean)],coefficient:r.find(Boolean)});
    if (broad) {
      for (const c of placementColumns) insert(c);
      const remainder = rem(baseline);
      assert.deepEqual(remainder,rem(goal.e));
      console.log({prime, jointLawPlacementRank:rows.size,
        placementRemainder:remainder.filter(Boolean).length, first:remainder.findIndex(Boolean)});
    }
  }
}

const joint = source('JointProduct'), heavy = source('HeavyRootLattice');
const prelude = joint.slice(0,joint.lastIndexOf('\nfreeAndAffine();'))+
  heavy.slice(heavy.indexOf('const maxAtRank='),heavy.indexOf("if (process.argv.includes('--reorder-tail'))"));
new Function('require',prelude+'\n('+probeExterior.toString()+')();')(require);
