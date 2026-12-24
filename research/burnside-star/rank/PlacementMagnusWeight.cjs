// research/burnside-star/rank/PlacementMagnusWeight.cjs
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const rank = __dirname;
const joint = fs.readFileSync(path.join(rank, 'JointProduct.cjs'),'utf8');
const heavy = fs.readFileSync(path.join(rank, 'HeavyRootLattice.cjs'),'utf8');

function exportInput(residue, plan, constraints) {
  const frames = Array.from({length:125},(_,n)=>[Math.floor(n/25),Math.floor(n/5)%5,n%5]);
  if (process.argv[2]==='--lattices') {
    const gamma = ['aab','abb'].flatMap(s =>
      frames.map(f=>coRank(act(translation(L(s)),...f))));
    const actions = [[1,0,0],[0,1,0]].map(frame => Array.from({length:20},(_,i) => {
      const v = Array(25).fill(0);
      v[Math.floor(i/4)*5+i%4]=1;
      return coRank(act(v,...frame));
    }));
    const weightFive=[];
    for(let i=32;i<64;i++){
      const s=i.toString(2).slice(1).replaceAll('0','a').replaceAll('1','b');
      if(lyndon(s))weightFive.push([s,coRank(translation(L(s)))]);
    }
    console.log(JSON.stringify({gamma,actions,weightFive}));
    return;
  }
  const signedMod = n => Number((BigInt(n) % 5n + 7n) % 5n) - 2;
  function representative(i,j,k) {
    const word = power('a',i)+power('b',j)+power(L('ab'),-k);
    assert.deepEqual(frameRank(word),[i,j,k]);
    return word;
  }
  const edits = new Map();
  for (const [cell, word, exponent] of residue.plan) {
    edits.set(cell, (edits.get(cell) ?? '') + power(L(word), exponent));
  }
  const literal = () => reduce(inverse(J)+product(cellsRank.map(([g,w,k],i) =>
    [(edits.get(i)??'')+g,w,k])));
  assert.equal(literal().length,residue.freeResidualLength);
  for(const [cell, terms] of plan.edits) {
    assert(cell >= 7 && cell < cellsRank.length);
    let patch='';
    for(const [idx,e] of terms) {
      const h=representative(...frames[idx%125]);
      const u=h+L(idx<125?'aab':'abb')+inverse(h);
      patch+=power(u,signedMod(e));
    }
    edits.set(cell,patch+(edits.get(cell)??''));
  }
  assert.equal(cellsRank.length, 83);
  const corrected=cellsRank.map(([g,w,k],i)=>[(edits.get(i)??'')+g,w,k]);
  const m=magnus(13,4);
  const logs=[];
  let total=m.expand(inverse(J));
  assert(total.subarray(0, 32).every(x => x === 0));
  for (const [g,w,k] of corrected) {
    const x=m.fifth(g+power(w,k)+inverse(g));
    const delta=m.dot(total,x);
    total=total.map((v,j)=>(v+x[j]+delta[j])%5);
    logs.push(m.log(x));
  }
  const target=m.project(m.log(total)).map(x=>(5-x)%5);
  const all=[];
  for(let n=5;n<=8;n++){
    const words=[];
    for(let i=2**n;i<2**(n+1);i++){
      const s=i.toString(2).slice(1).replaceAll('0','a').replaceAll('1','b');
      if(lyndon(s))words.push(s);
    }
    const columns=words.map(s=>{
      const w=m.expand(L(s),512);
      return logs.slice(7).map(x=>{
        const ux=m.dot(w,x), xu=m.dot(x,w);
        return m.project(ux.map((z,j)=>(z-xu[j]+5)%5));
      });
    });
    if(n===5) {
      assert.deepEqual(words,constraints.words);
      all.push(...columns);
    } else {
      assert(columns.every(byCell => byCell.every(row => row.every(x => x === 0))));
    }
  }
  const restricted=logs.slice(7).flatMap((_,i)=>constraints.kernel.map(k=>
    target.map((_,j)=>k.reduce((a,x,p)=>a+x*all[p][i][j],0)%5)));
  console.log(JSON.stringify({target,restricted,all:all.flat(),free:m.free}));
}
const load = name => JSON.parse(fs.readFileSync(name,'utf8'));
const prelude = joint.slice(0,joint.lastIndexOf('\nfreeAndAffine();'))+
  heavy.slice(heavy.indexOf('const maxAtRank='),heavy.indexOf("if (process.argv.includes('--reorder-tail'))"));
new Function('require','residue','plan','constraints',
  prelude+'\n('+exportInput.toString()+')(residue,plan,constraints);')
  (require,...(process.argv[2]==='--lattices'?[]:process.argv.slice(2,5).map(load)));
