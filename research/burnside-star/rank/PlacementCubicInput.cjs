// research/burnside-star/rank/PlacementCubicInput.cjs
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const rank = __dirname;
const joint = fs.readFileSync(path.join(rank, 'JointProduct.cjs'),'utf8');
const heavy = fs.readFileSync(path.join(rank, 'HeavyRootLattice.cjs'),'utf8');

function exportInput(residue, lift, exterior) {
  const frames = Array.from({length:125},(_,n)=>[Math.floor(n/25),Math.floor(n/5)%5,n%5]);
  const gamma = ['aab','abb'].flatMap(s =>
    frames.map(f=>coRank(act(translation(L(s)),...f))));
  if (process.argv[2]==='--lattices') {
    console.log(JSON.stringify({gamma,cells:oldRank.slice(7)}));
    return;
  }
  const sum = exterior.candidate.map(BigInt);
  function accumulate(columns, corrections, factor) {
    for (const [index, exponent] of corrections) {
      const multiple = factor * BigInt(exponent);
      columns[index].forEach((value,i) => { sum[i] += multiple * BigInt(value); });
    }
  }
  assert.equal(sum.length,190);
  assert.equal(lift.shortLawRows.length,281);
  assert.equal(lift.fifthPlacements.length,442);
  accumulate(exterior.laws,lift.shortLawRows,1n);
  accumulate(exterior.placementColumns,lift.fifthPlacements,5n);
  assert(sum.every(value=>value===0n));

  const signedMod = n => Number((BigInt(n) % 7n + 10n) % 7n) - 3;
  function representative(i,j,k) {
    const word = power('a',i)+power('b',j)+power(L('ab'),-k);
    assert.deepEqual(frameRank(word),[i,j,k]);
    return word;
  }
  const edits = new Map();
  function add(cell, word) { edits.set(cell,(edits.get(cell)??'') + word); }
  for (const [cell,lyndon,e] of residue.plan) add(cell,power(L(lyndon),e));
  const literal = () => reduce(inverse(J)+product(cellsRank.map(([g,w,k],i) =>
    [(edits.get(i)??'')+g,w,k])));
  assert.equal(literal().length,residue.freeResidualLength);
  for (const [id,e] of lift.fifthPlacements) {
    const h = representative(...frames[id%125]);
    const s = id%250<125?'aab':'abb';
    const u = h+L(s)+inverse(h);
    assert.deepEqual(frameRank(u),[0,0,0]);
    add(7+Math.floor(id/250),power(u,signedMod(5n*BigInt(e))));
  }
  const priorToLaws = literal();
  const laws = lift.shortLawRows.map(([id,e]) => {
    const [w,i,j,k] = exterior.lawWords[id];
    const h = representative(i,j,k), u = h+w.repeat(5)+inverse(h);
    assert.deepEqual(frameRank(u),[0,0,0]);
    return power(u,signedMod(e));
  });
  const word = reduce(priorToLaws+laws.join(''));
  assert.deepEqual(frameRank(word),[0,0,0]);
  function mod7(x) { return (x%7+7)%7; }
  for (const f of frames) console.log(coRank(act(translation('a'),...f)).map(mod7).join(' '));
  for (const v of gamma) console.log(v.map(mod7).join(' '));
  console.log(word);
}

const load = name => JSON.parse(fs.readFileSync(name,'utf8'));
const prelude = joint.slice(0,joint.lastIndexOf('\nfreeAndAffine();'))+
  heavy.slice(heavy.indexOf('const maxAtRank='),heavy.indexOf("if (process.argv.includes('--reorder-tail'))"));
new Function('require','residue','lift','exterior',
  prelude+'\n('+exportInput.toString()+')(residue,lift,exterior);')
  (require,...(process.argv[2]==='--lattices'?[]:process.argv.slice(2,5).map(load)));
