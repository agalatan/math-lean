// research/burnside-star/rank/PlacementFiveInput.cjs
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
    const actions = [[1,0,0],[0,1,0]].map(frame => Array.from({length:20},(_,i) => {
      const v = Array(25).fill(0);
      v[Math.floor(i/4)*5+i%4]=1;
      return coRank(act(v,...frame));
    }));
    console.log(JSON.stringify({gamma,cells:oldRank.slice(7),actions}));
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

  const signedMod = n => Number((BigInt(n) % 5n + 7n) % 5n) - 2;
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
  function mod5(x) { return (x%5+5)%5; }
  for (const f of frames) console.log(coRank(act(translation('a'),...f)).map(mod5).join(' '));
  for (const v of gamma) console.log(v.map(mod5).join(' '));
  for (const d of oldRank.slice(7)) console.log(d.map(mod5).join(" "));
  for (const f of frames) {
    const h=representative(...f);
    for(const letter of 'ab'){
      const g=representative(...frameRank(h+letter));
      const w=h+letter+inverse(g);
      assert.deepEqual(frameRank(w),[0,0,0]);
      console.log(coRank(translation(w)).map(mod5).join(' '));
    }
  }
  for(const s of ['aab','abb']) for(const f of frames){
    const h=representative(...f);
    console.log(h+L(s)+inverse(h));
  }
  console.log(word);
  const recipes=JSON.parse(require('node:fs').readFileSync(process.argv[5],'utf8'));
  const directionWords=recipes.map(([index,steps])=>{
    const f=frames[index%125], h=representative(...f);
    const s=index<125?'aab':'abb';
    let w=reduce(h+L(s)+inverse(h));
    for(const letter of steps) w=reduce(w+letter+inverse(w)+inverse(letter));
    assert.deepEqual(frameRank(w),[0,0,0]);
    return w;
  });
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  const dirs=new Map();
  for(let i=7;i<cellsRank.length;i++){
    const d=oldRank[i], mag=d.reduce(gcd,0);
    assert(mag);
    const signed=d.find(Boolean)>0?mag:-mag;
    const key=d.map(x=>x/signed).join(',');
    if(!dirs.has(key)) dirs.set(key,[]);
    dirs.get(key).push([i,signed]);
  }
  const pairs=[...dirs.values()].filter(p=>p.length>1);
  assert.equal(pairs.length,16);
  console.log(directionWords.length,pairs.length,cellsRank.length);
  for(const w of directionWords) console.log(w);
  for(const pair of pairs) {
    assert.equal(pair.length,2);
    const [[i,m],[j,n]]=pair, d=gcd(m,n);
    console.log(i,j,n/d,-m/d);
  }
  const factors=cellsRank.map(([g,w,k],i)=>product([[(edits.get(i)??'')+g,w,k]]));
  const chunks=[inverse(J),...factors,reduce(laws.join(''))];
  assert.equal(reduce(chunks.join('')),word);
  for(const chunk of chunks) {
    assert.deepEqual(frameRank(chunk),[0,0,0]);
    console.log(chunk||'-');
  }
}

const load = name => JSON.parse(fs.readFileSync(name,'utf8'));
const prelude = joint.slice(0,joint.lastIndexOf('\nfreeAndAffine();'))+
  heavy.slice(heavy.indexOf('const maxAtRank='),heavy.indexOf("if (process.argv.includes('--reorder-tail'))"));
new Function('require','residue','lift','exterior',
  prelude+'\n('+exportInput.toString()+')(residue,lift,exterior);')
  (require,...(process.argv[2]==='--lattices'?[]:process.argv.slice(2,5).map(load)));
