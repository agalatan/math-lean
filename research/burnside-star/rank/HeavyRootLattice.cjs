// research/burnside-star/rank/HeavyRootLattice.cjs
// codex-2127, #815. Exact BF37 saturation and uniform heavy-root tail audit.
'use strict';
const fs = require('node:fs');
const path = require('node:path');

function heavyRootLattice() {
  // Append after JointProduct.cjs before its final calls.
const maxAtRank=process.argv.indexOf('--max-weight');
const maxWeightRank=maxAtRank>=0?Number(process.argv[maxAtRank+1]):7;
assert(Number.isInteger(maxWeightRank)&&maxWeightRank>=7&&maxWeightRank<=11);
const coRank=v=>Array.from({length:20},(_,i)=>v[5*(i>>2)+i%4]-v[5*(i>>2)+4]);
const rootsRank=Array.from({length:128},(_,i)=>(128+i).toString(2).slice(1)
  .replaceAll('0','a').replaceAll('1','b')).filter(lyndon);
assert.equal(rootsRank.length,18);
const cellsRank=[...light,...heavy];
const oldRank=cellsRank.map(cell=>coRank(translation(product([cell]))));
const w6Rank='i091ogk4n8c89n6e600053kabhl28aj2ag08o8go4e67l6lmdkahan12jaaao0020040eao6478imk2g77h95aeh5cdeci7l8gh7h2bo1a3ah9l0ce005a001g00h83101cgj88bg0ace79a0070006200c00000003d750kfh05ka0000000000000000';
const BRank=Array.from({length:20},()=>Array(20).fill(0));let bRank=0;
for(let i=0;i<20;i++)for(let j=i+1;j<20;j++){BRank[i][j]=parseInt(w6Rank[bRank++],25);BRank[j][i]=-BRank[i][j]}
const pairRank=(u,v)=>u.reduce((s,x,i)=>x?s+x*BRank[i].reduce((r,b,j)=>r+b*v[j],0):s,0);
const eRank=translation('a');
function walkRank(w,i=0,j=0,k=0){
  const start=25*i+5*j+k,p=Array(20).fill(0);let z=0;
  for(const a of w){
    if(a==='b'){j=(j+1)%5;continue} if(a==='B'){j=(j+4)%5;continue}
    if(a==='A'){i=(i+4)%5;k=(k+5-j)%5}
    const v=coRank(act(eRank,i,j,k)),s=a===a.toLowerCase()?1:-1;
    z-=s*pairRank(v,p);for(let l=0;l<20;l++)p[l]+=s*v[l];
    if(a==='a'){i=(i+1)%5;k=(k+j)%5}
  }
  assert.equal(25*i+5*j+k,start);return {z:(z%25+25)%25,p:p.map(x=>(x%25+25)%25)};
}
const catRank=(x,y)=>({z:(x.z+y.z-pairRank(y.p,x.p))%25,p:x.p.map((a,i)=>(a+y.p[i])%25)});
function frameRank(w){
  let i=0,j=0,k=0;
  for(const a of w){
    if(a==='b')j=(j+1)%5;
    else if(a==='B')j=(j+4)%5;
    else if(a==='a'){i=(i+1)%5;k=(k+j)%5}
    else {i=(i+4)%5;k=(k+5-j)%5}
  }
  return [i,j,k];
}
if (process.argv.includes('--reorder-tail')) {
  const mod5 = x => (x % 5 + 5) % 5;
  const magnus7 = magnus(7, 4);
  for (const [g, w, k] of cellsRank)
    assert(magnus7.project(magnus7.log(magnus7.fifth(g + power(w, k) + inverse(g))))
      .every(x => x === 0));
  let basePairs = 0;
  for (let i = 0; i < oldRank.length; ++i) for (let j = i + 1; j < oldRank.length; ++j) {
    assert.equal(Math.abs(pairRank(oldRank[i], oldRank[j]) % 25), 0);
    ++basePairs;
  }
  const tails = [], deep = [], restricted = [];
  const extendBasis = (basis, w, v, divisor) => {
    const coords = coRank(v);
    assert(coords.every(x => x % divisor === 0));
    const row = coords.map(x => mod5(x / divisor));
    if (rankMod5([...basis.map(x => x.row), row]) > basis.length) basis.push({w, row});
  };
  for (let n = 3; n <= 12; ++n) for (let m = 0; m < 2 ** n; ++m) {
    const s = (m + 2 ** n).toString(2).slice(1).replaceAll('0', 'a').replaceAll('1', 'b');
    if (!lyndon(s)) continue;
    const w = L(s), v = translation(w);
    if (n >= 7) tails.push(v);
    if (n <= 8) tails.push(v.map(x => 5 * x));
    if (n === 12) extendBasis(deep, w, v, 5);
    if (n <= 8) extendBasis(restricted, w, v, 1);
  }
  // The ordinary tail basis covers through weight 11, and all weight-12
  // Lyndon words include the nine representatives for the deep layer.
  // The scaled gamma3 representatives cover phase-zero restricted fifths.
  const originalTranslations = oldRank.map(r => r.map(mod5));
  let mixedPairs = 0;
  for (let i = 7; i < cellsRank.length; ++i) {
    const [g, w, k] = cellsRank[i];
    const frames = Array.from({length: 5}, (_, r) => frameRank(g + power(w, r + 1)));
    const seen = new Set();
    for (const v of tails) {
      const change = Array(20).fill(0);
      for (const frame of frames) {
        const row = coRank(act(v, ...frame));
        for (let j = 0; j < 20; ++j) change[j] += k * row[j];
      }
      assert(change.every(x => x % 5 === 0));
      const divided = change.map(x => mod5(x / 5));
      const key = divided.join(',');
      if (seen.has(key)) continue;
      seen.add(key);
      for (const original of originalTranslations) {
        assert.equal(mod5(pairRank(divided, original)), 0);
        ++mixedPairs;
      }
    }
  }
  assert.equal(deep.length, 9);
  assert.equal(restricted.length, 11);
  const base = cellsRank.map(c => walkRank(product([c])));
  const target = walkRank(inverse(J));
  const area = data => {
    let c = target;
    for (const d of data) c = catRank(c, d);
    return (c.z % 25 + 25) % 25;
  };
  assert.equal(area(base), 5);
  const columns = words => {
    const cols = [];
    for (let i = 7; i < cellsRank.length; ++i) for (const u of words) {
      const [g, w, k] = cellsRank[i];
      const d = walkRank(product([[g, reduce(w + u), k]]));
      const change = d.p.map((x, j) => x - base[i].p[j]);
      assert(change.every(x => x % 5 === 0));
      const data = base.slice();
      data[i] = d;
      const score = area(data) - 5;
      assert.equal(Math.abs(score % 5), 0);
      cols.push([...change.map(x => mod5(x / 5)), mod5(score / 5)]);
    }
    return cols;
  };
  const deepColumns = columns(deep.map(x => x.w));
  const restrictedColumns = columns(restricted.map(x => power(x.w, 5)));
  const bridgeRanks = [rankMod5(deepColumns), rankMod5(restrictedColumns),
    rankMod5([...deepColumns, ...restrictedColumns])];
  assert.deepEqual(bridgeRanks, [1, 1, 1]);
  console.log({magnus7_zero_cells: cellsRank.length, base_ordering_pairs: basePairs,
    changed_against_base_ordering_pairs: mixedPairs,
    deep_restricted_joint_scored_column_ranks: bridgeRanks});
  return;
}
// The new alternating area is an invariant modulo the short fifth powers.
// Check every word of length at most four in every one of the 125 frames.
let shortAreaChecksRank=0;
function shortAreaRank(w){
  if(w)for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){
    const d=walkRank(w.repeat(5),i,j,k);
    assert.equal(d.z,0);assert(d.p.every(x=>x===0));shortAreaChecksRank++;
  }
  if(w.length<4)for(const a of 'abAB')shortAreaRank(w+a);
}
shortAreaRank('');assert.equal(shortAreaChecksRank,42500);
const m14Rank=magnus(14,4),m15Rank=magnus(15,4);
function mag14Rank(cell){const [g,w,k]=cell,z=m14Rank.project(m14Rank.log(m14Rank.fifth(g+power(w,k)+inverse(g))));return(z[127]+z[128])%5}
function datumRank(cell){const d=walkRank(product([cell]));d.m=mag14Rank(cell);return d}
const target14Rank=m14Rank.project(m14Rank.log(m14Rank.expand(inverse(J))));
const targetDatumRank={...walkRank(inverse(J)),m:(target14Rank[127]+target14Rank[128])%5};
function totalRank(data){let d={z:targetDatumRank.z,p:targetDatumRank.p.slice()},m=targetDatumRank.m;for(const e of data){d=catRank(d,e);m=(m+e.m)%5}return(d.z+5*m+25)%25}
const dataRank=cellsRank.map(datumRank);assert.equal(totalRank(dataRank),5);
let originalAreaRank={z:targetDatumRank.z,p:targetDatumRank.p.slice()};
for(const d of dataRank)originalAreaRank=catRank(originalAreaRank,d);
assert(originalAreaRank.p.every(x=>x===0));
assert.equal((originalAreaRank.z+25)%25,5);
assert.equal((targetDatumRank.m+dataRank.reduce((s,d)=>s+d.m,0)+25)%5,0);
const old15Rank=cellsRank.map(([g,w,k])=>m15Rank.project(m15Rank.log(m15Rank.fifth(g+power(w,k)+inverse(g)))));
const columnsRank=[];
const degreeRank=[],scoreRank=[];
for(let i=7;i<cellsRank.length;i++)for(const s of rootsRank){
  const [g,w,k]=cellsRank[i], cell=[g,reduce(w+L(s)),k];
  columnsRank.push(coRank(translation(product([cell]))).map((x,j)=>x-oldRank[i][j]));
  const z=m15Rank.project(m15Rank.log(m15Rank.fifth(g+power(cell[1],k)+inverse(g))));
  degreeRank.push(z.map((x,j)=>(x-old15Rank[i][j]+5)%5));
  const next=dataRank.slice();next[i]=datumRank(cell);const q=(totalRank(next)-5+25)%25;assert.equal(q%5,0);scoreRank.push(q/5);
}
assert(columnsRank.every(c=>c.every(x=>x%5===0)));
// Additivity inside one changed root is the only quadratic point not
// implied immediately by the preceding divisibility.  Check the exact
// mixed area in the five copies for all ordered tail pairs through the
// requested weight (and always through weight eight, for the default
// replay).  The signed outer exponent merely scales this value.
const tailMaxWeightRank=Math.max(8,maxWeightRank);
const tailWordsRank=[];
for(let weight=7;weight<=tailMaxWeightRank;weight++)tailWordsRank.push(
  ...Array.from({length:1<<weight},(_,i)=>(i+(1<<weight)).toString(2).slice(1)
    .replaceAll('0','a').replaceAll('1','b')).filter(lyndon).map(L));
const expectedTailCountsRank=[18,48,104,203,389][tailMaxWeightRank-7];
assert.equal(tailWordsRank.length,expectedTailCountsRank);
const tailTranslationMapRank=new Map;
for(const t of tailWordsRank){
  const v=translation(t),key=v.map(x=>(x%25+25)%25).join(',');
  if(!tailTranslationMapRank.has(key))tailTranslationMapRank.set(key,v);
}
const tailTranslationsRank=[...tailTranslationMapRank.values()];
if(tailMaxWeightRank<=10)assert.equal(tailTranslationsRank.length,
  ({8:34,9:60,10:92})[tailMaxWeightRank]);
console.log('tail words through weight',tailMaxWeightRank,tailWordsRank.length,
  'unique translations mod 25',tailTranslationsRank.length);
let mixedAreaChecksRank=0;
for(let c=7;c<cellsRank.length;c++){
  const [g,w]=cellsRank[c];
  const images=tailTranslationsRank.map(t=>Array.from({length:5},(_,r)=>{
    const [i,j,k]=frameRank(g+power(w,r+1));
    return coRank(act(t,i,j,k));
  }));
  for(const X of images)for(const Y of images){
    let mixed=0;
    for(let r=0;r<5;r++){
      mixed+=pairRank(X[r],Y[r]);
      for(let s=r+1;s<5;s++)mixed+=pairRank(X[r],Y[s])+pairRank(Y[r],X[s]);
    }
    assert.equal((mixed%25+25)%25,0);mixedAreaChecksRank++;
  }
}
assert.equal(mixedAreaChecksRank,76*tailTranslationsRank.length*tailTranslationsRank.length);
console.log('new-area relation checks',shortAreaChecksRank,
  'mixed-tail checks',mixedAreaChecksRank);
if(process.argv.includes('--area-only'))return;
function rankMod5(rows){
  rows=rows.map(r=>r.map(x=>(x%5+5)%5));let rank=0;
  for(let col=0;col<rows[0].length&&rank<rows.length;col++){
    let p=rank;while(p<rows.length&&!rows[p][col])p++;
    if(p===rows.length)continue;
    [rows[p],rows[rank]]=[rows[rank],rows[p]];
    const inv=[0,1,3,2,4][rows[rank][col]];
    for(let j=col;j<rows[rank].length;j++)rows[rank][j]=rows[rank][j]*inv%5;
    for(let i=0;i<rows.length;i++)if(i!==rank&&rows[i][col]){
      const a=rows[i][col];for(let j=col;j<rows[i].length;j++)rows[i][j]=(rows[i][j]-a*rows[rank][j]+25)%5;
    }
    rank++;
  }
  return rank;
}
const rowsRank=Array.from({length:20},(_,j)=>columnsRank.map(c=>c[j]));
const {spawnSync}=require('node:child_process');
const py=`import json,sys
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
a=Matrix(json.load(sys.stdin)); d=smith_normal_form(a,domain=ZZ)
diag=[abs(int(d[i,i])) for i in range(min(d.rows,d.cols)) if d[i,i]]
def v5(x):
 n=0
 while x%5==0: x//=5;n+=1
 return n
print(json.dumps({'rank':a.rank(),'vals':[v5(x) for x in diag],'diag':diag}))
`;
const q=spawnSync('python3',['-c',py],{input:JSON.stringify(rowsRank),encoding:'utf8'});
const smithRank=q.status===0?JSON.parse(q.stdout):null;
if(smithRank){
  assert.equal(smithRank.rank,20);
  assert.deepEqual(smithRank.vals,[...Array(8).fill(1),...Array(12).fill(2)]);
}
console.log('BF37 exact root-change matrix',rowsRank.length,'x',rowsRank[0].length,
  'rank_Q',smithRank?smithRank.rank:'checked by pure-JS saturation','rank_F5',rankMod5(rowsRank),
  'rank_div5_F5',rankMod5(rowsRank.map(r=>r.map(x=>x/5))),
  'gcd entries',rowsRank.flat().reduce((a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)},0),
  'Smith v5',smithRank?smithRank.vals:'SymPy unavailable',
  'Smith diag',smithRank?smithRank.diag:'SymPy unavailable');
const degRowsRank=Array.from({length:224},(_,j)=>degreeRank.map(c=>c[j]));
const MRank=rowsRank.map(r=>r.map(x=>x/5));
function exactCombinationRank(rows,coeff){
  return Array.from({length:rows[0].length},(_,j)=>rows.reduce((s,r,i)=>s+coeff[i]*r[j],0));
}
function saturateAtFiveRank(rows){
  let basis=rows.map(r=>r.slice()),steps=0;
  for(;;){
    const m=basis.length,n=basis[0].length;
    const R=basis.map((r,i)=>[
      ...r.map(x=>(x%5+5)%5),
      ...Array.from({length:m},(_,j)=>i===j?1:0)
    ]);
    let rank=0;
    for(let col=0;col<n&&rank<m;col++){
      let p=rank;while(p<m&&!R[p][col])p++;if(p===m)continue;
      [R[p],R[rank]]=[R[rank],R[p]];
      const inv=[0,1,3,2,4][R[rank][col]];
      for(let j=col;j<n+m;j++)R[rank][j]=R[rank][j]*inv%5;
      for(let i=0;i<m;i++)if(i!==rank&&R[i][col]){
        const a=R[i][col];
        for(let j=col;j<n+m;j++)R[i][j]=(R[i][j]-a*R[rank][j]+25)%5;
      }
      rank++;
    }
    if(rank===m)return {basis,steps};
    const next=[];
    for(let i=0;i<m;i++){
      const z=exactCombinationRank(basis,R[i].slice(n));
      if(i>=rank){assert(z.every(x=>x%5===0));next.push(z.map(x=>x/5))}
      else next.push(z);
    }
    basis=next;steps++;
  }
}
const saturationRank=saturateAtFiveRank(MRank);
assert.equal(rankMod5(MRank),8);
assert.equal(saturationRank.steps,1);
assert.equal(rankMod5(saturationRank.basis),20);
const saturatedRowsRank=saturationRank.basis.map(r=>r.map(x=>(x%5+5)%5));
const baseExactRank=rankMod5([...degRowsRank,...saturatedRowsRank]);
const withScoreExactRank=rankMod5([...degRowsRank,...saturatedRowsRank,scoreRank]);
assert.equal(baseExactRank,123);assert.equal(withScoreExactRank,123);
console.log('5-saturation steps',saturationRank.steps,
  'degree15 plus saturated BF rank',baseExactRank,
  'with score',withScoreExactRank,
  'score forced',withScoreExactRank===baseExactRank);
for(let weight=8;weight<=maxWeightRank;weight++){
  const roots=Array.from({length:1<<weight},(_,i)=>(i+(1<<weight)).toString(2).slice(1)
    .replaceAll('0','a').replaceAll('1','b')).filter(lyndon).map(s=>[s,L(s)]);
  assert.equal(roots.length,({8:30,9:56,10:99,11:186})[weight]);
  let tested=0;
  for(let i=7;i<cellsRank.length;i++)for(const [,ls] of roots){
    const [g,w,k]=cellsRank[i],cell=[g,reduce(w+ls),k];
    const a=coRank(translation(product([cell]))).map((x,j)=>x-oldRank[i][j]);
    assert(a.every(x=>x%5===0));columnsRank.push(a);
    const z=m15Rank.project(m15Rank.log(m15Rank.fifth(g+power(cell[1],k)+inverse(g))));
    degreeRank.push(z.map((x,j)=>(x-old15Rank[i][j]+5)%5));
    const next=dataRank.slice();next[i]=datumRank(cell);
    const q=(totalRank(next)-5+25)%25;assert.equal(q%5,0);scoreRank.push(q/5);
    tested++;
  }
  const bfRows=Array.from({length:20},(_,j)=>columnsRank.map(c=>c[j]));
  const common=bfRows.flat().reduce((a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)},0);
  assert(common%5===0);
  const sat=saturateAtFiveRank(bfRows.map(r=>r.map(x=>x/5)));
  assert.equal(rankMod5(sat.basis),20);
  const drows=Array.from({length:224},(_,j)=>degreeRank.map(c=>c[j]));
  const brows=sat.basis.map(r=>r.map(x=>(x%5+5)%5));
  const base=rankMod5([...drows,...brows]);
  const scored=rankMod5([...drows,...brows,scoreRank]);
  assert.equal(base,123);assert.equal(scored,123);
  console.log('through weight',weight,'new roots',roots.length,'new columns',tested,
    'total columns',columnsRank.length,'gcd BF',common,'5-saturation steps',sat.steps,
    'constraint rank',base,'with score',scored,'score forced',base===scored);
}

let restrictedBlockRank;
if(process.argv.includes('--restricted-tail')){
  // Close the D_7/gamma_7 = gamma_2^5 F^25 tail gap.
  // Through Magnus degree 15, F^25 is invisible and a fifth c^5 with
  // c in gamma_2 depends only on the weight-2 and weight-3 coordinates
  // of c.  Enumerate those literal representatives, then close the deeper
  // BF translation freedom by an exact module basis and polarization test.
  const c2Rank=L('ab'),c3aRank=L('aab'),c3bRank=L('abb');
  const restrictedTailsRank=[];
  for(let e=0;e<5;e++)for(let x=0;x<5;x++)for(let y=0;y<5;y++){
    if(e===0&&x===0&&y===0)continue;
    const c=reduce(power(c2Rank,e)+power(c3aRank,x)+power(c3bRank,y));
    restrictedTailsRank.push({e,x,y,c,u:reduce(power(c,5))});
  }
  // Add literal gamma_3 tails whose BF translations span the full mod-five
  // image of gamma_3.  These test the deeper translation freedom inside c,
  // both when the commutator phase is zero and when it is nonzero.
  const translationBasisRank=[];let translationBasisDimRank=0;
  for(let weight=3;weight<=8;weight++)for(const s of Array.from({length:1<<weight},(_,i)=>(i+(1<<weight)).toString(2).slice(1)
    .replaceAll('0','a').replaceAll('1','b')).filter(lyndon)){
    const ls=L(s),v=coRank(translation(ls)).map(x=>(x%5+5)%5);
    const next=rankMod5([...translationBasisRank.map(t=>t.v),v]);
    if(next>translationBasisDimRank){translationBasisRank.push({s,ls,v});translationBasisDimRank=next}
  }
  assert.equal(translationBasisRank.length,11);
  // With a phase-zero fifth the inserted tail translation is 5t.
  // The mixed term with an ordinary tail therefore reads the latter
  // translation only modulo five.  Deep ordinary translations are
  // divisible by five, so only this low translation basis is needed.
  const mod5 = x => (x % 5 + 5) % 5;
  const ordinaryBasis = [];
  for (const t of tailTranslationsRank) {
    const v = coRank(t).map(mod5);
    if (rankMod5([...ordinaryBasis.map(s => coRank(s).map(mod5)), v]) > ordinaryBasis.length)
      ordinaryBasis.push(t);
  }
  assert.equal(ordinaryBasis.length, 2);
  const subRestrictedRank=(x,y)=>Int32Array.from(x,(a,i)=>a-y[i]);
  const diffRestrictedRank=(v,b)=>subRestrictedRank(act(v,1-b,b,0),v);
  const uniqueRestrictedRank=vs=>[...new Map(vs.map(v=>[
    coRank(v).map(x=>(x%25+25)%25).join(','),v])).values()];
  let restrictedLayerRank=[translation(c3aRank),translation(c3bRank)];
  for(let weight=3;weight<=9;weight++){
    restrictedLayerRank=uniqueRestrictedRank(restrictedLayerRank);
    const rows=restrictedLayerRank.map(v=>coRank(v).map(x=>(x%5+5)%5));
    if(weight<=8)assert.equal(rankMod5([...translationBasisRank.map(t=>t.v),...rows]),11);
    else assert(rows.every(v=>v.every(x=>x===0)));
    restrictedLayerRank=restrictedLayerRank.flatMap(v=>[
      diffRestrictedRank(v,0),diffRestrictedRank(v,1)]);
  }
  for(const t of translationBasisRank){
    for(const e of [0,1]){
      const c=reduce((e?c2Rank:'')+t.ls);
      restrictedTailsRank.push({e,x:null,y:null,c,u:reduce(power(c,5)),basis:t.s});
    }
  }
  const rBF=[],rDegree=[],rScore=[];let zeroBFNonzeroPhase=0;
  const restrictedCellsRank=process.argv.includes('--restricted-one-cell')?[7]:
    Array.from({length:cellsRank.length-7},(_,i)=>i+7);
  let ordinaryRestrictedChecks = 0;
  for (const i of restrictedCellsRank) {
    const [g, w] = cellsRank[i];
    const frames = Array.from({length: 5}, (_, r) => frameRank(g + power(w, r + 1)));
    const images = t => frames.map(f => coRank(act(t, ...f)).map(mod5));
    for (const x of ordinaryBasis.map(images))
      for (const y of translationBasisRank.map(t => images(translation(t.ls)))) {
        let value = 0;
        for (let r = 0; r < 5; ++r) {
          value += pairRank(x[r], y[r]);
          for (let s = r + 1; s < 5; ++s)
            value += pairRank(x[r], y[s]) + pairRank(y[r], x[s]);
        }
        assert.equal(mod5(value), 0);
        ++ordinaryRestrictedChecks;
      }
  }
  assert.equal(ordinaryRestrictedChecks, restrictedCellsRank.length * 22);
  for(const i of restrictedCellsRank)for(const t of restrictedTailsRank){
    const [g,w,k]=cellsRank[i],cell=[g,reduce(w+t.u),k];
    const bf=coRank(translation(product([cell]))).map((v,j)=>v-oldRank[i][j]);
    if(t.e!==0&&bf.every(v=>v%25===0))zeroBFNonzeroPhase++;
    rBF.push(bf);
    // c^5 agrees through degree 11 with the normal closure of the basic
    // commutator fifth when e != 0; when e = 0 it starts in degree 15.
    // After the outer fifth norm, neither case changes the degree-15 quotient.
    // Verify the literal statement once on the first cell for every label.
    if(i===restrictedCellsRank[0]){
      const z=m15Rank.project(m15Rank.log(m15Rank.fifth(g+power(cell[1],k)+inverse(g))));
      assert(z.every((v,j)=>(v-old15Rank[i][j]+5)%5===0));
    }
    rDegree.push(Array(224).fill(0));
    const d=walkRank(product([cell]));d.m=dataRank[i].m;
    const next=dataRank.slice();next[i]=d;
    const q=(totalRank(next)-5+25)%25;assert.equal(q%5,0);rScore.push(q/5);
  }
  const allBF=[...columnsRank,...rBF];
  assert(allBF.every(c=>c.every(v=>v%5===0)));
  const allBFRows=Array.from({length:20},(_,j)=>allBF.map(c=>c[j]));
  const allSat=saturateAtFiveRank(allBFRows.map(r=>r.map(v=>v/5)));
  const allDegree=[...degreeRank,...rDegree];
  const allDegreeRows=Array.from({length:224},(_,j)=>allDegree.map(c=>c[j]));
  // The restricted reduction controls BF modulo 25.  Transfer it to the
  // low-weight calculation only on the unsaturated (BF/5) mod-5 rows; the
  // 5-saturated rows inspect BF modulo 125 and are retained only as a
  // literal-column audit.
  const allUnsatRows=allBFRows.map(r=>r.map(v=>(v/5%5+5)%5));
  const unsatBase=rankMod5([...allDegreeRows,...allUnsatRows]);
  const unsatScored=rankMod5([
    ...allDegreeRows,...allUnsatRows,[...scoreRank,...rScore]]);
  assert.equal(unsatBase,112);assert.equal(unsatScored,112);
  const allSatRows=allSat.basis.map(r=>r.map(v=>(v%5+5)%5));
  const base=rankMod5([...allDegreeRows,...allSatRows]);
  const scored=rankMod5([...allDegreeRows,...allSatRows,[...scoreRank,...rScore]]);
  restrictedBlockRank = {bf: rBF, degree: rDegree, score: rScore};
  // The BF central extension makes the score at most quadratic in the
  // gamma_3 translation parameter.  Verify that its full second difference
  // (including the diagonal) vanishes on a basis, for both possible
  // commutator phases.  This promotes the basis-column check to arbitrary
  // products and powers of gamma_3 translations.
  let restrictedMixedChecksRank=0;
  const restrictedDatumRank=(i,c)=>{
    const [g,w,k]=cellsRank[i],cell=[g,reduce(w+power(c,5)),k];
    const bf=coRank(translation(product([cell]))).map((v,j)=>v-oldRank[i][j]);
    assert(bf.every(v=>v%5===0));
    const d=walkRank(product([cell]));d.m=dataRank[i].m;
    const next=dataRank.slice();next[i]=d;
    const q=(totalRank(next)-5+25)%25;assert.equal(q%5,0);
    return {bf:bf.map(v=>(v/5%5+5)%5),q:q/5};
  };
  for(const i of restrictedCellsRank)for(const e of [0,1]){
    const prefix=e?c2Rank:'';
    const zero=restrictedDatumRank(i,prefix);
    const one=translationBasisRank.map(t=>restrictedDatumRank(i,reduce(prefix+t.ls)));
    for(let x=0;x<translationBasisRank.length;x++)for(let y=0;y<translationBasisRank.length;y++){
      const xy=restrictedDatumRank(i,reduce(prefix+translationBasisRank[x].ls+translationBasisRank[y].ls));
      assert.equal((xy.q-one[x].q-one[y].q+zero.q+25)%5,0);
      assert(xy.bf.every((v,j)=>(v-one[x].bf[j]-one[y].bf[j]+zero.bf[j]+25)%5===0));
      restrictedMixedChecksRank++;
    }
  }
  console.log('restricted tail closure cells',restrictedCellsRank.length,
    'tails',restrictedTailsRank.length,
    'gamma3 translation basis',translationBasisRank.length,
    'columns',rBF.length,'nonzero-phase zero-BF columns',zeroBFNonzeroPhase,
    'BF/5 rank',rankMod5(rBF.map(c=>c.map(v=>v/5))),
    'degree rank',rankMod5(rDegree),'mixed checks',restrictedMixedChecksRank,
    'ordinary/restricted mixed checks',ordinaryRestrictedChecks,
    'unsaturated ranks',unsatBase,unsatScored,
    'saturated literal ranks',base,scored,
    'score forced',unsatBase===unsatScored);
}

if(process.argv.includes('--uniform-tail')){
  // In the BF37 affine image, gamma_3 is a translation module generated by
  // [a,b,a] and [a,b,b].  From gamma_3 onward, bracketing with a or b is the
  // finite-difference operator (h-1), while brackets of two translations
  // vanish.  Compute the whole lower-central image modulo 25 without
  // enumerating commutator words.
  const subFullRank=(x,y)=>Int32Array.from(x,(a,i)=>a-y[i]);
  const diffFullRank=(v,b)=>subFullRank(act(v,1-b,b,0),v);
  const keyFullRank=v=>coRank(v).map(x=>(x%25+25)%25).join(',');
  const uniqueFullRank=vs=>[...new Map(vs.map(v=>[keyFullRank(v),v])).values()];
  let layerFullRank=[translation(L('aab')),translation(L('abb'))];
  const layerAtRank=new Map([[3,uniqueFullRank(layerFullRank)]]);
  for(let weight=4;weight<=17;weight++){
    layerFullRank=uniqueFullRank(layerFullRank).flatMap(v=>[diffFullRank(v,0),diffFullRank(v,1)]);
    layerFullRank=uniqueFullRank(layerFullRank);layerAtRank.set(weight,layerFullRank);
  }
  const scaledLayerRank=(weight)=>layerAtRank.get(weight).map(v=>{
    const c=coRank(v).map(x=>(x%25+25)%25);assert(c.every(x=>x%5===0));
    return c.map(x=>x/5);
  });
  assert.equal(rankMod5(scaledLayerRank(12)),9);
  for(let weight=13;weight<=16;weight++)
    assert.equal(rankMod5([...scaledLayerRank(12),...scaledLayerRank(weight)]),9);
  assert(layerAtRank.get(17).every(v=>coRank(v).every(x=>x%25===0)));

  // The exact weight-12 Lyndon commutators span the full nine-dimensional
  // gamma_12 translation layer after division by 5.
  const roots12Rank=Array.from({length:1<<12},(_,i)=>(i+(1<<12)).toString(2).slice(1)
    .replaceAll('0','a').replaceAll('1','b')).filter(lyndon).map(s=>[s,L(s)]);
  assert.equal(roots12Rank.length,335);
  const tail12Rank=roots12Rank.map(([s,ls])=>{
    assert.deepEqual(frameRank(ls),[0,0,0]);
    const c=coRank(translation(ls)).map(x=>(x%25+25)%25);
    assert(c.every(x=>x%5===0));return {s,ls,u:c.map(x=>x/5)};
  });
  assert.equal(rankMod5(tail12Rank.map(x=>x.u)),9);
  assert.equal(rankMod5([...tail12Rank.map(x=>x.u),...scaledLayerRank(12)]),9);
  const basis12Rank=[];let basis12DimRank=0;
  for(const t of tail12Rank){
    const next=rankMod5([...basis12Rank.map(x=>x.u),t.u]);
    if(next>basis12DimRank){basis12Rank.push(t);basis12DimRank=next}
  }
  assert.equal(basis12Rank.length,9);

  // At weight >= 12, the degree-14 and degree-15 Magnus changes vanish:
  // the linear norm term raises degree by four and every nonlinear term has
  // degree at least 24.  The BF translation is 5u, so all quadratic area
  // polarizations vanish modulo 25 and score/5 is linear in u.  It therefore
  // suffices to check these nine translation-module basis tails.
  const lowTailMapRank=new Map;
  for(let weight=7;weight<=11;weight++)for(const s of Array.from({length:1<<weight},(_,i)=>(i+(1<<weight)).toString(2).slice(1)
    .replaceAll('0','a').replaceAll('1','b')).filter(lyndon)){
    // Keep the same 129 full-vector classes used by the finite weight-11
    // audit.  Quotienting first would merge twelve harmless duplicates, but
    // retaining them makes this cross-check compare exactly with that audit.
    const v=translation(L(s)),key=v.map(x=>(x%25+25)%25).join(',');
    if(!lowTailMapRank.has(key))lowTailMapRank.set(key,v);
  }
  const lowTailTranslationsRank=[...lowTailMapRank.values()];assert.equal(lowTailTranslationsRank.length,129);
  const bf12ColumnsRank=[],score12Rank=[];let mixed12Rank=0,mixedLow12Rank=0;
  for(let i=7;i<cellsRank.length;i++){
    const [g,w,k]=cellsRank[i];
    const images=basis12Rank.map(({ls})=>Array.from({length:5},(_,r)=>{
      const [a,b,c]=frameRank(g+power(w,r+1));return coRank(act(translation(ls),a,b,c));
    }));
    const lowImages=lowTailTranslationsRank.map(t=>Array.from({length:5},(_,r)=>{
      const [a,b,c]=frameRank(g+power(w,r+1));return coRank(act(t,a,b,c));
    }));
    const mixedValue=(X,Y)=>{
      let mixed=0;
      for(let r=0;r<5;r++){
        mixed+=pairRank(X[r],Y[r]);
        for(let s=r+1;s<5;s++)mixed+=pairRank(X[r],Y[s])+pairRank(Y[r],X[s]);
      }
      return (mixed%25+25)%25;
    };
    for(const X of images)for(const Y of images){
      assert.equal(mixedValue(X,Y),0);mixed12Rank++;
    }
    for(const X of lowImages)for(const Y of images){assert.equal(mixedValue(X,Y),0);mixedLow12Rank++}
    for(const {ls} of basis12Rank){
      const cell=[g,reduce(w+ls),k];
      const bf=coRank(translation(product([cell]))).map((x,j)=>x-oldRank[i][j]);
      assert(bf.every(x=>x%5===0));bf12ColumnsRank.push(bf.map(x=>x/5));
      const d=walkRank(product([cell]));d.m=dataRank[i].m;
      const next=dataRank.slice();next[i]=d;
      const q=(totalRank(next)-5+25)%25;assert.equal(q%5,0);score12Rank.push(q/5);
    }
  }
  assert.equal(mixed12Rank,76*9*9);
  assert.equal(mixedLow12Rank,76*129*9);
  const bf12RowsRank=Array.from({length:20},(_,j)=>bf12ColumnsRank.map(c=>c[j]));
  const bf12DimRank=rankMod5(bf12RowsRank);
  const bfScore12DimRank=rankMod5([...bf12RowsRank,score12Rank]);
  assert.equal(bfScore12DimRank,bf12DimRank);

  // The deep score must be forced by the *same* BF/degree functional as the
  // finite low-weight columns; a rank check on the deep block alone would not
  // establish this compatibility.  Append the nine basis tails to the exact
  // low matrix, resaturate the combined BF row lattice, and check the full
  // row relation again (the deep degree-15 columns are zero by the norm
  // degree shift).
  const combinedBFColumnsRank=[...columnsRank,
    ...bf12ColumnsRank.map(c=>c.map(x=>5*x))];
  const combinedBFRowsRank=Array.from({length:20},(_,j)=>combinedBFColumnsRank.map(c=>c[j]));
  const combinedSatRank=saturateAtFiveRank(combinedBFRowsRank.map(r=>r.map(x=>x/5)));
  assert.equal(rankMod5(combinedSatRank.basis),20);
  const combinedDegreeRowsRank=Array.from({length:224},(_,j)=>[
    ...degreeRank.map(c=>c[j]),...Array(bf12ColumnsRank.length).fill(0)
  ]);
  const combinedScoreRank=[...scoreRank,...score12Rank];
  // The deep-tail reduction controls BF modulo 25, hence (BF/5) modulo 5.
  // Check compatibility on that unsaturated matrix directly.  The separate
  // saturated 123/123 calculation is retained as a stronger audit of the
  // literal columns, but is not used to transfer the deep-tail basis through
  // an unproved BF-mod-125 reduction.
  const combinedUnsatRowsRank=combinedBFRowsRank.map(r=>r.map(x=>(x/5%5+5)%5));
  const combinedUnsatBaseRank=rankMod5([...combinedDegreeRowsRank,...combinedUnsatRowsRank]);
  const combinedUnsatScoredRank=rankMod5([
    ...combinedDegreeRowsRank,...combinedUnsatRowsRank,combinedScoreRank]);
  assert.equal(combinedUnsatBaseRank,112);
  assert.equal(combinedUnsatScoredRank,112);
  if (restrictedBlockRank) {
    const bf = combinedUnsatRowsRank.map((row, i) =>
      [...row, ...restrictedBlockRank.bf.map(column => (column[i] / 5 % 5 + 5) % 5)]);
    const degree = combinedDegreeRowsRank.map((row, i) =>
      [...row, ...restrictedBlockRank.degree.map(column => column[i])]);
    const score = [...combinedScoreRank, ...restrictedBlockRank.score];
    const both = rankMod5([...degree, ...bf]);
    const bothWithScore = rankMod5([...degree, ...bf, score]);
    assert.equal(both, 112);
    assert.equal(bothWithScore, 112);
    console.log('joint ordinary/restricted unsaturated ranks', both, bothWithScore,
      'columns', score.length);
  }
  const combinedSatRowsRank=combinedSatRank.basis.map(r=>r.map(x=>(x%5+5)%5));
  const combinedBaseRank=rankMod5([...combinedDegreeRowsRank,...combinedSatRowsRank]);
  const combinedScoredRank=rankMod5([...combinedDegreeRowsRank,...combinedSatRowsRank,combinedScoreRank]);
  assert.equal(combinedBaseRank,123);assert.equal(combinedScoredRank,123);
  console.log('uniform tail closure: gamma12 BF/5 dimension',9,
    'gamma17 BF vanishes mod 25; weight12 basis',basis12Rank.map(x=>x.s),
    'deep/deep mixed checks',mixed12Rank,'low/deep mixed checks',mixedLow12Rank,
    'BF row rank',bf12DimRank,
    'with score',bfScore12DimRank,'score forced',bf12DimRank===bfScore12DimRank);
  console.log('uniform tail plus weights 7..'+maxWeightRank,
    'columns',combinedBFColumnsRank.length,
    'unsaturated BF/5+degree rank',combinedUnsatBaseRank,
    'with score',combinedUnsatScoredRank,
    '5-saturation steps',combinedSatRank.steps,
    'constraint rank',combinedBaseRank,'with score',combinedScoredRank,
    'score forced',combinedBaseRank===combinedScoredRank);
}

}

const source = fs.readFileSync(path.join(__dirname, 'JointProduct.cjs'), 'utf8');
const marker = '\nfreeAndAffine();';
const cut = source.lastIndexOf(marker);
if (cut < 0) throw Error('JointProduct.cjs final-call marker not found');
const run = new Function('require', 'process', 'console', '__dirname',
  source.slice(0, cut) + '\n(' + heavyRootLattice.toString() + ')();');
run(require, process, console, __dirname);
