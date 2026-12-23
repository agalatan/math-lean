// research/burnside-star/rank/HeavyRootLattice.cjs
// codex-2127, #781. Exact BF37 saturation and heavy-root lift audit.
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
assert.equal(q.status,0,q.stderr);
const smithRank=JSON.parse(q.stdout);
assert.equal(smithRank.rank,20);
assert.deepEqual(smithRank.vals,[...Array(8).fill(1),...Array(12).fill(2)]);
console.log('BF37 exact root-change matrix',rowsRank.length,'x',rowsRank[0].length,
  'rank_Q',smithRank.rank,'rank_F5',rankMod5(rowsRank),
  'rank_div5_F5',rankMod5(rowsRank.map(r=>r.map(x=>x/5))),
  'gcd entries',rowsRank.flat().reduce((a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)},0),
  'Smith v5',smithRank.vals,'Smith diag',smithRank.diag);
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

}

const source = fs.readFileSync(path.join(__dirname, 'JointProduct.cjs'), 'utf8');
const marker = '\nfreeAndAffine();';
const cut = source.lastIndexOf(marker);
if (cut < 0) throw Error('JointProduct.cjs final-call marker not found');
const run = new Function('require', 'process', 'console', '__dirname',
  source.slice(0, cut) + '\n(' + heavyRootLattice.toString() + ')();');
run(require, process, console, __dirname);
