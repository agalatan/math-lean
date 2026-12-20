// codex-8e3d · #158. Cyclic relators, Nielsen markings and two-use obstruction.
import assert from 'node:assert/strict';
import {M,N,gen,comm,conj,mul,inv,power,normal,flag,tail} from './alternatingRows.mjs';

// Here (M,N) mark (g,s), with t = g^-1 s^-1.
const t = inv(mul(N,M)), cyc = [[M,N],[N,t],[t,M]];
const I = cyc.map(([x,y])=>{
  const m = mul(power(y,3),x), n = inv(y);
  return comm(comm(m,power(conj(m,n),2)),x);
});
const F = [0,1,2,3,4], nz = F.slice(1), recip = [0,1,3,2,4];
assert.deepEqual(flag(normal(I)),tail(6));
let lower = normal([M,N]);
for(const first of [1,3,4,6,9,11,15,19,23]){
  assert.deepEqual(flag(lower),tail(first));
  lower=normal(lower.flatMap(v=>[comm(v,M),comm(v,N)]));
}
// Invert the fourth-layer basis matrix and keep one lift of each marking.
const coeff = new Map();
for(const a of F)for(const b of F)for(const c of F){
  const k=[6,7,8].map(i=>(a*I[0][i]+b*I[1][i]+c*I[2][i])%5).join('');
  coeff.set(k,[a,b,c]);
}
assert.equal(coeff.size,125);
const marks = new Map(), add = (x,y)=>{
  const k=[x[1],x[2],y[1],y[2]].join('');
  if(!marks.has(k))marks.set(k,[x,y]);
};
add(M,N);
for(const [x,y] of marks.values()){
  add(x,mul(x,y)); add(y,inv(x)); add(inv(x),y);
}
assert.equal(marks.size,240);

const basis=Array.from({length:13},(_,i)=>gen(i+6));
for(const a of basis)for(const b of basis)assert(!comm(a,b).slice(1,19).some(Boolean));
const digits=v=>v.slice(6,19).join('');
const orbits=I.map(a=>{
  const o = new Map([[digits(a),a]]);
  for(const u of o.values())for(const b of [M,N]){
    const v=conj(u,b);
    if(!o.has(digits(v)))o.set(digits(v),v);
  }
  assert.equal(o.size,3125);
  return o;
});
// At degree eight each conjugator can vary by any element of gamma_4.
// Its effect is central and depends only on the fourth-degree coordinates.
function shifts(u){
  const [a,b,c]=[6,7,8].map(i=>comm(u,gen(i)));
  const out=new Set();
  for(const x of F)for(const y of F)for(const z of F)
    out.add([19,20,21,22].map(k=>(x*a[k]+y*b[k]+z*c[k])%5).join(''));
  return out;
}
const correction=I.map(shifts);
// Coordinates 6..14 determine the prefix modulo gamma_7. Test the last
// four entries only when the prefix can occur.
const blocks=orbits.map(o=>{
  const groups=new Map();
  for(const u of o.values()){
    const k=digits(u).slice(0,9);
    if(!groups.has(k))groups.set(k,[]);
    groups.get(k).push(u);
  }
  assert.equal(groups.size,125);
  return groups;
});
let checked=0,pairs=0,last=0,adj=0,full=0,counts=[0,0,0],reached=0;
function test(v,adjacent){
  assert(!v.slice(1,6).some(Boolean));
  const cf=coeff.get(v.slice(6,9).join(''));
  const [i,j,k]=[0,1,2].filter(l=>cf[l]);
  assert(i!==undefined);
  if(adjacent)assert(j!==undefined && k===undefined);
  else assert(j===undefined || k!==undefined);
  if(k!==undefined){full++;return;}
  if(j===undefined)counts[i]++;else adj++;
  // Cyclic symmetry reduces single-orbit tests to the first orbit.
  if(j===undefined && i!==0)return;
  if(!adjacent)checked++;
  const weights=j===undefined
    ? nz.filter(a=>a!==cf[i]).map(a=>[a,(5+cf[i]-a)%5])
    : [[cf[i],cf[j]]];
  let hit=false;
  for(const [a,b] of weights)for(const group of blocks[i].values()){
    let prefix='';
    for(let n=6;n<=14;n++)prefix+=((20+v[n]-a*group[0][n])*recip[b])%5;
    if(!blocks[j??i].has(prefix))continue;
    // No adjacent case (two different orbits) matches even this prefix.
    assert.equal(j,undefined);
    for(const u of group){
      let key=prefix;
      for(let n=15;n<=18;n++)key+=((20+v[n]-a*u[n])*recip[b])%5;
      const w=orbits[i].get(key);
      if(!w)continue;
      hit=true; pairs++;
      const d=mul(inv(mul(power(u,a),power(w,b))),v);
      assert(!d.slice(1,19).some(Boolean));
      if(correction[i].has(d.slice(19,23).join('')))last++;
    }
  }
  if(hit)reached++;
}
for(const [x,y] of marks.values())for(const i of nz){
  test(comm(x,conj(x,power(conj(x,y),i))),true);
  for(const j of nz)if(j!==i)for(const s of nz){
    const r=(5-j*s*recip[i]%5)%5;
    test(comm(x,mul(power(conj(x,power(y,i)),r),power(conj(x,power(y,j)),s))),false);
  }
}
console.log({adj,full,counts,checked,reached,pairs,last});
assert.deepEqual([adj,full,counts],[960,9216,[768,768,768]]);
assert.deepEqual([checked,reached,pairs,last],[768,8,3000,0]);

// S95. Find actual three-factor identities in R and re-evaluate them.
function witness(target, expected) {
  const c=coeff.get(target.slice(6,9).join(''));
  assert.equal(c.join(''),expected);
  // Enumerate possible fourth-through-sixth degree matches before degree seven.
  for(const a of blocks[0].values())for(const b of blocks[1].values()){
    let prefix='';
    function digit(x,y,j){
      return ((40+target[j]-c[0]*x[j]-c[1]*y[j])*recip[c[2]])%5;
    }
    for(let j=6;j<15;j++)prefix+=digit(a[0],b[0],j);
    if(!blocks[2].has(prefix))continue;
    for(const x of a)for(const y of b){
      let k=prefix;
      for(let j=15;j<19;j++)k+=digit(x,y,j);
      const z=orbits[2].get(k);
      if(!z)continue;
      const factors=[x,y,z].map((u,i)=>power(u,c[i]));
      const delta=mul(inv(factors.reduce(mul)),target);
      assert(!delta.slice(1,19).some(Boolean));
      // Try changing each conjugator by an element of gamma_4.
      // Linear elimination is only a way to propose witnesses.
      const pivots=[];
      function eliminate(row){
        for(let j=0;j<16;j++)if(row[j]){
          if(!pivots[j]){
            pivots[j]=row.map(d=>(d*recip[row[j]])%5);
            return false;
          }
          row=row.map((d,l)=>(d+(5-row[j])*pivots[j][l])%5);
        }
        return row.slice(16);
      }
      const coordinates=u=>Array.from(u.slice(19));
      for(const [i,u] of factors.entries())for(const [j,g] of basis.entries()){
        const unit=Array(39).fill(0);
        unit[13*i+j]=1;
        eliminate(coordinates(comm(u,g)).concat(unit));
      }
      const sol=eliminate(coordinates(delta).concat(Array(39).fill(0)));
      if(!sol)continue;
      const adjusted=factors.map((u,i)=>{
        const h=basis.map((g,j)=>power(g,(5-sol[13*i+j])%5)).reduce(mul);
        return conj(u,h);
      });
      // All 34 coordinates. No linearity assumption on corrections is needed.
      assert.deepEqual(adjusted.reduce(mul),target);
      return;
    }
  }
  assert.fail('No witness for '+expected);
}
const row=n=>conj(M,power(N,n));
witness([inv(M),inv(M),inv(row(1)),row(4),row(4),row(3)].reduce(mul),'214');
const alphabet={g:M,s:N,t,G:inv(M),S:inv(N),T:inv(t)};
function evaluate(w){return Array.from(w,l=>alphabet[l]).reduce(mul);}
for(const [w,c] of [['sTstG','334'],['SgSGt','122']]){
  const rho=Array.from(w,l=>'stgSTG'['gstGST'.indexOf(l)]).join('');
  witness(mul(evaluate(rho),inv(evaluate(w+'G'))),c);
}
for(const w of ['GGTgSSGsTTSt','GGsTSStGTTgS'])witness(evaluate(w),'333');
console.log('Full finite witnesses for all five S95 targets');
