// research/burnside-factors/PartnerCollision.mjs
// codex-2127, #671. Locate the 24 collisions and check literal free-group corrections.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const inv = w => [...w].reverse().map(c => c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('');
const free = w => {
  const s=[];
  for(const a of w) {
    if(s.length && inv(s.at(-1))===a) s.pop();
    else s.push(a);
  }
  return s.join('');
};
const conj = (p,w) => p+w+inv(p);
const syllables = w => w.match(/x+|X+|y+|Y+/g) ?? [];
const mod = n => (n%5+5)%5;
const exp = s => mod(s.length*(s[0]===s[0].toLowerCase()?1:-1));
const name = w => syllables(w).map(s=>s[0].toLowerCase()+exp(s)).join('');
// Remove x^±5 or y^±5 with the preceding prefix as conjugator.
// For an identity in D the input must freely equal this product of fifths.
function reduce(w) {
  let s='', list='';
  for(const a of w){
    if(s.length && s.at(-1)===inv(a))s=s.slice(0,-1);
    else s+=a;
    if(s.endsWith(a.repeat(5))){
      s=s.slice(0,-5);
      list+=conj(s,a.repeat(5));
    }
  }
  assert.equal(free(w),free(list+s));
  return s;
}
function coordinates(w) {
  let x=0,y=0,z=0;
  for(const a of w){
    if(a==='x'||a==='X')x=mod(x+(a==='x'?1:-1));
    else {const b=a==='y'?1:-1; y=mod(y+b); z=mod(z+x*b);}
  }
  return [x,y,z];
}
const sites=new Set(), labels=new Set();
for(const i of [1,2])for(const j of [1,2,3,4])for(const k of [1,2,3,4])if(j!==k){
  const x='x'.repeat(i), y='y'.repeat(j), Y='y'.repeat(k);
  const t=x+y, g=t+x+Y, p=g.repeat(2), q=inv(g.repeat(3));
  const a=reduce(conj(p,t)), b=reduce(conj(Y+q,t));
  for(const v of [a,b])assert.equal(syllables(v).length,17);
  const h=g.repeat(5)+inv(Y);
  assert.equal(reduce(conj(h,b.repeat(5))+inv(a.repeat(5))),'');
  assert.equal(reduce(conj(h,b)+inv(a)),'');
  const label=coordinates(p);
  assert.deepEqual(label,coordinates(q));
  assert.deepEqual(label,[mod(4*i),mod(2*(j+k)),mod(i*(4*j+6*k))]);
  sites.add(name(g));labels.add([i,j,label[2]].join(','));
}
assert.equal(sites.size,24);assert.equal(labels.size,24);
if(process.argv[2]){
  const log=readFileSync(process.argv[2],'utf8').trim().split('\n');
  const found=log.filter(l=>l.startsWith('loss ')).map(l=>{
    const m=/^loss root=(\w+) cyclic=4 defect=1$/.exec(l);
    assert.ok(m);return m[1];
  });
  assert.equal(found.length,24);assert.deepEqual(new Set(found),sites);
}
console.log('24 conjugations, normalized lengths 17, distinct projected labels, exact free replay OK');
