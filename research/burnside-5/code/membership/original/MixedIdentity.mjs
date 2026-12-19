// Burnside-Membership/MixedIdentity.mjs
// Exact free-group certificate for an identity in J = <A,A^s>.
import assert from 'node:assert/strict';
const {mul,power,inv,bracket}=await import(process.argv[2]||'./Pair.mjs');
const flip=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
function reduce(w) {
  const s=[];
  for(const z of w)if(s.at(-1)===flip(z))s.pop();else s.push(z);
  return s.join('');
}
function norm(r,k) {
  const abc='abcdeABCDE';
  let w='';
  for(let i=0;i<5;i++)for(const t of r){
    const j=abc.indexOf(t);
    assert(j>=0);
    w+=abc[(j+i*k)%5+(j<5?0:5)];
  }
  return w;
}
// The ten extra symbols e,...,n denote norms in the row x_i=x^{y^i}.
// Row letters a,b,c,d,e below stand for x_0,...,x_4, respectively.
const norms=[['daE',1],['ACb',1],['Cae',2],['aCb',2],['ECB',1],['C',2],['adB',1],['CAb',1],['Ba',1],['Abc',2]];
const words=['a','b','Cac','Cbc',...norms.map(([r,k])=>norm(r,k))];
const proof='BanAiabAkaDAkaDCdAJcdAKaEDcdAKadAKaBAIDAhMBadafAbaCgDclACgafAba';
const expanded=[...proof].map(t=>{
  const z=words[t.toLowerCase().charCodeAt(0)-97];
  return t<'a'?flip(z):z;
}).join('');
assert.equal(expanded.length,318);
assert.equal(reduce(expanded),'');
// Removing the norms gives a cyclic rotation of the asserted relation.
// Now the four letters denote u,v,u^s,v^s with (u,v,s)=(x_0,x_1,x_2).
const row=reduce(proof.replace(/[e-nE-N]/g,''));
const relation='bDDCdAccddBADABadbaCDcACbaBa';
assert.equal(row.slice(2)+row.slice(0,2),relation);
assert.equal(reduce(relation.replace(/[aAbB]/g,'')),'DDCdccddCD');
const x=[1],y=[2],conj=(a,b)=>mul(inv(b),a,b);
const u=x,v=conj(x,y),s=conj(x,power(y,2));
const letters={a:u,b:v,c:conj(u,s),d:conj(v,s)};
for(const [k,g] of Object.entries(letters))letters[k.toUpperCase()]=inv(g);
assert.deepEqual(mul(...[...relation].map(z=>letters[z])),[]);
console.log('Verified the 318-letter free reduction, mixed identity and R image.');
