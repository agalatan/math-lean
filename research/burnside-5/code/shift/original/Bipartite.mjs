// Burnside-Shift/Bipartite.mjs
// Conditional on infinitude and the Syllable8.mjs and Ten.mjs lemmas.
// A is the adjacency matrix of the bipartite graph of right cosets.
// p_j(A) counts nonbacktracking walks of length j. At each vertex
// their diagonal counts up to length ten are 1,0,...,0,5*16.
// A closed walk of length ten has no tail by the shorter exclusions.
// It specifies its first edge (5 choices) and the turn exponents at
// the 10 vertices, a cyclic alternating relation (16 fifth powers).
import assert from 'node:assert/strict';
const p = [[1n],[0n,1n]];
const times = (a,b) => {
  const c = Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return c;
};
for(let j=2;j<=10;j++) {
  p[j]=[0n,...p[j-1]];
  for(let i=0;i<p[j-2].length;i++)p[j][i]-=(j===2?5n:4n)*p[j-2][i];
}
const moments=[];
for(let j=0;j<=10;j++){
  const diagonal = j===0 ? 1n : j===10 ? 5n*16n : 0n;
  assert.equal(p[j][j],1n);
  moments.push(diagonal-p[j].slice(0,j).reduce((s,c,i)=>s+c*moments[i],0n));
}
assert.deepEqual(moments,[1n,0n,5n,0n,45n,0n,485n,0n,5725n,0n,71525n]);
console.log('Adjacency moments',moments.map(Number));
// If L+(a/b)1 >= 0, g(A) = 3b A^2 - 22b A + 35b+a >= 0.
// The same holds for g(-A) by bipartiteness. Their product is
// positive. Test on A(v A^2-u) delta_o using exact integers.
function test(a,b,u,v,expected) {
  const g=[35n*b+a,-22n*b,3n*b], rev=[g[0],-g[1],g[2]];
  const h=[0n,-u,0n,v];
  const q=times(times(g,rev),times(h,h));
  assert.equal(q.length,moments.length);
  const diagonal=q.reduce((s,c,i)=>s+c*moments[i],0n);
  assert.equal(diagonal,expected);
  assert(diagonal<0n);
  console.log('shift '+a+'/'+b+', vector A('+v+' A^2-'+u+') delta_o, expectation '+diagonal+'/'+(b*b));
}
test(49n,10n,7n,2n,-32075n);
test(1255n,256n,69n,20n,-425515n);
test(245117219n,50000000n,431n,125n,-5577031637749020n);
// Integral column sharper test. Variable X here is squared adjacency.
// D = X Q^2 + H (s-X) (X-r)^2 (X-u)^2 / 9. Use common denominator.
const a=492473n,b=100000n,r=369n,u=15n,v=100n
const beta=6n*(35n*b+a)-484n*b
const sn=60n*9n*b*v+beta*v-18n*b*(r+u),sd=9n*b*v
assert(sn>=25n*sd)
const H=[(35n*b+a)**2n,beta*b,9n*b*b]
const scale=9n*b*b*sd*v**4n
const R=[-r,v],U=[-u,v],Q=[-584n,261n,-30n,1n]
const addend=[H,[sn,-sd],R,R,U,U].reduce(times)
const D=times([0n,scale],times(Q,Q)).map((c,i)=>c+addend[i])
assert.equal(D[7],0n)
assert.equal(D[6],0n)
assert.deepEqual(p[7].map((c,i)=>c-5n*(p[5][i]??0n)),Q.flatMap(c=>[0n,c]))
const upper=D.slice(0,6).reduce((sum,c,i)=>sum+c*moments[2*i],0n)
const lower=5n*4n**6n-5n*5n*4n**4n
assert.equal(lower,14080n)
assert(upper<14078n*scale)
function gcd(x,y){return y?gcd(y,x%y):x}
function show(m,n){const d=gcd(m,n);return (m/d)+'/'+(n/d)}
console.log('shift',show(a,b),'s',show(sn,sd),'upper',show(upper,scale),'lower',String(lower))
// Obstruction to reaching 5 with just these moments and this column.
const atoms=[0n,3n,4n,11n,16n,25n], weights=[934479n,749700n,986700n,1017900n,94325n,676n]
const avg=f=>atoms.reduce((s,x,i)=>s+weights[i]*f(x),0n)
for(const x of atoms)assert((9n*x-100n)*(x-16n)>=0n)
for(let i=0;i<6;i++)assert.equal(avg(x=>x**BigInt(i)),3783780n*moments[2*i])
assert.equal(avg(x=>x*(x**3n-30n*x*x+261n*x-584n)**2n),3783780n*39040n)
// At a hypothetical shift of 5, use the number J of primitive 12-turn lists.
p[11]=[0n,...p[10]]
p[12]=[]
for(let j=11;j<=12;j++){
 p[j]=[0n,...p[j-1]]
 for(let i=0;i<p[j-2].length;i++)p[j][i]-=4n*p[j-2][i]
}
const m12=240n-p[12].slice(0,12).reduce((s,c,i)=>s+c*(moments[i]??0n),0n)
assert.equal(m12,929805n)
const M=[1n,5n,45n,485n,5725n,71525n,m12]
const h5=[1600n,-244n,9n],f=[11n,-25n,5n],j=[-18n,5n]
for(const [u,v] of [[times(h5,times(f,f)),-658415n],[times(times(h5,[0n,25n,-1n]),times(j,j)),2676560n]]){
 assert.equal(u.reduce((s,c,i)=>s+c*M[i],0n),v)
 assert.equal(u[6]*5n,v<0n?1125n:-1125n)
}
console.log('At 5 the moment test admits rational weights. A graph would require 588 <= J <= 2376.')
