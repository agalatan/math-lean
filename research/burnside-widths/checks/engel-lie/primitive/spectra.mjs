// primitive/spectra.mjs
// Exact enumeration with exponents modulo 5. No dependencies.
import assert from 'node:assert/strict';
const F = [0,1,2,3,4], mod = i => (i%5+5)%5;
const times = (a,m) => a.map(j=>mod(m*j)).sort();
const normalized = a => F.slice(1).every(m=>times(a,m).join('')>=a.join(''));
const repeated = a => new Set(a).size < a.length;
function spectra(d,prefix=[]) {
  if(prefix.length===d) return prefix.at(-1)>0 && mod(prefix.reduce((a,b)=>a+b))===0 ? [prefix] : [];
  return F.filter(i=>i>=(prefix.at(-1)??0)).flatMap(i=>spectra(d,[...prefix,i]));
}
function lists(a,n) {
  if(!n)return [[]];
  return lists(a,n-1).flatMap(l=>a.map(v=>[...l,v]));
}
function vanishes(line,k) {
  const cnt = [0,0,0,0,0];
  for(const a of F)for(const e of line[a])cnt[mod(e-a*k)]++;
  return cnt.every(c=>c===line[0].length);
}
function ok(line,spec){
  return F.every(k=>spec.includes(k)||vanishes(line,k));
}
const neg = line => F.map(i=>times(line[mod(-i)],-1));
for(const d of [2,3,4]){
  const L=spectra(d), tails=lists(L,4);
  const types=L.filter(a=>normalized(a));
  for(const X of types)for(const Y of types){
    if(d===4&&!repeated(Y)&&repeated(X))continue;
    if((d<4||repeated(X))&&X.join('')>Y.join(''))continue;
    const rows=b=>tails.map(r=>[times(Y,b),...r]).filter(row=>ok(row,X));
    const P=rows(1), Q=rows(2);
    let count=0;
    // If X has simple spectrum (dimension 4), filter using the
    // Fourier coefficients of tr((X^a Y^b)^2).
    const zpow = k => F.map(i=> +(mod(k)===i));
    const sum = (...args) => F.map(i=>args.reduce((s,v)=>s+v[i],0));
    const negv = x => x.map(a=>-a);
    const mul = (v,w) => F.map(i=>F.reduce((s,j)=>s+v[j]*w[mod(i-j)],0));
    const key = v => v.slice(1).map(a=>a-v[0]).join(',');
    const equal = (u,v) => key(u)===key(v);
    function stages(row) {
      function fourier(j,k) {
        return sum(...F.flatMap(a=>row[a].map(e=>zpow(k*e-j*a))));
      }
      const diag=F.map(i=>fourier(i,1)); // 5 (Y^b)_ii
      const sq=diag.map(c=>mul(c,c));
      const extra=F.map(h=>mul(zpow(0).map(v=>5*v),fourier(h,2)));
      const want=sq.map(c=>sum(c,c)); // 50 times partial sum
      for(const i of X)extra[2*i%5]=sum(extra[2*i%5],negv(sq[i]));
      for(const i of X)for(const j of X)if(i!==j && i+j!==5)
        want[i]=sum(want[i],extra[(i+j)%5]);
      return {want, diag:diag.map(c=>c.map(v=>10*v))};
    }
    function compatible(u,v) {
      for(const i of [1,2])if(!equal(sum(u[i],v[5-i]),sum(v[i],u[5-i])))return false;
      return true;
    }
    const simple=d===4&&!repeated(X);
    const prepare=row=>simple?{row,...stages(row)}:{row};
    const R=P.map(prepare), T=Q.map(prepare);
    for(const p of R)for(const q of T){
      if(simple&&(!compatible(p.want,q.diag)||!compatible(q.want,p.diag.map(c=>F.map(i=>c[mod(-i)])))))continue;
      const M=[F.map(i=>times(X,i)),p.row,q.row,neg(q.row),neg(p.row)];
      if(!F.every(i=>ok(M.map(row=>row[i]),Y)))continue;
      count++;
      for(const r of F)for(const s of F){
        const c = [0,0,0,0,0];
        for(const a of F)for(const b of F)for(const e of M[b][a])c[mod(e-a*r-b*s)]++;
        assert(c.slice(1).every(v=>v===c[1]));
        assert(c[0]>=c[1] && (c[0]-c[1])%25===0);
      }
    }
    console.log(d,X.join(''),Y.join(''),P.length,Q.length,count);
  }
}
