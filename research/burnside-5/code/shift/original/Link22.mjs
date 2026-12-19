// Burnside-Shift/Link22.mjs
import assert from 'node:assert/strict'
import fs from 'node:fs'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w){
  const stack=[]
  for(const z of w)if(stack.at(-1)===inv(z))stack.pop();else stack.push(z)
  return stack.join('')
}
const comm=(a,b)=>reduce(inv(a)+inv(b)+a+b)
const p=comm('y','x'),q=comm(p,'x')
const mark=[ 'y',comm(p,'y'), ...[2,3,4].map(i=>reduce('X'.repeat(i)+q+'x'.repeat(i))) ]
const expand=w=>{
  assert.equal(typeof w,'string')
  assert(/^[abcdeABCDE]*$/.test(w))
  return reduce([...w].map(c=>{const z=mark['abcde'.indexOf(c.toLowerCase())];return c>='a'?z:inv(z)}).join(''))
}
const X=q, Y=reduce('X'+q+'x')
const z=(w,i)=>reduce(i<0?inv(w).repeat(-i):w.repeat(i))
const conjugate=(g,r)=>reduce(g+r+inv(g))
function proof(a,b,rr){
  a=reduce(a);b=reduce(b);rr=rr.map(reduce)
  assert.equal(reduce(a+inv(b)),reduce(rr.map(r=>r.repeat(5)).join('')))
  return {a,b,rr}
}
function cat(...l){
  return l.reduce(({a,b,rr},u)=>proof(a+u.a,b+u.b,[...rr,...u.rr.map(r=>conjugate(b,r))]),proof('','',[]))
}
function back({a,b,rr}){return proof(b,a,rr.slice().reverse().map(inv))}
function star({a,b,rr}){return proof(inv(a),inv(b),back({a,b,rr}).rr.map(r=>conjugate(inv(a),r)))}
function P(i){
  const m=(i+2)%5-2
  const p=inv(['c','d','e'].map(c=>z(c,m)).join(''))
  // q^m (q^x)^m c^m d^m e^m = (q^m x^-1)^5 x^5.
  const tail=back(proof(z(X,m)+z(Y,m),expand(p),m?[z(q,m)+'X','x']:[]))
  const n=(i-m)/5
  return proof(expand(p),z(X,i)+z(Y,i),[...tail.rr,...Array(n).fill(inv(X)),...Array(n).fill(conjugate(z(X,i),inv(Y)))])
}
const eq=cat(...[0,-2,1,-1,2].flatMap(i=>[P(i+1),star(P(i))]))
// The two X^3 bridges differ from X^(-2) by X^5.
const r=X+Y+z(X,-2)
const rel=proof(eq.a,'',[...eq.rr,conjugate(z(r,2),X),conjugate(z(r,4),X),r])
const t='EDCedCDDEEEEDDCdeCDeddccccddee'
assert.equal(rel.a,expand(t))
const a='ddCdd', b='EdcEDcddEddcDEcdE'
const s=a+inv(b), u=t.replace('EEEE','e').replace('cccc','C')
const changes=proof(expand(t),expand(u),[conjugate(expand('EDCedCDD'),expand('E')),conjugate(expand('EDCedCDDeDDCdeCDedd'),expand('c'))])
const k=u.indexOf('ddCdd')
assert.equal(reduce(u.slice(k)+u.slice(0,k)),s)
const final=proof(expand(s),'',[...back(changes).rr,...rel.rr].map(r=>conjugate(inv(expand(u.slice(0,k))),r)))
const roots=final.rr.slice()
for(let i=0;i<roots.length-1;)if(roots[i]===inv(roots[i+1])){roots.splice(i,2);i=Math.max(0,i-1)}else i++
proof(expand(s),'',roots)
console.log(a,b,roots.length)
if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify({denom:'3',shift:'16',factors:[['1',[['','20'],...['c','d'].flatMap(c=>[c,c+c,inv(c),inv(c+c)].map(w=>[w,'-3']))]]],equalities:[[a,b,roots]]},null,2)+'\n')
