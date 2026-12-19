// codex-8e3d, #147. S77–S79 in TWOCOPY.md.
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {rows} from '../../tools/hww.mjs';
import {M,N,comm,conj,mul,inv,power,normal,flag,key,tail} from './alternatingRows.mjs';

const flip={a:'A',A:'a',b:'B',B:'b'};
const iv=s=>[...s].reverse().map(c=>flip[c]).join('');
function prod(...args){
  const out=[];
  for(const s of args) for(const c of s){
    if(flip[c]===out.at(-1))out.pop();else out.push(c);
  }
  return out.join('');
}
function cyclic(s){
  while(s.length&&s[0]===flip[s.at(-1)])s=s.slice(1,-1);
  return s;
}
const by=(a,b)=>prod(iv(b),a,b);
const cm=(a,b)=>prod(iv(a),by(a,b));
const unit=()=>power(M,0);
const value={a:M,b:N,A:inv(M),B:inv(N)};
const ev=s=>[...s].reduce((z,l)=>mul(z,value[l]),unit());
const m='a',n='b',g='BBa',A=cm(m,by('aa',n)),I=cm(A,g),Z=cm(A,by(A,n));
const u='AbabABaaBAABa',v='bAABAbbABBAABa',q=prod(u,iv(v));
const W=prod(iv(Z),by(I,u),iv(by(I,v)));
assert.equal(W.length,124);
assert.equal(cyclic(W),W);
assert.deepEqual(ev(W),unit());
const B=cm(by('A','bb'),by('AA','b')),D=prod(iv(B),A),h='BaaBa';
assert.equal(prod(q,by(D,h)),'AbaaaaaBa');

// Re-mark m=a^-1 t^2, n=a. Push t to the right, using t^5=1.
function row(s){
  const out=[];
  let k=0;
  for(const x of s){
    for(const c of {a:'Att',A:'TTa',b:'a',B:'A'}[x]){
      if(c==='t') k++;
      else if(c==='T') k--;
      else {
        const l=2*((-k%5+5)%5)+Number(c==='A');
        if(out.at(-1)===(l^1))out.pop();else out.push(l);
      }
    }
  }
  return [out.map(l=>'aAbBcCdDeE'[l]).join(''),k];
}
assert.deepEqual(row(q),['caCABBBCA',10]);
const t=power(mul(N,M),3),b=conj(N,t),c=conj(N,power(t,2));
assert.deepEqual([c,N,inv(c),inv(N),power(b,2),inv(c),inv(N)].reduce(mul,unit()),ev(q));

const pivot=[4,6,7,...tail(9)];
for(const words of [[q],[A],[q,A]])assert.deepEqual(flag(normal(words.map(ev))),pivot);
const basis=normal([ev(A)]);
const derived=basis.flatMap((x,j)=>basis.slice(0,j).map(y=>comm(x,y)));
const second=[15,19,20,23,24,25,26,29,30,31,32,33,34];
const C=cm(I,q), H=cm(A,by(A,m)), L=cm(I,by(A,m));
for(const w of [Z,C,L])assert.deepEqual(flag(normal([ev(w)])),second);
assert.deepEqual(flag(normal(derived)),second);
assert.deepEqual(flag(normal([...derived,...[Z,C,H,L].map(ev)])),second);
console.log('normal closure pivots',pivot.join(','),'derived',second.join(','));

assert.equal(process.argv.length,3,'pass a fresh filename for the path input');
const data=[rows.length,...rows.map(([[j,i],w])=>[j,i,w.length,...w].join(' ')),W];
for(let i=0;i<=W.length;i++)data.push(key(ev(W.slice(0,i))));
writeFileSync(process.argv[2],data.join('\n')+'\n',{flag:'wx'});
console.log('discrepancy',W);
