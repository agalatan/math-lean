// targets.mjs
// Generate the test words in Section 3.3. Uppercase denotes inverse.
// No reductions use additional identities of the restricted quotient.
import assert from "node:assert/strict";
const letters="xXyY";
const inv=w=>[...w].reverse().map(l=>letters[letters.indexOf(l)^1]).join("");
function red(w) {
  const s=[];
  for(const l of w) {
    const n=letters.indexOf(l), g=n>>1, a=n&1?4:1;
    assert(n>=0);
    if(s.length && s.at(-1)[0]===g) {
      s.at(-1)[1]=(s.at(-1)[1]+a)%5;
      if(!s.at(-1)[1]) s.pop();
    } else s.push([g,a]);
  }
  return s.map(([g,a])=>letters[2*g+(a>2?1:0)].repeat(Math.min(a,5-a))).join("");
}
const conjugate=(u,v)=>red(inv(v)+u+v);
const comm=(a,...rest)=>rest.reduce((u,v)=>red(inv(u)+conjugate(u,v)),a);
const x="x", y="y", b=conjugate(x,y), u=conjugate(x,"yy");
const c=comm(x,y), T=comm(c,conjugate(c,x)), g=red(conjugate(c,y)+inv(c));
assert.equal(g,red(inv(b)+u+inv(b)+x));
const W=comm(T,g);
const defs={a:x,x,y,b,u,c,T,g,W,y1:conjugate(y,x),y2:conjugate(y,"xx")};
const tests=[];
function add(...suffix) {
  const symbols=["W",...suffix];
  const word=comm(...symbols.map(s=>defs[s]));
  tests.push({bracket:"["+symbols.join(",")+"]",word,length:word.length});
}
for(const k of ["y","y1","y2"]) add("g",k);
for(const k of ["c","g"]) add("c",k);
for(const [i,j] of [["a","a"],["a","c"],["c","a"]]) for(const k of ["a","c","g"]) add(i,j,k);
for(const k of ["x","y"]) add("a","g",k);
assert.equal(tests.length,16);
assert.equal(new Set(tests.map(t=>t.word)).size,16);
const orbit = new Set();
const E=comm(c,x), H=comm(c,y);
for(let n=0;n<3125;n++) {
  let v="", r=n;
  for(const z of [E,H,c,x,y]) { v+=z.repeat(r%5); r=Math.floor(r/5); }
  orbit.add(conjugate(W,v));
}
assert.equal(orbit.size,3125);
console.log(JSON.stringify({notation:"X and Y are inverses of x and y. Left-normed brackets use [a,b]=a^-1 b^-1 a b. Words are reduced in C5 * C5.",defs,tests},null,2));
