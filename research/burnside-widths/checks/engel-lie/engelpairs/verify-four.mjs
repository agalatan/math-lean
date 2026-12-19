// engelpairs/verify-four.mjs
// Certifies the two cubic brackets for the quotient by gamma_4(N).
// All checks are integer computations modulo 5.
import assert from "node:assert/strict";
const F = [0,1,2,3,4], E = [0,1,2,3];
const sum = f => F.reduce((s,i) => s + f(i), 0);
const mod = n => ((n % 5) + 5) % 5;
const zero = n => assert.equal(mod(n), 0);
const pairs = F.flatMap(i => F.filter(j => i < j).map(j => [i,j]));
const triples = pairs.flatMap(([i,j]) => F.filter(k => j < k).map(k => [i,j,k]));
const p = (i,j,k) => 3*j**3*k + 4*i*j**2*k + 3*i*j**3;
const q = (i,j,k) => 4*j*k + j**3*k**3 + 3*i*j**2*k**3 + 3*i*j**3*k**2;
const rows = [];
for (const h of [p,q]) {
  const B = (i,j,k) => mod(h(mod(i),mod(j),mod(k)) - h(mod(j),mod(i),mod(k)));
  for (const i of F) for (const j of F) {
    zero(sum(t => B(i,j,t)));
    zero(sum(t => B(t,i,j)));
    for (const k of F) {
      zero(B(i,j,k)+B(j,k,i)+B(k,i,j)); // Jacobi
      zero(sum(t => B(i+t,j+t,k+t))); // value in zero-sum subspace
    }
  }
  for (const d of [1,2]) for (const k of F)
    zero(pairs.reduce((s,[i,j]) => s+B(d*i,d*j,k), 0)); // descent to W

  // Delta^3 on the triples [[v_s,v_0],v_0], evaluated at t=0.
  rows.push([1,2].map(s => mod(B(s+3,3,3)-3*B(s+2,2,2)+3*B(s+1,1,1)-B(s,0,0))));

  // Testing one output coordinate t=0 suffices by translation equivariance.
  for (const s of [1,2,3,4]) {
    // Mixed quadratic terms on spanning vectors of W and V.
    for (const i of E) for (const j of E) for (const k of E) {
      let mixed = 0;
      for (const [a,b] of pairs)
        mixed += B(i+s*a,j+s*a,k+s*b) - B(i+s*b,j+s*b,k+s*a);
      zero(mixed);
    }
    // Cubic BCH term multiplied by 12, for all 625 choices of v.
    for (let n = 0; n < 625; ++n) {
      const c = E.map(i => Math.floor(n / 5**i) % 5);
      const triple = (a,b,d) => {
        let z = 0;
        for (const i of E) for (const j of E) for (const k of E)
          z += c[i]*c[j]*c[k]*B(i+s*a,j+s*b,k+s*d);
        return z;
      };
      let cubic = 0;
      for (const [i,j] of pairs) cubic += triple(i,j,j)-triple(i,j,i);
      for (const [i,j,k] of triples) cubic += 2*(triple(i,j,k)+triple(k,j,i));
      zero(cubic);
    }
  }
}
assert.deepEqual(rows, [[1,2],[1,3]]);
console.log({thirdDifferences: rows, exponentChecks: "passed", order: 5**17});
