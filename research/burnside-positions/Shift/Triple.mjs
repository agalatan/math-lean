// research/burnside-positions/Shift/Triple.mjs
// codex-2127, #734. Free reductions by triple_audit with generator fifths.
import assert from "node:assert/strict";

const minus = x => x === x.toUpperCase() ? x.toLowerCase() : x.toUpperCase();
const inverse = w => [...w].reverse().map(minus).join('');
const s = w => [...w].map(minus).join('');
const step = (w, c) => w.endsWith(minus(c)) ? w.slice(0, -1) : w + c;
const red = w => [...w].reduce(step, '');
const bracket = (u, v) => inverse(u) + inverse(v) + u + v;
const conjugate = (u, v) => inverse(v) + u + v;
const same = (u, v) => assert.equal(red(u), red(v));

// Maintain the input prefix as a product of fifths followed by a tail.
// Replacing t c^3 by t c^-2 extracts (t c t^-1)^5 on the left.
// Replay all recorded fifths using only free cancellation.
function check(w, v) {
  let rhs = '', tail = '';
  for (const c of w + inverse(v)) {
    tail = step(tail, c);
    if (tail.endsWith(c.repeat(3))) {
      tail = tail.slice(0, -3);
      rhs += conjugate(c, inverse(tail)).repeat(5);
      tail += minus(c).repeat(2);
    }
  }
  assert.equal(tail, '');
  same(w + inverse(v), rhs);
}

const m = 'xY', n = 'yy';
check(n.repeat(3), 'y');
check(m + n.repeat(3), 'x');
const rows = (u, v) => Array.from({length: 5}, (_, i) => conjugate(u, v.repeat(i)));
const [a, b, c, d, e] = rows(m, n);
const mid = w => (w + inverse(s(w))).repeat(2) + w;
const P = (x, y) => x + (y + y + x + x).repeat(2) + y;
for (const [x, y] of [['x', 'y'], ['x', 'Y'], ['xx', 'yy'], ['xx', 'YY']]) {
  const p = x + y, r = inverse(s(p));
  assert.equal(P(x, y), mid(p));
  same(mid(p) + mid(r), (p + r).repeat(5));
  same(mid(p) + inverse(s(mid(p))), (p + r).repeat(5));
}

const U = P('x', 'y') + P('xx', 'yy');
check(U, 'xyyxxyyxxyxxYXYXyy');
check(U, a + b + d + e + b + a + c + inverse(a) + inverse(b));
same(a + b + c + d + e, (m + inverse(n)).repeat(5) + n.repeat(5));
for (const [i, t] of rows(s(m), s(n)).entries()) {
  check(t, inverse([d, c, b, a, e][i]));
}

// In the row alphabet the norm gives c = (deab)^-1.
const K = 'deab', z = bracket('a', 'b');
same('c' + K, conjugate('abcde', 'ab'));
same('abdeba' + inverse(K) + 'AB', conjugate(inverse(bracket(z, inverse(K))), 'BA'));
same(conjugate('e', 'ab'), inverse('dab') + 'C' + 'cdeab');
same(bracket('A', 'B'), conjugate(z, 'BA'));
console.log('PASS midpoint, row word, norm, reflection and centralizer');
