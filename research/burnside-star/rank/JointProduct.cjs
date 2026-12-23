// research/burnside-star/rank/JointProduct.cjs
// codex-2127, #781. Exact free, integral affine and restricted Magnus checks.
'use strict';
const assert = require('node:assert/strict');

function inverse(w) {
  let s = '';
  for (let i = w.length - 1; i >= 0; --i) s += String.fromCharCode(w.charCodeAt(i) ^ 32);
  return s;
}
function reduce(w) {
  const out = [];
  for (const c of w) {
    if (out.length && (out.at(-1).charCodeAt(0) ^ 32) === c.charCodeAt(0)) out.pop();
    else out.push(c);
  }
  return out.join('');
}
function power(w, k) { return k < 0 ? inverse(w).repeat(-k) : w.repeat(k); }
function lyndon(s) {
  for (let i = 1; i < s.length; ++i) if (s >= s.slice(i)) return false;
  return true;
}
function L(s) {
  if (s.length === 1) return s;
  for (let i = 1; i < s.length; ++i) if (lyndon(s.slice(i))) {
    const x = L(s.slice(0, i)), y = L(s.slice(i));
    return reduce(inverse(x) + inverse(y) + x + y);
  }
  throw Error(s);
}

// Code 1 followed by bits (0 for a, 1 for b). Omit the constant term.
function magnus(n, limit) {
  const N = 2 << n, head = new Uint32Array(N), cols = [];
  for (let i = 2; i < N; ++i) {
    const s = i.toString(2).slice(1);
    head[i] = 1 << s.length;
    if (s.length < 5) continue;
    const t = s.slice(0, s.length / 5);
    if (lyndon(s) || (s === t.repeat(5) && lyndon(t))) cols.push(i);
  }
  function dot(x, y) {
    const z = new Uint16Array(N);
    for (let i = 2; i < N / 2; ++i) if (x[i]) {
      const bound = N / head[i];
      for (let j = 2; j < bound; ++j) z[(i - 1) * head[j] + j] += x[i] * y[j];
    }
    for (let i = 2; i < N; ++i) z[i] %= 5;
    return z;
  }
  function expand(w, end = N) {
    const z = new Uint8Array(N);
    for (const c of w) {
      const k = 2 + Number(c === 'b' || c === 'B');
      if (c === 'a' || c === 'b') {
        for (let j = end - 4 + k; j >= 4; j -= 2) z[j] = (z[j] + z[j >> 1]) % 5;
        z[k] = (z[k] + 1) % 5;
      } else {
        z[k] = (z[k] + 4) % 5;
        for (let j = k + 2; j < end; j += 2) z[j] = (z[j] + 5 - z[j >> 1]) % 5;
      }
    }
    return z;
  }
  function fifth(w) {
    const x = expand(w, N >> 4), y = dot(x, x);
    return dot(dot(y, y), x);
  }
  function log(x) {
    for (let i = 2; i < 32; ++i) assert(!x[i]);
    const y = dot(x, x), z = dot(y, x);
    for (let i = 32; i < N; ++i) z[i] = (x[i] + 2*y[i] + 2*z[i]) % 5;
    return z;
  }
  // Delta_l(x) = (l x - x l)/(1 + l), l one Magnus variable.
  function delta(x, b) {
    const z = new Uint8Array(N);
    for (let i = 64; i < N; ++i) {
      const h = head[i] >> 1;
      let v = Number(Boolean(i & h)) === b ? x[(i & (h - 1)) + h] : 0;
      if ((i & 1) === b) v -= x[i >> 1] + z[i >> 1];
      z[i] = (v + 10) % 5;
    }
    return z;
  }
  const pivots = [], width = cols.length;
  // Delay reduction until the pivot is reached. Every entry is bounded
  // by 4 + 16 * width, well within Uint32.
  function project(x, insert = false) {
    const r = new Uint32Array(width);
    for (let i = 0; i < width; ++i) r[i] = x[cols[i]];
    for (let i = 0; i < width; ++i) {
      const c = r[i] % 5;
      r[i] = c;
      if (!c) continue;
      const row = pivots[i];
      if (!row) {
        if (!insert) continue;
        const inv = [0,1,3,2,4][c];
        for (let j = i; j < width; ++j) r[j] = r[j] * inv % 5;
        const nz = [];
        for (let j = i + 1; j < width; ++j) if (r[j]) nz.push(j, r[j]);
        pivots[i] = Uint16Array.from(nz);
        return true;
      }
      r[i] = 0;
      for (let j = 0; j < row.length; j += 2) r[row[j]] += (5 - c) * row[j + 1];
    }
    if (insert) return false;
    return Array.from(r).filter((_, i) => !pivots[i]);
  }
  function impose(x, d = 5) {
    if (!project(x, true) || d === n) return;
    impose(delta(x, 0), d + 1);
    impose(delta(x, 1), d + 1);
  }
  function short(w) {
    if (w && reduce(w + w).length === 2*w.length &&
        [w, inverse(w)].every(t => [...t].every((_, i) => t.slice(i) + t.slice(0, i) >= w)))
      impose(log(fifth(w)));
    if (w.length < limit) for (const c of 'abAB') if (inverse(c) !== w.at(-1)) short(w + c);
  }
  short('');
  const free = cols.filter((_, i) => !pivots[i]);
  return { N, width, free, project, log, fifth, expand, dot, delta };
}

const J = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB';
const D = (s, k = 1) => power(L(s), s.length !== 2 && k > 2 ? k - 5 : k);
const c = L('ab');
const prefixes = ['1210311','4210101','4133414'].map(digits =>
  reduce('a' + ['b','abb','abbb','aaabab','aababb','aabbab','ababbb']
    .map((s, j) => D(s, Number(digits[j]))).join('')));

// A cell [g, w, k] contributes g (w^k)^5 g^-1.
const original = [
  [D('aaabab',2)+D('ababb',3)+D('abbb',2)+D('aabb')+D('aaab')+
    D('abb',2)+D('aab',3)+c+'bbb','AAbAB',-1],
  [D('aaab',4)+D('aab',4)+c,'AABAb',1],
  [D('ab',3)+'bbbb','AABAb',-1],
  [D('ab',2)+'bbb','AABAb',-1],
  [D('aabb',2)+D('aaab',4)+D('abb')+D('aab',3)+D('ab',2)+'aaaa','ABaBB',1],
  [D('aab',4)+c+'aa','ABBab',1],
  ['a','ABBab',-1],
];
const light = [
  [L('aaab').repeat(4)+'aaaa'+c+c,'ABaBB',1],
  [L('abb').repeat(3)+'aa'+c+c,'ABBab',1],
  [L('abbb').repeat(4)+L('aabb')+'aaa'+c.repeat(4),'ABabb',-1],
  ['b','AAbAB',-1],
  ['bbb','AAbAB',-1],
  [L('aabb').repeat(3)+L('aaab')+L('abb').repeat(4)+'bbb'+c+c,'AABAb',-1],
  [L('ababb')+L('aabab')+L('abbb').repeat(2)+L('aabb').repeat(3)+
    L('aaab').repeat(3)+L('abb')+L('aab').repeat(2)+c,'AAbAB',1],
];
const tails = [
  'aaaaaab','aaaaabb','aaaabab','aaaabbb','aaabaab','aaababb','aaabbab','aaabbbb',
  'aabaabb','aababab','aababbb','aabbabb','aabbbab','aabbbbb','abababb','ababbbb','abbabbb',
];
const rows = [
  ['', 0, 2, '40423003202313433'],
  ['', 1, 1, '34032000100122000'],
  ['', 2, -1, '04440000000000000'],
  ['a', 0, -2, '44400104202120100'],
  ['a', 1, -2, '04310143140400000'],
  ['a', 2, -1, '00000000000000000'],
  ['a', 2, 1, '00240200000000000'],
  ['b', 0, -1, '00224420000000000'],
  ['b', 1, 1, '03323000000000000'],
  ['b', 2, -2, '01440300000000000'],
  ['aa', 0, 2, '02040200000000000'],
  ['aa', 1, 2, '02110100000000000'],
  ['aa', 2, -1, '00010000000000000'],
  ['ab', 0, 2, '04020000000000000'],
  ['ab', 1, 9, '00000000000000000'],
  ['ab', 1, 1, '01420100000000000'],
  ['ab', 2, -1, '00000000000000000'],
  ['ab', 2, 1, '00030000000000000'],
  ['ba', 0, 1, '01240000000000000'],
  ['ba', 1, 1, '04430200000000000'],
  ['ba', 2, -1, '00000000000000000'],
  ['ba', 2, 1, '00010000000000000'],
  ['bb', 0, -1, '00000000000000000'],
  ['bb', 0, 1, '03040400000000000'],
  ['bb', 1, 6, '00000000000000000'],
  ['bb', 2, -2, '00000000000000000'],
  ['aaa', 0, -1, '00000000000000000'],
  ['aaa', 2, 1, '00000000000000000'],
  ['aab', 1, 6, '00000000000000000'],
  ['aab', 2, 2, '00000000000000000'],
  ['aba', 0, 3, '00000000000000000'],
  ['aba', 1, 7, '00000000000000000'],
  ['baa', 2, -3, '00000000000000000'],
  ['bab', 1, -1, '00000000000000000'],
  ['bba', 0, -2, '00000000000000000'],
  ['bbb', 0, 2, '00000000000000000'],
  ['aaba', 0, -3, '00000000000000000'],
  ['aabb', 0, -4, '00000000000000000'],
  ['abaa', 0, 2, '00000000000000000'],
  ['abab', 0, -6, '00000000000000000'],
  ['abba', 0, -1, '00000000000000000'],
  ['abbb', 0, -8, '00000000000000000'],
  ['baaa', 0, 3, '00000000000000000'],
  ['baba', 0, 7, '00000000000000000'],
  ['babb', 0, 2, '00000000000000000'],
  ['bbaa', 0, 2, '00000000000000000'],
  ['b', 1, -3, '00000000000000000'],
  ['b', 1, -2, '00000000000000000'],
  ['aa', 1, -3, '00000000000000000'],
  ['aa', 1, -2, '00000000000000000'],
  ['aaa', 1, 3, '00000000000000000'],
  ['aaa', 1, 2, '00000000000000000'],
  ['aba', 2, 3, '00000000000000000'],
  ['aba', 2, 2, '00000000000000000'],
  ['abb', 1, -3, '00000000000000000'],
  ['abb', 1, -2, '00000000000000000'],
  ['baa', 0, -3, '00000000000000000'],
  ['baa', 0, -2, '00000000000000000'],
  ['bab', 2, -3, '00000000000000000'],
  ['bab', 2, -2, '00000000000000000'],
  ['aaba', 2, -3, '00000000000000000'],
  ['aaba', 2, -2, '00000000000000000'],
  ['aaaab', 1, -3, '00000000000000000'],
  ['aaaab', 1, -2, '00000000000000000'],
  ['aaaab', 2, 3, '00000000000000000'],
  ['aaaab', 2, 2, '00000000000000000'],
  ['aaaba', 2, 3, '00000000000000000'],
  ['aaaba', 2, 2, '00000000000000000'],
  ['aaabb', 1, 3, '00000000000000000'],
  ['aaabb', 1, 2, '00000000000000000'],
  ['aabab', 1, 3, '00000000000000000'],
  ['aabab', 1, 2, '00000000000000000'],
  ['ababb', 0, -3, '00000000000000000'],
  ['ababb', 0, -2, '00000000000000000'],
  ['aaabab', 2, -3, '00000000000000000'],
  ['aaabab', 2, -2, '00000000000000000'],
];
const heavy = rows.map(([g, i, k, digits]) => {
  assert(k % 5 && digits.length === tails.length && /^[0-4]+$/.test(digits));
  const tail = tails.map((s, j) => D(s, Number(digits[j]))).join('');
  return [g, reduce(prefixes[i] + tail), k];
});
function product(list) {
  return reduce(list.map(([g, w, k]) => g + power(w, 5*k) + inverse(g)).join(''));
}
function cyclicLength([, w, k]) {
  const x = reduce(power(w, k));
  let i = 0;
  while (2*i < x.length && x[i] === inverse(x.at(-1-i))) ++i;
  return x.length - 2*i;
}

// BF37. The flat vector stores the coefficients of zeta^s in row r at 5*r+s.
// Eliminate the redundant fifth coefficient only when taking a score.
const zero = () => new Int32Array(25);
function act(v, i, j, k) {
  const u = zero();
  for (let r = 0; r < 5; ++r) for (let s = 0; s < 5; ++s)
    u[5*((r+i)%5) + (s+j*r+k)%5] = v[5*r+s];
  return u;
}
function translation(word) {
  let v = zero();
  for (let i = word.length - 1; i >= 0; --i) {
    const letter = word[i];
    for (let j = 0; j < (letter === letter.toLowerCase() ? 1 : 4); ++j) {
      if (letter === 'a' || letter === 'A') {
        v = act(v, 1, 0, 0);
        --v[10];
        ++v[20];
      } else v = act(v, 0, 1, 0);
    }
  }
  return v;
}
function freeAndAffine() {
  assert.equal(heavy.length, 76);
  assert.equal(new Set(rows.map(r => r[1])).size, 3);
  assert.equal(light.length, 7);
  assert(light.every(u => cyclicLength(u) === 5));
  assert.equal(Math.min(...heavy.map(cyclicLength)), 92);
  assert.equal(Math.max(...heavy.map(cyclicLength)), 4180);
  const r = reduce(inverse(J) + product([...light, ...heavy]));
  assert.equal(r.length, 247623);
  const t = translation(r);
  assert(t.every((x, i) => x === t[i - i%5 + 4]));
  console.log('Free residual', r.length, 'letters. BF37 translation zero.');
}

function obstruction() {
  const m = magnus(11, 4);
  assert.equal(m.free.length, 56);
  function f(x) {
    const v = m.project(x);
    return (3*v[10]+2*v[26]+4*v[27]+2*v[30]+2*v[40]+4*v[41]+
            v[43]+3*v[44]+2*v[45]+2*v[49]) % 5;
  }
  function lambda(t) {
    const w = [0,0,9,12,0, 0,0,21,18,0, 0,12,12,0,0, 0,0,0,0,0, 0,3,3,0,0];
    const z = t.reduce((s, x, i) => s + w[i]*(x - t[i - i%5 + 4]), 0);
    return (z%25 + 25)%25;
  }
  const combine = (x, y, k) => x.map((a, i) => a + k*y[i]);
  const diff = (t, b) => combine(act(t, 1-b, b, 0), t, -1);
  function orbit(t, visit) {
    for (let i = 0; i < 5; ++i) for (let j = 0; j < 5; ++j)
      for (let k = 0; k < 5; ++k) visit(act(t, i, j, k));
  }
  function norms(t, depth = 0) {
    if (depth === 0 || depth === 4) for (const d of [1,4]) for (let k = 0; k < 5; ++k) {
      let u = t;
      for (let i = 1; i < 5; ++i) u = combine(t, act(u, 1, d, k), 1);
      assert.equal(lambda(u) % (depth === 0 ? 5 : 25), 0);
    }
    if (depth < 4) for (const b of [0,1]) norms(diff(t, b), depth + 1);
  }
  function depthAtLeast8(x) {
    assert(m.project(x).every((a, i) => !a || m.free[i] >= 256));
  }
  function kills(x, t, depth = 0) {
    assert.equal((5*f(x) + lambda(t))%25, 0);
    if (depth === 4) {
      assert(m.project(x).every(a => !a));
      orbit(t, v => assert.equal(lambda(v), 0));
    } else for (const b of [0,1]) kills(m.delta(x, b), diff(t, b), depth + 1);
  }
  for (const s of ['aab', 'abb']) orbit(translation(L(s)), v => norms(v));
  function roots(w) {
    if (w.length === 5) depthAtLeast8(m.log(m.fifth(w)));
    else for (const c of 'abAB') if (inverse(c) !== w.at(-1)) roots(w+c);
  }
  roots('');
  // Change each helper conjugator on the left by a weight-three bracket.
  const variations = [[1,2], [1,2], [4,3], [4,3], [4,0], [3,0], [2,0]];
  for (const [i, [g, w, k]] of original.entries()) {
    const cell = h => m.log(m.fifth(h + g + power(w, k) + inverse(g) + inverse(h)));
    const a = f(cell(''));
    for (const [j, s] of ['aab', 'abb'].entries())
      assert.equal((5 + f(cell(L(s))) - a) % 5, variations[i][j]);
  }
  const P = product(original);
  for (const [w, a, b] of [[J,3,5], [P,3,10], [J+inverse(P),0,20]]) {
    const x = m.log(m.expand(w));
    depthAtLeast8(x);
    assert.equal(f(x), a);
    assert.equal(lambda(translation(w)), b);
  }
  const sevens = Array.from({length:128}, (_, i) =>
    (128+i).toString(2).slice(1).replaceAll('0','a').replaceAll('1','b')).filter(lyndon);
  assert.equal(sevens.length, 18);
  for (const h of prefixes) {
    const x = m.log(m.fifth(h)), v = m.project(x);
    depthAtLeast8(x);
    kills(x, translation(h.repeat(5)));
    for (const w of sevens) {
      const y = m.log(m.fifth(h+L(w)));
      assert.equal(f(y), f(x));
      assert(m.project(y).every((a,i) => m.free[i] >= 2048 || a === v[i]));
    }
  }
  console.log('Original seven separated. Scores 20 for J and 0 for the helpers.');
}

function jointCheck() {
  const m = magnus(15, 4);
  assert.equal(m.width, 4717);
  assert.equal(m.free.length, 224);
  // Compute (1+x)^5 = 1+x^5. Each of the five factors of x^5 contributes
  // degree >=1, hence the cutoff 11 on x. Multiply the units in order.
  const z = m.expand(inverse(J));
  for (const [g, w, k] of [...light, ...heavy]) {
    const y = m.fifth(g + power(w, k) + inverse(g));
    const cross = m.dot(z, y);
    for (let i = 2; i < m.N; ++i) z[i] = (z[i] + y[i] + cross[i]) % 5;
  }
  assert(m.project(m.log(z)).every(x => x === 0));
  console.log('Degree 15 modulo S4 passes on', m.free.length, 'coordinates.');
}

// BF37 projected signed double area along the path of prefixes.
function area(word, i=0, j=0, k=0) {
  // Start with linear action S^i T^j zeta^k. Current displacement measured
  // by row zero, x = coefficient 1 minus coefficient 0, y = coefficient 2.
  let x=0, y=0, z=0;
  const start=25*i+5*j+k;
  for (const c of word) {
    if (c === 'b') j=(j+1)%5;
    if (c === 'B') j=(j+4)%5;
    if (c === 'A') { i=(i+4)%5; k=(k+5-j)%5; }
    if ((c==='a'||c==='A') && (i===1 || i===3)) {
      const row=5-i, s=(c==='a'?1:-1)*(row-3);
      const ph=(j*row+k)%5;
      const dx=s*((ph===1)-(ph===0)), dy=s*((ph===2)-(ph===4));
      z+=x*dy-y*dx;
      x+=dx;
      y+=dy;
    }
    if (c === 'a') { i=(i+1)%5; k=(k+j)%5; }
  }
  assert(start===25*i+5*j+k);
  return [x,y,z];
}

function rejectReorderings() {
  let checked=0;
  function short(w) {
    if (w) for (let i=0; i<5; ++i) for (let j=0; j<5; ++j) for (let k=0; k<5; ++k) {
      assert(area(w.repeat(5), i, j, k).every(x => x === 0));
      ++checked;
    }
    if (w.length < 4) for (const c of 'abAB') short(w+c);
  }
  short('');
  assert.equal(checked, 42500);
  const cells = [...light, ...heavy];
  const r = reduce(inverse(J) + product(cells));
  const phases = w => [0,1,2].map(k => area(w, 0, 0, k));
  const v = phases(r);
  const weights = [1,3,1];
  for (const [k, [x,y,z]] of v.entries()) {
    assert(!x && !y);
    assert.equal(z, [64540,27200,44680][k]);
  }
  const score = v.reduce((s, u, i) => s + weights[i]*u[2], 0);
  assert.equal(score, 190820);
  assert.equal(score % 50, 20);
  const t = cells.map(e => phases(product([e])));
  for (let i=0; i<t.length; ++i) for (let j=0; j<i; ++j) {
    let change=0;
    for (const [k, [x,y]] of t[i].entries()) {
      const [a,b] = t[j][k];
      change += 2*weights[k]*(x*b-y*a);
    }
    assert(change % 50 === 0);
  }
  console.log('Projected area score', score, 'is 20 modulo 50 in every order.');
}

freeAndAffine();
rejectReorderings();
obstruction();
jointCheck();
