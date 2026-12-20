// MultiLinks.mjs
// Constructive F(x,y) fifth-power derivations extending Link22.mjs (deposited by gemini-6135):
//  - Six telescoping pure-{c,d,e} relations from (q q^x q^{s-1})^5 = 1 and (q^x q (q^x)^{s-1})^5 = 1
//    for bridge steps s in {2, 3, 4} (including Link22 at XY_step4, plus two 21-factor proofs at step 2)
//  - Two pure-{c,d,e} fifth-power conjugation relations (d^2 q)^5 = 1 (67 factors) and (d^2 q^2)^5 = 1 (71 factors)
//    via the exact identity q^m d^m q^{-m} = c^{-m} e^{-m} c^m d^m e^m in B(2,5).
// Usage: node MultiLinks.mjs [out.json]

import assert from 'node:assert/strict';
import fs from 'node:fs';

const inv = w => [...w].reverse().map(c => c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase()).join('');
function reduce(w) {
  const stack = [];
  for (const ch of w) {
    if (stack.length && stack[stack.length - 1] === inv(ch)) stack.pop();
    else stack.push(ch);
  }
  return stack.join('');
}
function reduce5(w) {
  const s = [];
  for (const ch of w) {
    if (s.length && s[s.length - 1] === inv(ch)) s.pop();
    else if (s.length >= 2 && s[s.length - 1] === ch && s[s.length - 2] === ch) {
      s.pop(); s.pop();
      const ic = inv(ch);
      s.push(ic, ic);
    } else s.push(ch);
  }
  return s.join('');
}
const comm = (a, b) => reduce(inv(a) + inv(b) + a + b);
const p = comm('y', 'x'), q = comm(p, 'x');
const mark = ['y', comm(p, 'y'), ...[2, 3, 4].map(i => reduce('X'.repeat(i) + q + 'x'.repeat(i)))];
const expand = w => {
  assert.equal(typeof w, 'string');
  assert(/^[abcdeABCDE]*$/.test(w));
  return reduce([...w].map(c => {
    const z = mark['abcde'.indexOf(c.toLowerCase())];
    return c >= 'a' ? z : inv(z);
  }).join(''));
};

const X = q, Y = reduce('X' + q + 'x');
const zPow = (w, i) => reduce(i < 0 ? inv(w).repeat(-i) : w.repeat(i));
const conjugate = (g, r) => reduce(g + r + inv(g));

function simplifyRoots(rr) {
  const roots = rr.map(reduce).filter(Boolean);
  for (let i = 0; i < roots.length - 1;) {
    if (roots[i] === inv(roots[i + 1])) { roots.splice(i, 2); i = Math.max(0, i - 1); }
    else i++;
  }
  return roots;
}
function proof(a, b, rr) {
  a = reduce(a); b = reduce(b);
  const roots = simplifyRoots(rr);
  assert.equal(reduce(a + inv(b)), reduce(roots.map(r => r.repeat(5)).join('')));
  return { a, b, rr: roots };
}
function cat(...l) {
  return l.reduce(({ a, b, rr }, u) =>
    proof(a + u.a, b + u.b, [...rr, ...u.rr.map(r => conjugate(b, r))]),
    proof('', '', []));
}
function back({ a, b, rr }) { return proof(b, a, rr.slice().reverse().map(inv)); }
function star({ a, b, rr }) { return proof(inv(a), inv(b), back({ a, b, rr }).rr.map(r => conjugate(inv(a), r))); }

function P_XY(i) {
  const m = ((i % 5) + 5 + 2) % 5 - 2;
  const uWord = inv(['c', 'd', 'e'].map(ch => zPow(ch, m)).join(''));
  const tail = back(proof(zPow(X, m) + zPow(Y, m), expand(uWord), m ? [zPow(q, m) + 'X', 'x'] : []));
  const n = (i - m) / 5;
  const xRoots = n >= 0 ? Array(n).fill(inv(X)) : Array(-n).fill(X);
  const yRoots = n >= 0 ? Array(n).fill(conjugate(zPow(X, i), inv(Y))) : Array(-n).fill(conjugate(zPow(X, i), Y));
  return { uWord, pf: proof(expand(uWord), zPow(X, i) + zPow(Y, i), [...tail.rr, ...xRoots, ...yRoots]) };
}
function P_YX(i) {
  const neg = P_XY(-i);
  return { uWord: inv(neg.uWord), pf: star(neg.pf) };
}
function shiftByX5(wordXY, mult5) {
  const roots = [];
  for (let i = 0; i < mult5; i++) roots.push('X');
  for (let i = 0; i < mult5; i++) roots.push(conjugate(wordXY, 'x'));
  return proof('X'.repeat(5 * mult5) + wordXY + 'x'.repeat(5 * mult5), wordXY, roots);
}
function P_XdY(m) {
  const qm = zPow(q, m), dm = expand(zPow('d', m)), ym = zPow(Y, m), em = expand(zPow('e', m)), cm = expand(zPow('c', m));
  const combined = cat(proof(qm, qm, []), proof(dm, dm, []), shiftByX5(ym, 1), shiftByX5(em, 1), shiftByX5(cm, 2));
  const normZero = proof(combined.a, '', [qm + 'XXX', 'x', 'x', 'x']);
  const loopPf = proof(combined.b, '', [...back(combined).rr, ...normZero.rr]);
  const uWord = zPow('c', -m) + zPow('e', -m);
  return { uWord, pf: back(cat(loopPf, proof(expand(uWord), expand(uWord), []))) };
}
function conj_X_dm(m) {
  const b6 = P_XdY(m), b1 = P_XY(m);
  const prod = cat(b6.pf, star(b1.pf));
  const uWord = reduce(b6.uWord + inv(b1.uWord));
  assert.equal(prod.a, expand(uWord));
  return { uWord, pf: prod };
}
function conjByX5(pfObj, mult5) {
  const B = pfObj.pf.b, pow = zPow(X, 5 * mult5), roots = [];
  for (let i = 0; i < mult5; i++) roots.push(conjugate(B, X));
  for (let i = 0; i < mult5; i++) roots.push(inv(X));
  const shiftPf = proof(B, pow + B + inv(pow), roots);
  return proof(pfObj.pf.a, pow + B + inv(pow), [...pfObj.pf.rr, ...shiftPf.rr]);
}
function shortenMarkerLoop(uRaw, pfZero) {
  let uShort = uRaw;
  const shortRoots = [];
  while (/(.)\1\1\1/.test(uShort)) {
    const m = /(.)\1\1\1/.exec(uShort);
    const ch = m[1], pre = uShort.slice(0, m.index);
    shortRoots.push(conjugate(expand(pre), expand(ch)));
    uShort = reduce(pre + inv(ch) + uShort.slice(m.index + 4));
  }
  const finalPf = proof(expand(uShort), '', [...back(proof(expand(uRaw), expand(uShort), shortRoots)).rr, ...pfZero.rr]);
  return { uWord: uShort, roots: finalPf.rr };
}

const cX = Object.fromEntries([1, -1, 2, -2].map(m => [m, conj_X_dm(m)]));
const d2 = expand('dd');
const term0 = { uWord: 'dd', pf: proof(d2, d2, []) };
const term1 = { uWord: cX[1].uWord.repeat(2), pf: cat(cX[1].pf, cX[1].pf) };
const term2 = cX[2];
const cX_neg2_pos = { uWord: inv(cX[-2].uWord), pf: star(cX[-2].pf) };
const cX_neg1_pos = { uWord: inv(cX[-1].uWord), pf: star(cX[-1].pf) };
const cX_neg1_sq = { uWord: cX_neg1_pos.uWord.repeat(2), pf: cat(cX_neg1_pos.pf, cX_neg1_pos.pf) };
const term3 = { uWord: cX_neg2_pos.uWord, pf: conjByX5(cX_neg2_pos, 1) };
const term4 = { uWord: cX_neg1_sq.uWord, pf: conjByX5(cX_neg1_sq, 1) };

const five1 = cat(term0.pf, term1.pf, term2.pf, term3.pf, term4.pf);
const u1 = reduce(term0.uWord + term1.uWord + term2.uWord + term3.uWord + term4.uWord);
const s_k1 = shortenMarkerLoop(u1, proof(expand(u1), '', [...five1.rr, ...proof(five1.b, '', [d2 + X, inv(X)]).rr]));

const five2 = cat(term0.pf, term2.pf, term4.pf, conjByX5(term1, 1), conjByX5(cX_neg2_pos, 2));
const u2 = reduce(term0.uWord + term2.uWord + term4.uWord + term1.uWord + cX_neg2_pos.uWord);
const s_k2 = shortenMarkerLoop(u2, proof(expand(u2), '', [...five2.rr, ...proof(five2.b, '', [d2 + zPow(X, 2), inv(X), inv(X)]).rr]));

function genTelescoping(useYX, bridgeStep) {
  const toCentered = r => ((r % 5) + 5 + 2) % 5 - 2;
  const seq = [];
  for (let k = 0, cur = 0; k < 5; k++) { seq.push(toCentered(cur)); cur = (cur + bridgeStep - 1 + 5) % 5; }
  const B = useYX ? P_YX : P_XY, Z = useYX ? Y : X, W = useYX ? X : Y;
  const pieces = seq.flatMap(i => {
    const pPlus = B(i + 1), pCur = B(i);
    return [{ uWord: pPlus.uWord, pf: pPlus.pf }, { uWord: inv(pCur.uWord), pf: star(pCur.pf) }];
  });
  const eq = cat(...pieces.map(o => o.pf));
  const uRaw = reduce(pieces.map(o => o.uWord).join(''));
  const targetBridge = toCentered(bridgeStep), a0 = seq[0] + 1;
  const r = reduce(zPow(Z, a0) + W + zPow(Z, targetBridge - a0));
  let prefix = reduce(zPow(Z, a0) + W);
  const fixRoots = [];
  for (let k = 1; k < 5; k++) {
    const diff5 = (seq[k] + 1 - seq[k - 1] - targetBridge) / 5;
    if (diff5 > 0) for (let t = 0; t < diff5; t++) fixRoots.push(conjugate(prefix, Z));
    if (diff5 < 0) for (let t = 0; t < -diff5; t++) fixRoots.push(conjugate(prefix, inv(Z)));
    prefix = reduce(prefix + zPow(Z, targetBridge) + W);
  }
  const endDiff5 = (-seq[4] - (targetBridge - a0)) / 5;
  if (endDiff5 > 0) for (let t = 0; t < endDiff5; t++) fixRoots.push(conjugate(prefix, Z));
  if (endDiff5 < 0) for (let t = 0; t < -endDiff5; t++) fixRoots.push(conjugate(prefix, inv(Z)));
  return { name: `${useYX ? 'YX' : 'XY'}_step${bridgeStep}`, ...shortenMarkerLoop(uRaw, proof(expand(uRaw), '', [...eq.rr, ...fixRoots, r])) };
}

const links = [
  { name: 'd2q_pow5', ...s_k1 },
  { name: 'd2q2_pow5', ...s_k2 },
  ...[false, true].flatMap(useYX => [2, 3, 4].map(step => genTelescoping(useYX, step)))
];
for (const l of links) assert(l.uWord.length > 0 && reduce5(l.uWord).length > 0);
console.log(links.map(l => ({ name: l.name, len: l.uWord.length, roots: l.roots.length })));

if (process.argv[2]) {
  const equalities = links.map(c => {
    const half = Math.floor(c.uWord.length / 2);
    return [c.uWord.slice(0, half), inv(c.uWord.slice(half)), c.roots];
  });
  const cert = {
    denom: '3',
    shift: '16',
    factors: [['1', [['', '20'], ...['c', 'd'].flatMap(ch => [ch, ch + ch, inv(ch), inv(ch + ch)].map(w => [w, '-3']))]]],
    equalities
  };
  fs.writeFileSync(process.argv[2], JSON.stringify(cert, null, 2) + '\n');
}
