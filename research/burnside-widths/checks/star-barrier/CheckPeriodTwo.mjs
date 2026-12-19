// CheckPeriodTwo.mjs
// Run with Node.js. The checked table is read from the manuscript itself.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const tex = readFileSync(new URL('PeriodTwo.tex', import.meta.url), 'utf8');
const alphabet = 'abcdefghij';
const inverse = word => Array.from(word).reverse().map(c =>
  c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()).join('');

function cyclicReduction(word) {
  const stack = [];
  for (const c of word) {
    if (stack.at(-1) === inverse(c)) stack.pop();
    else stack.push(c);
  }
  while (stack.length > 1 && stack[0] === inverse(stack.at(-1))) {
    stack.shift();
    stack.pop();
  }
  return stack.join('');
}

function variants(word) {
  const result = new Set();
  for (const w of [word, inverse(word)]) {
    for (let swap = 0; swap < 2; swap++) {
      for (let shift = 0; shift < 5; shift++) {
        const renamed = Array.from(w).map(c => {
          const index = alphabet.indexOf(c.toLowerCase());
          assert(index >= 0);
          const row = (Math.floor(index / 5) + swap) % 2;
          const v = alphabet[5 * row + (index + shift) % 5];
          return c === c.toUpperCase() ? v.toUpperCase() : v;
        }).join('');
        for (let i = 0; i < renamed.length; i++) {
          result.add(renamed.slice(i) + renamed.slice(0, i));
        }
      }
    }
  }
  return result;
}

const seeds = ['abFF', 'aGfB', 'abcde', 'aedcb', 'acebd', 'aaaaa'];
const known = [new Set(seeds.flatMap(w => [...variants(w)]))];
const line = /^\s*(\d+) & (\d+),(\d+) & \\mathtt\{([a-jA-J]+)\} & \\mathtt\{([a-jA-J]+)\} & \\mathtt\{([a-jA-J]+)\}\\\\$/gm;
for (const [, n, i, j, u, v, w] of tex.matchAll(line)) {
  assert.equal(Number(n), known.length);
  assert(known[i]?.has(u), 'Bad first input at row ' + n);
  assert(known[j]?.has(v), 'Bad second input at row ' + n);
  const orbit = variants(cyclicReduction(inverse(u) + v));
  assert(orbit.has(w), 'Bad reduction at row ' + n);
  known.push(orbit);
}
assert.equal(known.length, 23);
assert(known[22].has('aBaB'));
console.log('Verified all 22 word deductions from the six initial identities.');
