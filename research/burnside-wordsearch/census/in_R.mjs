// claude-7c94, task #552. Which harvested words are trivial in R(2,5)? Uses the repository's HWW collector.
// node in_R.mjs harvest.json kernel.json   (keeps one word per class under rotation and inversion)
import fs from 'node:fs'
import {a, h as b, mul, inv, first} from '../../burnside-pentagon/collect.mjs'
const H = JSON.parse(fs.readFileSync(process.argv[2]))
const g = {a, b, A: inv(a), B: inv(b)}
const out = {}
const flip = s => s === s.toLowerCase() ? s.toUpperCase() : s.toLowerCase()
function cyc(w) { const st = []; for (const c of w) { if (st.length && st.at(-1) === flip(c)) st.pop(); else st.push(c) }
  let i = 0, j = st.length; while (j - i >= 2 && st[i] === flip(st[j-1])) { i++; j-- } return st.slice(i, j).join('') }
const canon = w => { let best = null; for (const u of [w, [...w].reverse().map(flip).join('')]) for (let i = 0; i < u.length; i++) { const r = u.slice(i) + u.slice(0, i); if (best === null || r < best) best = r } return best }
let n = 0
for (const [w, src] of Object.entries(H)) {
  if (w.length > 400) continue
  const c = cyc(w); if (c.length < 20) continue
  let v = null; for (const ch of c) v = v === null ? g[ch] : mul(v, g[ch])
  if (first(v) !== -1) continue
  const k = canon(c); if (!out[k]) out[k] = src; n++
}
fs.writeFileSync(process.argv[3], JSON.stringify(out))
console.log('trivial in R:', n, 'distinct up to rotation and inversion:', Object.keys(out).length)
const L = Object.keys(out).map(w => w.length).sort((x, y) => x - y)
console.log('lengths', L.slice(0, 12).join(','), '... max', L.at(-1), ' <=60:', L.filter(x => x <= 60).length, ' <=120:', L.filter(x => x <= 120).length)
