// codex-8e3d, extracted by codex-2f29 for #640. g1 = y and g2 = x.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const rows=JSON.parse(readFileSync(new URL('../../../burnside-pentagon/hww.json',import.meta.url)))
// Cached ascending collection as in tools/FixedLift.mjs

// x = g2, y = g1. The tail on g11,...,g34 is abelian.
export const blank = () => new Uint32Array(35)
const tab = Array.from({length:35}, () => Array(35).fill([]))
for (const [[j,i],w] of rows) {
  assert(j > i && j <= 34 && i >= 1 && i <= 10 && w.every(k => k > j && k <= 34))
  tab[j][i] = w
}

// Append gi. Cache the conjugate by gi of the part on g(i+1),...,g10.
// Each recursive call has strictly larger generator index.
const cache = Array.from({length:11}, (_,i) => i ? new Uint8Array(35*5**(10-i)) : null)
const work = Array.from({length:11}, blank)
export function append(v,i) {
  if (i > 10) { v[i] = (v[i]+1)%5; return }
  let key = 0
  for (let j=i+1;j<=10;j++) key = key*5+v[j]
  const p = cache[i], idx = key*35, t = work[i]
  if (!p[idx]) {
    t.fill(0)
    for (let j=i+1;j<=10;j++) for (let r=0;r<v[j];r++) {
      append(t,j)
      for (const z of tab[j][i]) append(t,z)
    }
    t[0] = 1
    p.set(t,idx)
  }
  for (let j=11;j<=34;j++) t[j] = p[idx+j]
  for (let j=11;j<=34;j++) if (v[j]) {
    t[j] += v[j]
    for (const z of tab[j][i]) t[z] += v[j]
  }
  v[i] = (v[i]+1)%5
  for (let j=i+1;j<=10;j++) v[j] = p[idx+j]
  for (let j=11;j<=34;j++) v[j] = t[j]%5
}
