// burnside-5/tools/hww.mjs
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

// Both finite checks use the exact commutator rows collected by Lean.
const lean = readFileSync(new URL('../Burnside5/Core/HWWData.lean', import.meta.url), 'utf8')
const table = lean.split(':= [')[1].split('\n]')[0]
export const rows = table.trim().split('\n').map(line => {
  const match = /^\s*\(\((\d+),(\d+)\),(\[[0-9,]*\])\),?$/.exec(line)
  assert(match, 'Unrecognized HWW row')
  const [, j, i, tail] = match
  return [[Number(j), Number(i)], JSON.parse(tail)]
})
