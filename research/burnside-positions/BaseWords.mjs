// codex-8e3d, #487. Append to checks/engel-lie/lie/check.mjs as in ShortBase.md.
{
  const span = echelon(size), counts = [1], witnesses = ['']
  assert(span.insert(one.slice()))
  let level = [[one, '']]
  for (let n = 1; n <= 6; n++) {
    const next = []
    for (const [z,w] of level) for (const [i,M] of right.entries()) {
      let t = z
      for (let d = 1; d <= 4; d++) {
        t = apply(t,M)
        if ((d === 1 || d === 4) && span.insert(t.slice()))
          next.push([t,w+(d === 1 ? 'xy' : 'XY')[i]])
      }
    }
    counts.push(span.pivots.length)
    level = next
    witnesses.push(...level.map(p => p[1]))
  }
  assert.deepEqual(counts,[1,5,15,39,93,176,189])
  log("Signed ball ranks", counts.join(' '))
  const extend = echelon(size), words0 = JSON.parse(process.env.DIFFS)
  function value(w) {
    let v = one
    for (const c of w) {
      const i = 'xyXY'.indexOf(c)
      assert(i >= 0)
      for (let d=0; d < (i < 2 ? 1 : 4); d++) v = apply(v,right[i%2])
    }
    return v.slice()
  }
  for(const w of words0) extend.insert(value(w))
  assert.equal(words0.length, 156)
  assert.equal(extend.pivots.length, 156)
  const rank0 = extend.pivots.length
  const list = words0.concat(witnesses.filter(w => extend.insert(value(w))))
  assert.equal(extend.pivots.length,size)
  assert.equal(list.length, 189)
  assert.equal(Math.max(...list.map(w => w.length)), 6)
  log("Kept",words0.length,"rank",rank0,"total",list.length)
  if (process.env.SHOW_WORDS === '1') log(JSON.stringify(list))
}
