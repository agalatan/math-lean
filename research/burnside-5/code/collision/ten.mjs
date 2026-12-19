// codex-8e3d, #60. Adapted from the supplied Burnside-Collision/Syllable8.mjs.
// See ../../notes/SPECTRAL.md. Each digit is one alternating power, c first.
import assert from 'node:assert/strict'
const rotate = (w, n) => w.slice(n) + w.slice(0, n)
const inverse = w => [...w].reverse().map(x => 5 - x).join('')
const scale = (w, a, b) => [...w].map((x, i) => x * (i % 2 ? b : a) % 5).join('')

// Class of a relator on the FIXED pair, still written c-first.
// Rotating by one switches the starting factor. Inversion also switches it.
function fixed(w) {
  let best = w
  for (let j = 0; j < 10; j += 2) {
    for (const v of [rotate(w, j), rotate(inverse(w), j + 1)]) if (v < best) best = v
  }
  return best
}

// For testing a whole presentation we can also re-mark the pair by
// swapping the generators or taking their nonzero powers.
function orbit(w) {
  const words = new Set()
  for (const t of [w, inverse(w)]) for (let j = 0; j < w.length; j++) {
    for (let a = 1; a < 5; a++) for (let b = 1; b < 5; b++) words.add(scale(rotate(t, j), a, b))
  }
  return [...words].sort()
}

// Necessary condition from the marked quotient V_R = UT_3(F_5).
function trivialImage(w) {
  let x = 0, y = 0, z = 0
  for (let i = 0; i < 10; i += 2) {
    x += Number(w[i])
    y += Number(w[i+1])
    z += x * Number(w[i+1])
  }
  return !(x % 5 || y % 5 || z % 5)
}

const letters=[0,1,2,3], inv=w=>w.slice().reverse().map(x=>x^1);
const fifth=w=>Array(5).fill(w).flat();
const decode=row=>Array.from(row,(q,i)=>Array(q>2?5-q:+q).fill(2*(i%2)+(q>2?1:0))).flat();

const basic = [fifth([0]), fifth([2])]
for (const a of [1,2]) for (const b of [1,2,3,4]) basic.push(fifth(decode(String(a)+b)))

// Each new name denotes a right coset of <c>, possibly one already named.
// Identifications follow only from inverse edges and scans of actual relators.
// The final complete table by itself would give no upper bound.
function index(...rows) {
  const rels = rows.map(decode).concat(basic)
  if (['11221324','11223143','11224433'].includes(rows[0])) {
    for (let n = 0; n < 16; n++) {
      rels.push(fifth(Array.from({length: 4}, (_, i) => 2 * (i % 2) + ((n >> i) & 1))))
    }
  }
  const starts=letters.map(()=>[]);
  for(const w of rels) for(const z of [w,inv(w)])
    for(let i=0;i<z.length;i++)starts[z[i]].push(z.slice(i+1).concat(z.slice(0,i)));
  // Repeated rotations of a fifth power need only be scanned once.
  for (const x of letters) starts[x]=[...new Map(starts[x].map(w=>[w.join(''),w])).values()]
  const parent=[0], graph=[[0,0,0,0]];
  let count=0;
  function fresh() {
    const n=parent.length;
    if(n>200000)throw Error('Limit reached at '+rows.join(' '));
    parent.push(n);
    graph.push([0,0,0,0]);
    count++;
    return n;
  }
  function root(a) {
    while(a!==parent[a])a=parent[a]=parent[parent[a]];
    return a;
  }
  const step=(a,x)=>root(graph[root(a)][x]);
  const pending=[], toMerge=[];
  function connect(a,x,b) {
    const f=step(a,x), r=step(b,x^1);
    if(f) {if(f!==b)toMerge.push(f,b); return}
    if(r) {if(r!==a)toMerge.push(r,a); return}
    graph[a][x]=b;
    graph[b][x^1]=a;
    pending.push(a,x,b);
  }
  function identify() {
    while(toMerge.length) {
      let a=root(toMerge.pop()),b=root(toMerge.pop());
      if(a===b)continue;
      if(a>b)[a,b]=[b,a];
      parent[b]=a;
      count--;
      for(const x of letters) {
        const c=root(graph[b][x]);
        if(!c)continue;
        const f=step(a,x);
        if(f) {if(f!==c)toMerge.push(f,c)}
        else {graph[a][x]=c; pending.push(a,x,c)}
        const r=step(c,x^1);
        if(r) {if(r!==a)toMerge.push(r,a)}
        else {graph[c][x^1]=a;pending.push(c,x^1,a)}
      }
    }
  }
  // For a known edge a --x--> b scan a cyclic relator xw from b back to a.
  function scan(a,b,w) {
    let i=0,j=w.length-1,z;
    while(i<=j&&(z=step(b,w[i]))) {b=z;i++}
    if(i>j) {if(a!==b)toMerge.push(a,b);return}
    while(i<j&&(z=step(a,w[j]^1))) {a=z;j--}
    if(i===j)connect(b,w[i],a);
  }
  function propagate() {
    while(pending.length) {
      const b=pending.pop(),x=pending.pop(),a=pending.pop();
      for(const w of starts[x]) {
        scan(root(a),root(b),w);
        identify();
      }
    }
  }
  const base=fresh();
  connect(base,0,base);
  propagate();
  for(let a=1;a<parent.length;a++) if(root(a)===a)
    for(const x of letters) if(!step(a,x)) {connect(root(a),x,fresh()); propagate()}
  let survivors=0;
  for(let a=1;a<parent.length;a++) if(root(a)===a) {
    survivors++;
    for(const x of letters) {
      assert(step(a,x)>0);
      assert.equal(step(step(a,x),x^1),a);
    }
    for(const w of rels)assert.equal(w.reduce(step,a),a);
  }
  assert.equal(step(base,0),base);
  assert.equal(survivors,count);
  return [survivors,parent.length-1];
}

// Recheck the <=8-syllable lemma on arbitrary pairs, without the HWW filter.
const short = []
for (const length of [2, 4, 6, 8]) {
  const todo = new Set()
  for (let i = 0; i < 4 ** length; i++) {
    todo.add(Array.from({length}, (_, j) => 1 + ((i >> (2*j)) & 3)).join(''))
  }
  while (todo.size) {
    const part = orbit(todo.values().next().value)
    for (const v of part) assert(todo.delete(v))
    let w = part[0]
    // A square can be cancelled in a group of exponent five.
    while (w.length % 4 === 0 && w === w.slice(0, w.length/2).repeat(2)) w = w.slice(0, w.length/2)
    short.push([w])
  }
}
check(short, 349)

// Exhaust all 4^10 strings, testing the quotient before taking orbits.
const candidates = new Set()
for (let i = 0; i < 4 ** 10; i++) {
  let w = ''
  for (let j = 0; j < 10; j++) w += 1 + ((i >> (2*j)) & 3)
  if (trivialImage(w)) candidates.add(w)
}
console.log('Heisenberg kernel strings', candidates.size)
const classes = new Map()
while (candidates.size) {
  const part = orbit(candidates.values().next().value)
  for (const v of part) assert(candidates.delete(v))
  classes.set(part[0], part)
}
assert.equal(classes.size, 32)
const forced = classes.get('1111111111')
assert.equal(forced.length, 16)
for (const w of forced) assert.equal(w, w.slice(0, 2).repeat(5))

// Do not assume a hard row holds or fails. Keep all of its spellings.
const hard = ['1112214224', '1112234123', '1122132143']
const remaining = hard.flatMap(w => classes.get(w))
assert.equal(remaining.length, 800)
const other = [...new Set(remaining.map(fixed))]
assert.equal(other.length, 80)
for (const w of other) assert.equal(remaining.filter(t => fixed(t) === w).length, 10)

function check(batch, expected) {
  let count = 0, maxIndex = 0, maxNames = 0
  for (const rows of batch) {
    const [bound, allocated] = index(...rows)
    maxIndex = Math.max(maxIndex, bound)
    maxNames = Math.max(maxNames, allocated)
    count++
  }
  assert.equal(count, expected)
  assert(maxIndex <= 15625)
  console.log({count, maxIndex, maxNames})
}
check([...classes.keys()].filter(w => !hard.includes(w) && w !== forced[0]).map(w => [w]), 28)
// Only normalize the first relator. The second runs over ALL fixed-pair
// classes except its class. This is crucial for simultaneous relations.
check(hard.flatMap(w => other.filter(t => t !== fixed(w)).map(t => [w, t])), 3 * 79)
console.log('At most', forced.length + 10, 'extra returns beyond free cancellation.')
