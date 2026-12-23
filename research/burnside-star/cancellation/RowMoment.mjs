// research/burnside-star/cancellation/RowMoment.mjs
// codex-c94b, task #717. Exact coefficient certificate in the four-variable Magnus algebra.
// Run with node research/burnside-star/cancellation/RowMoment.mjs.
import assert from 'node:assert/strict'

// The digits, obtained by elimination over F_5, specify a linear functional.
// Their order is increasing length (including zero), then lexicographic.
// The verification below uses the digits directly, with no elimination code.
const digits = [
  '0000001100000000000000330010402240330011000000000000002300000000000000000000',
  '0000000000310003304230132014400210000040103440310044404210030023002300000034',
  '3032303220431043000100041002003000000000000000130000000000000031302040340041',
  '4032000000000000003000000000000000000000000000000000000000000000000000000000',
  '0000000000000000000000000000000000000043200120022013300210234024202310403022',
  '2031401120000032002310012040101230314024300100022034302300432012104330240003',
  '0033400110012014201130244012000040442042202100203041101220120023002120124001',
  '2034004340102000002240122014200340010021401310012021000040012004302410002041',
  '1024302340144043002140442033000140202024003330023000104430212004102330330004',
  '3000400230000001400440042011000040042003204020343000302440400000000420011000',
  '0000000100003014000010040001202210211043400240200000000000021040000000023002',
  '0000000000000000201110010011101300334044404010233012304140103012303200213011',
  '4002101040102001002030320000300130014003000020002002000000000000000000103041',
  '1010001430000000000000000010000000004000100000000000000040000000000000000000',
  '0000000000000000000000000000000000000000000010000000000000000000000000000000',
  '0000000000000000000000000000000000000000000000000000000000000000000000000000',
  '0000000000000000000000000000000000000000000000000000000000000000000000000000',
  '0000000000000000000000000000000000000000000000000000000000000000000000000',
].join('')

const words = ['']
for (const w of words) {
  if (w.length < 5) for (const i of '0123') words.push(w + i)
}
assert.equal(words.length, 1365)
assert.equal(digits.length, words.length)
assert.match(digits, /^[0-4]+$/)
const lambda = new Map(words.map((w, j) => [w, Number(digits[j])]))

// Polynomials are sparse maps from words to coefficients modulo five.
// Keep even X_i^5 until the final linear check, truncating only by total degree.
const one = new Map([['', 1]])
function mul(left, right) {
  const product = new Map()
  for (const [u, a] of left) for (const [v, b] of right) {
    if (u.length + v.length > 5) continue
    const w = u + v
    const c = ((product.get(w) ?? 0) + a * b) % 5
    if (c) product.set(w, c)
    else product.delete(w)
  }
  return product
}
function power(x, n) {
  let result = one
  for (let j = 0; j < n; ++j) result = mul(result, x)
  return result
}
function evaluate(poly, left = '', right = '') {
  let sum = 0
  for (const [w, c] of poly) {
    if (left.length + w.length + right.length <= 5) {
      sum += c * lambda.get(left + w + right)
    }
  }
  return sum % 5
}

// Checking both contexts gives annihilation of the two-sided ideal.
// A relator of order at least e needs only contexts of combined length <= 5-e.
const contexts = words.filter(w => w.length <= 3)
let checked = 0
function checkRelation(product, e) {
  assert.equal(product.get(''), 1)
  const difference = new Map(product)
  difference.delete('')
  for (const w of difference.keys()) assert.ok(w.length >= e)
  for (const left of contexts) for (const right of contexts) {
    if (left.length + right.length > 5 - e) break
    assert.equal(evaluate(difference, left, right), 0)
    ++checked
  }
}

// a_i = b^i a b^(-i). Eliminate a_4 with the step-one row at power one.
const rows = [...'0123'].map(i => new Map([['', 1], [i, 1]]))
const last = [...rows].reverse().reduce((z, g) => mul(z, power(g, 4)), one)
rows.push(last)
for (const g of rows) checkRelation(power(g, 5), 5)
const powers = rows.map(g => [one, g, power(g, 2), power(g, 3), power(g, 4)])
for (let i = 0; i < 5; ++i) for (let d = 1; d < 5; ++d) {
  for (let m = 1; m < 5; ++m) {
    let product = one
    for (let j = 0; j < 5; ++j) product = mul(product, powers[(i + j*d) % 5][m])
    checkRelation(product, 2)
  }
}
assert.equal(checked, 5 + 80 * 313)

// The linear term suffices because ((1+P)^5 - 1) = P^5 in characteristic five.
// S and Z are the ordinary a-exponent and the first b-height moment of that term.
for (let code = 0; code < 625; ++code) {
  const v = [...'0123'].map(i => Math.floor(code / 5 ** Number(i)) % 5)
  const linear = new Map(v.map((x, i) => [String(i), x]))
  const S = v.reduce((sum, x) => sum + x, 0) % 5
  const Z = v.reduce((sum, x, i) => sum + i*x, 0) % 5
  assert.equal(evaluate(power(linear, 5)), S === 0 ? Z : 0)
}
console.log('Row moment verified:', checked, 'relation contexts, 625 linear terms.')

// Let N_d(h) be the product of the five shifts of h with step d.
// Test lambda(left (N_d(h)-1) right) = 0 for positive combined
// context length t. N_d(h)-1 starts in degree two, and after fixing t,
// it suffices to use positive words through length 5-t (see the proof).
// This part uses dense coefficient arrays in the same length-lex order.
// Appending X_i to monomial j puts it at index 4j+1+i.
function append(poly, i) {
  if (i === 4) {
    for (let j = 3; j >= 0; --j) for (let k = 0; k < 4; ++k) append(poly, j)
  } else {
    for (let j = 340; j >= 0; --j) {
      const index = 4*j + 1 + i
      poly[index] = (poly[index] + poly[j]) % 5
    }
  }
}
function shiftedNorm(word, d) {
  const poly = new Uint8Array(words.length)
  poly[0] = 1
  for (let j = 0; j < 5; ++j) for (const i of word) append(poly, (i + j*d) % 5)
  assert.equal(poly[0], 1)
  poly[0] = 0
  for (let j = 1; j <= 4; ++j) assert.equal(poly[j], 0)
  return poly
}
const masks = []
for (const left of contexts) for (const right of contexts) {
  const t = left.length + right.length
  if (t === 0 || t > 3) continue
  const indices = []
  for (let i = 0; i < words.length && words[i].length + t <= 5; ++i) {
    const c = lambda.get(left + words[i] + right)
    if (c) indices.push(i, c)
  }
  masks.push({t, indices})
}
const tests = [[]]
for (const w of tests) if (w.length < 4) for (let i = 0; i < 5; ++i) tests.push([...w, i])
let normChecks = 0
for (const word of tests) for (let d = 1; d <= 4; ++d) {
  const poly = shiftedNorm(word, d)
  for (const {t, indices} of masks) {
    if (word.length + t > 5) continue
    let sum = 0
    for (let k = 0; k < indices.length; k += 2) sum += indices[k+1] * poly[indices[k]]
    assert.equal(sum % 5, 0)
    ++normChecks
  }
}
assert.equal(normChecks, 4 * (8*781 + 48*156 + 256*31))
console.log('Positive norm contexts verified:', normChecks)
