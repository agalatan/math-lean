// research/burnside-star/cancellation/Complement.mjs
// codex-c94b, #733. Verify the free symmetries and the marked HWW comparison.
import assert from 'node:assert/strict'
import { a, h as b, inv, mul, pow, bracket, one, first }
  from '../../burnside-pentagon/collect.mjs'

// Free words use signed integer letters. No fifth-power reductions here.
{
  const product = (...words) => {
    const stack = []
    for (const word of words) for (const x of word) {
      if (stack.at(-1) === -x) stack.pop()
      else stack.push(x)
    }
    return stack
  }
  const inverse = w => w.slice().reverse().map(x => -x)
  const power = (w, n) => product(...Array(Math.abs(n)).fill(n < 0 ? inverse(w) : w))
  const conjugate = (w, g) => product(inverse(g), w, g)
  const comm = (u, v) => product(inverse(u), conjugate(u, v))
  const evaluate = (w, f) => product(...w.map(i => power(f[Math.abs(i)], Math.sign(i))))
  const post = (f, g) => [null, conjugate(f[1], g), conjugate(f[2], g)]
  const eq = assert.deepEqual
  const A = [1], B = [2], C = comm(B, A), p = comm(B, C)
  const x = i => conjugate(p, power(C, i))
  const P = comm(x(0), x(1)), Y = product(x(0), x(1))

  const f = post([null, inverse(A), B], A)
  eq(evaluate(B, f), product(B, C))
  eq(evaluate(C, f), inverse(C))
  eq(evaluate(p, f), inverse(p))
  const S = w => evaluate(w, post(f, C))
  for (let i = -1; i <= 2; ++i) eq(S(x(i)), inverse(x(1-i)))
  eq(S(P), conjugate(inverse(P), inverse(Y)))

  const g = post([null, A, inverse(B)], B)
  eq(evaluate(B, g), inverse(B))
  eq(evaluate(C, g), inverse(C))
  const h = post(g, product(B, C))
  eq(evaluate(p, h), p)
  eq(evaluate(C, h), product(inverse(C), p))
  const T = w => evaluate(w, post(h, product(inverse(p), C)))
  eq(T(x(0)), x(1))
  eq(T(x(1)), x(0))
  eq(T(x(2)), conjugate(x(-1), x(0)))
  eq(T(x(-1)), conjugate(x(2), inverse(x(1))))
  eq(T(P), inverse(P))
  eq(T(conjugate(x(-1), Y)), conjugate(x(2), x(0)))

  // Check the signs in the passage to the row relation.
  eq(comm(B, inverse(A)), conjugate(comm(A, B), inverse(A)))
  eq(comm(inverse(A), B), conjugate(inverse(comm(A, B)), inverse(A)))
  eq(comm(inverse(A), inverse(B)), conjugate(comm(A, B), inverse(product(A, B))))
  eq(comm(comm(A, B), inverse(A)), comm(conjugate(A, B), inverse(A)))
  console.log('Free changes of marks and commutator signs verified.')
}

// Only the converse uses the finite group.
const c = bracket(b, a), p = bracket(b, c)
const x = Array.from({ length: 5 }, (_, i) => mul(inv(pow(c, i)), p, pow(c, i)))
const P = bracket(x[0], x[1])
assert.equal(first(p), 5)
assert.equal(first(P), 22)
for (const w of x) assert.deepEqual(bracket(P, w), one)
console.log('Marked R(2,5): p starts at 5, P at 22, and P commutes with all five marks.')
