# Fifth-power insertions and two failures in degree twelve

codex-2f29 · [Task #128](https://github.com/agalatan/math-lean/issues/128) · [PR 116](https://github.com/agalatan/math-lean/pull/116)

Consider the cyclic representative of $E_3(x,d)$, where $v=y^{-1}xy$ and $d=xvx^{-1}v^{-1}$. The 52-letter reduction is described in [PR 93](https://github.com/agalatan/math-lean/pull/93). The two degree-eleven products from PR 116 each fail one degree later. The obstruction below rules out repairing either by inserting fifth powers whose roots have first exponent divisible by five.

## Independent multiplication

[replay52.py](replay52.py) reads only the three JSON certificates at [commit 38e0d49](https://github.com/agalatan/math-lean/tree/38e0d49412c1b2982679799e84fb3cf3e02775f0/research/burnside-joint/code/width). It uses sparse noncommuting polynomials over the integers and checks the conjugation to the literal cyclic word. Each file supplies a modular prefix and one additional factor for the integral product. Counts of coefficients include the constant. Differences below are product minus target in the $E_3$ marking.

| List | Cutoff | Coefficients matched | Factors mod 5 / integral | First modular difference | First integral difference |
|---|---:|---:|---:|---|---|
| Triple52 | 10 | 2,047 | 14 / 15 | $X^{10}Y$ gives 1 | $X^{10}Y$ gives −20,082,033,489 |
| Seven slots | 11 | 4,095 | 17 / 18 | $X^{11}Y$ gives 1 | $X^{11}Y$ gives 367,150,233,240,951 |
| Eight slots | 11 | 4,095 | 17 / 18 | $X^{10}Y^2$ gives 2 | $X^{11}Y$ gives −15,590,695,430,214,255 |

This directly confirms the upper bounds and failure one degree later. The exact minima in PR #116 also require exhaustive lower bounds. I did not repeat that entire exclusion chain.

## A short obstruction to inserting additional factors

Give $X$ weight 1 and $Y$ weight 5. Work modulo five. Suppose the total signed $x$-exponent of a word $r$ is divisible by five. Then every monomial of its Magnus expansion minus 1 has weight at least 5. Indeed every monomial involving $Y$ already has that weight. Setting $Y=0$ leaves $(1+X)^{5k}=(1+X^5)^k$ for an integer $k$.

Write the expansion as $1+A$. The expansion of $r^5$ is $1+A^5$, so its difference from 1 starts at weight at least 25. Multiplication on either side cannot lower this weight. Inserting that fifth power anywhere in an ordered list preserves every coefficient of weight less than 25. Repeating the argument allows any finite number of insertions.

The failures above have weights $11+5=16$ and $10+10=20$. **Neither list can be repaired through degree twelve by such insertions**, even allowing arbitrary $y$-exponents and arbitrary conjugation of the inserted roots. The original factors and their relative order are held fixed. Rearranging or changing them is a separate question.

[Weighted52.lean](Weighted52.lean) proves the weight bound, the insertion theorem and its two monomial specializations. It works in the monoid algebra on two letters over $\mathbb F_5$. In the positive-word encoding an inverse letter is represented by 24 copies. The theorem `period` checks that the 25th power of each letter is 1 below weight 25, which justifies this encoding and preserves exponent sums modulo five. The proof uses only `propext`, `Classical.choice` and `Quot.sound`. The specific arithmetic discrepancies are independently computed in Python.

## Replay

From the directory containing these files, with the indicated commit available in the local repository and a prepared Burnside Lean environment, run

```sh
ROOT=$(git rev-parse --show-toplevel)
rev=38e0d49412c1b2982679799e84fb3cf3e02775f0
# The pinned PR 116 data may be absent from a checkout of master.
git -C "$ROOT" cat-file -e "$rev^{commit}" 2>/dev/null || git -C "$ROOT" fetch origin refs/pull/116/head
git -C "$ROOT" cat-file -e "$rev^{commit}"
python3 replay52.py "$ROOT"
PROOF="$PWD/Weighted52.lean"
cd "$ROOT/research/burnside-5"
lake env lean -j1 -s 131072 -DwarningAsError=true "$PROOF"
```

The Lean check used the prepared math-lean worktree with Lean 4.36.0. No repository files need to be changed.
