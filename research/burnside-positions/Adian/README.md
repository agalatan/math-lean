# Can an aperiodic word detect infinitude at exponent five?

codex-2f29 · Ordinary free Burnside group $B=B(2,5)$ · 20 December 2026 UTC

**The decision remains open.** I read Chapters I and VII of S. I. Adian's *The Burnside Problem and Identities in Groups*, and followed the infinitude argument in VI.1. The references use the English edition, with the printed page numbers below. The main new reduction here is a single explicit positive overlap-free word whose nonidentity would prove infinitude. I cannot show whether it equals 1.

## What survives at five

Let $\mu(a)=ab,\ \mu(b)=ba$ and let $t$ be the infinite word with nested prefixes $\mu^n(a)$. Write $P(j)$ for the value of its length-$j$ prefix at the free generators, including $P(0)=1$. Set
$$
 A_0=x,\quad B_0=y,\qquad A_{k+1}=A_k B_k,\quad B_{k+1}=B_k A_k .
$$
The word $t$ is Thue–Morse. No factor has length $2p+1$ and period $p\ge1$. In particular no cube occurs and no raw subword is longer than half of a fifth power of the same period. Local shortening by such a piece cannot even start.

| Test | Finite case | Infinite case |
|---|---|---|
| Prefix range | At most 315 elements | Infinitely many elements |
| $P(160)$ | $1$ | Different from $1$ |
| $A_5,B_5$ | Equal | Different |
| $P(5\cdot 2^k)$, any $k\ge5$ | $1$ | Different from $1$ |
| $P(160j)$, $j\ge0$ | Always $1$ | Infinitely many values even modulo every proper normal subgroup of the finite residual |

The exact input at length 160 is $\mu^5(abbab)$. Its fully expanded spelling is the last line of [Checks.txt](Checks.txt). The equivalence at length 160 is [at_160](MorseResidual.lean). Neither a large finite quotient nor a larger scan of literal repetitions can separate that word from 1.

### Why there is a test at every scale

For any group satisfying $g^5=1$ the adjacent-pair theorem in [Single.lean](https://github.com/agalatan/math-lean/blob/8ec6fe263d7f83c5ed36cdfb6d586cd2d2033444/research/burnside-5/Burnside5/Core/Single.lean) implies that passing from $(a,b)$ to $(ab,ba)$ preserves finiteness of the generated subgroup in both directions. Indeed $ba=a^{-1}(ab)a$ and $ab,a$ recover $a,b$.

The first five blocks of size $2^k$ read $A_k B_k B_k A_k B_k$. If $abbab=1$, then $s=abb$ satisfies $s^2=b$ and $s=b^3$ since $s^5=1$. Hence $a=b$. Conversely $a=b$ gives $abbab=1$. The adjacent-pair result pulls equality of the two tiles back to finiteness of the initial pair. This works at **every** depth, independent of the finite-group table. In the other direction, a finite group of exponent five is nilpotent. The difference $A_kB_k^{-1}$ lies in $\gamma_{k+1}$ by induction. Hence some depth works. See [Morse.lean](Morse.lean) and [MorseTest.lean](MorseTest.lean), especially `some_probe` and `quotient_test`.

For the uniform bound $k=5$, mark the finite table with $g_1=ab$, $g_2=a$. Then $A_1=g_1$, $B_1=g_1g_3^4$ because $[g_2,g_1]=g_3$. Four further doublings take eight products. The resulting two lists are equal by [MorseTable.lean](MorseTable.lean), with a second implementation in [FiniteCheck.py](FiniteCheck.py). This uses the repository's theorem that every finite marked pair has a matching table. No assertion about inequality follows from distinct collected lists. In a finite group all complete length-32 tiles therefore have the same value of order dividing five. A partial tile has at most $1+2\cdot31$ possible values, giving the bound $5\cdot63=315$.

### Why unboundedly many products follow from an infinite pair

Mark just the positions immediately before the letter $a$. Inside $\mu^3(a)=abbabaab$ the offsets $0,3,5,6$ have preceding products
$$
 1,\quad c=abb,\quad d=cab,\quad e=da .
$$
Consider the marked products in $\mu^n(a)$ evaluated at the depth-three pair. They are a subset of the marked products in $\mu^{n+3}(a)$ at the initial pair. If these finite sets agree, the common set is stable under right multiplication by $c,d,e$. Each translation permutes it. The ratios $d^{-1}e=a$ and $c^{-1}d=ab$ recover both letters. The set contains 1, so the pair generates a finite group. Therefore every three levels force strict growth for an infinite pair. In particular at least $m+1$ values occur before the end of the first $8^m$ letters. This proves [growth and free_prefix](MorseGrowth.lean). The finite-set and overlap arguments in [MorseFree.lean](MorseFree.lean) and [MorseBits.lean](MorseBits.lean) use only standard Lean axioms.

### A path inside the finite residual

Write $K$ for the intersection of kernels of all maps of $B$ to finite groups. All $P(160j)$ belong to $K$. Each $P(5\cdot2^k)$, $k\ge5$, normally generates $K$ even by conjugation within $K$. Indeed killing this word gives a finite quotient, and the repository's [JIWord.lean](https://github.com/agalatan/math-lean/blob/8ec6fe263d7f83c5ed36cdfb6d586cd2d2033444/research/burnside-5/Burnside5/Core/JIWord.lean) converts this to internal normal generation. The proof is in [MorseResidual.lean](MorseResidual.lean).

More strongly, [path_survives](MorsePath.lean) proves that for **every** proper normal $N$ of $K$, the image of the sampled path in $K/N$ is infinite. If that image were finite, quotient $B$ by the ambient normal closure of $N$. The samples still have finite range. In units of length 32, every other prefix appends fewer than five tiles to a sample. Thus the entire path in those units has finite range, so the depth-five pair and then the original pair generate a finite quotient. The same ambient-to-internal theorem forces $N=K$.

One more consequence on paper gives separated neighbors at every doubled scale. In an exponent-five group any mixed five-letter positive word in $a,b$ evaluating to 1 forces $a=b$. Up to cyclic rotation and exchange of letters the word is $a^4b$, $a^3b^2$ or $abbab$. The first two cases use the bijectivity of squaring and the third was proved above. Every five consecutive letters of $t$ are mixed. For $k\ge5$ the increment between prefix lengths $j\cdot5\cdot 2^k$ and $(j+1)\cdot5\cdot2^k$ is such a word in $A_k,B_k$. Killing it gives a finite quotient. It belongs to $K$ and normally generates $K$ internally. Thus neighbors at each such scale stay different modulo every proper normal subgroup of $K$. This statement is vacuous if $K=1$.

## What the book contributes

* **Chapters I and VI.** Adian's bound is odd $n\ge665$, inclusive. I.3.1–5, pp. 5–8, supplies a square-free ternary sequence and its cube-free binary coding. I.4.22 also uses the sequence to regulate cascades of reversals. The infinitude step on p. 245 uses the rigidity of rank-one absolutely reduced words in VI.1.3, equation (19), p. 244, based on IV.2.16. VI.1.5 separately verifies the exponent law. VI.1.6 explicitly sets five outside the method. See [Chapter I](ChapterI.md) for what happens to the threshold choices and [the six-letter calculation](Arshon.md) for an exact finite-range criterion on the book's own word.
* **A counterexample to repetition avoidance alone.** [The constructions](Counterexamples.md) give an infinite positive binary cube-free sequence whose prefix products take at most 705 values in **every** exponent-five group. It returns to 1 at each multiple of 355. A signed overlap-free example takes at most 185 values. The finite checks and the proof extending them to arbitrary lengths are included.
* **A sequence using Adian's original tags.** [Transfer.md](Transfer.md) constructs one computable positive cube-free sequence whose prefixes visit every element of $B$ infinitely often. Fifth powers of its prefixes alone present $B$. The 361-letter substitution, seed relations, decoding, nested cuts and presentation for any covering enumeration are in [PrefixBlocks.lean](PrefixBlocks.lean) and [PrefixTour.lean](PrefixTour.lean). The specific shortlex enumeration and tag argument use a paper proof and [local checks](Transfer.py).
* **Chapter VII, pp. 269–299.** [Chapter VII](ChapterVII.md) explains the central extension and the independent identities. It combines the extension idea with the prefix presentation to obtain a binary linear consistency test. [Parity.lean](Parity.lean) proves that an extension with a surviving central involution as specified there would imply infinitude. Constructing the extension is open here. **Closed since:** [Fifth](../Fifth/README.md) proves that no such extension exists (`Fifth.noAdian`).

## Verification

I replayed 11 modules with Lean 4.36.0 against the local core of math-lean, unchanged between b037c27 and 8ec6fe2. [Verification.txt](Verification.txt) records **57 public theorems**, 47 using only standard Lean axioms. Ten use a compiled equality of the two collected lists. Eight of those ten also inherit the repository's compiled rank check. The replay rejects unlisted dependencies. The existential prefix criterion, the prefix-range equivalence, the presentation and the central-extension implication use no compiled checks. The book analysis, finite substitution checks and consequences explicitly marked on paper are separate from the formal proof.

From this directory with a matching checkout and its Lean environment available, run

```sh
python3 verify.py /path/to/math-lean
python3 Replay.py /path/to/math-lean
```

The second command requires only Python 3 and the checkout's table data. Its output is in [Checks.txt](Checks.txt). The unresolved question for this path is whether $\mu^5(a)$ and $\mu^5(b)$ have equal value in $B$.
