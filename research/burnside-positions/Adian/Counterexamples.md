# Cube-free sequences can have finitely many prefix products at exponent five

There is a positive binary cube-free infinite word beginning with `ab` whose prefix products take at most **705** values in every group satisfying \(g^5=1\), for every choice of \(a,b\). Every prefix of length divisible by 355 evaluates to the identity. With inverse letters allowed there is even a freely reduced **overlap-free** version with at most **185** values and returns at multiples of 95. Here an overlap is a factor of length \(2p+1\) and period \(p>0\).

This rules out a separation argument based solely on cube avoidance. It does not show a collision for the particular unmodified Arshon sequence in Adian's book. The two constructions below use only the exponent law. All finite combinatorial checks are in `check_codes.py`, which requires only Python 3.

## Positive words

In this paragraph capitals denote positive words. Put
\[
 A=\mathtt{ababa},\quad S=\mathtt{babab},\quad D=\mathtt{abaabbaab},\quad
 B=D^2\mathtt a,\quad T=D[2..9]D^2.
\]
Here \(D[2..9]\) omits its first letter. Thus \(AS=(ab)^5\) and \(BT=D^5\). In every group of exponent dividing five, \(S=A^{-1}\) and \(T=B^{-1}\). Put \(X=BABAB,\ Y=STSTS\). The factorization
\[
 X\,(ABABA)=(BA)^5
\]
gives \(X=(ABABA)^{-1}=Y\). The two distinct positive words have length 67. A common suffix now gives a uniform substitution
\[
 K(a)=X\mathtt{baab},\qquad K(b)=Y\mathtt{baab}.
\]
Each image has length 71 and both have the same value \(g\). The finite checks below show that \(K\) sends cube-free inputs to cube-free outputs. Thus in \(K(w)\), where \(w\) is any infinite cube-free word over \(a,b\), each prefix product is \(g^i u\), with \(0\le i<5\) and \(u\) a proper prefix of either block. There are at most \(5(1+2\cdot70)=705\) choices.

For a substitution whose **individual letters** evaluate to the identity, first apply \(F(a)=\mathtt{abaab}, F(b)=\mathtt{babba}\), then \(K\). The map \(F\) preserves cube avoidance. Both images of \(K\circ F\) have value \(g^5=1\) and length 355. Taking \(w\) to begin with \(a\) gives an output beginning with \(ab\).

## A shorter construction with inverse letters

In monospaced signed words, `A` and `B` mean the inverse letters. Put \(P=\mathtt{abAB}\), \(Q=\mathtt{abABab}\). As literal words
\[
 P^5=Q U V,\qquad Q^5=Q W Z,
\]
where \(U=\mathtt{ABabABa}, V=\mathtt{bABabAB}, W=Z=Q^2\).
Then \(UV=WZ\) and therefore
\[
 H(a)=U^{-1}W=VZ^{-1}=H(b)
\]
as group elements. The distinct literal words are

- `AbaBAbaabABababABab`
- `bABabABBAbaBABAbaBA`

They have length 19. The same proof as for \(K\) gives the bound \(5(1+2\cdot18)=185\), with returns at multiples of 95. The substitution \(H\circ F\) preserves cube avoidance and maps both letters to the identity. For overlap avoidance, apply \(H\) directly to an overlap-free binary word such as Thue–Morse. Both images of \(H\circ F\) are individually overlap-free, but the infinite overlap-free construction only needs \(H\).

For completeness, iterate \(a\mapsto ab,b\mapsto ba\) from \(a\). An overlap of odd period \(p\) in the image would force the first \(p+1\) letters of the overlap to alternate. Any equal adjacent pair there would recur at distance \(p\), whereas such pairs occur only across block boundaries. Alternation contradicts equality at distance \(p\) for odd \(p\). For even \(p\), reading every second letter of the overlap gives an overlap of period \(p/2\) in the input or its complement. This proves overlap avoidance at all stages and in the nested limit.

## Why the finite checks suffice

For each uniform map of block length \(L\), its two initial letters differ, and neither image occurs off the block boundary in a concatenation of two images. The latter is eight substring tests. Exhaustively checking the images of every cube-free binary word of lengths 1 through 7 covers 98 inputs. The respective counts are \(2,4,6,10,16,24,36\). In the signed case this also checks free reduction across every possible boundary.

If a cube has period \(p<2L\), its length is less than \(6L\). It meets at most seven blocks. If \(p\ge 2L\), its first third contains a complete block. The matching copy one period later is aligned by the substring test, so \(p=dL\). Each third contains exactly \(d\) block starts, even if the cube begins inside a block. Reading the initial letters at these starts gives three equal consecutive sequences of \(d\) input letters. This contradicts cube avoidance.

For \(H\), the final letters also differ. Check the images of the 36 overlap-free binary words of lengths 1 through 5, with counts \(2,4,6,10,14\). An overlap of period \(p<2L\) meets at most five blocks. Otherwise the same alignment argument forces \(p=dL\). Starting in block \(i\) at offset \(r\), equality at distance \(p\) covers the suffix of block \(i\) from \(r\) onward, all intermediate blocks, and the prefix of block \(i+d\) up to and including \(r\). The last letter of the suffix and the first letter of the prefix identify their respective blocks. Therefore input letters \(i+j\) and \(i+j+d\) agree for all \(0\le j\le d\), an overlap.

## Reading Adian, Chapter VI

- I.3.1–3.5, pp. 5–8 (`IMG_6627`–`6630`), first construct square-free ternary words and then code them by \(12,121,1221\) to obtain the nested binary cube-free words. I.4.34, p. 22 (`6644`), defines \(\mathscr A_1\) by free reduction and absence of normalized rank-one 9-powers.
- IV.2.15–16, p. 174 (`6795`), supply the separation step. If a rank-one periodic \(q\)-power is absent, II.4.8 and IV.1.3 rule out active kernels at every rank. Each rank equivalence descends one rank by IV.2.15 and rank zero is literal equality. VI.1.3, p. 244 (`6865`), applies it as (19) on \(\mathscr A_1\). VI.1.5, p. 245 (`6866`), cites I.3.2 at the infinitude step. For two positive letters the binary coding is explicit in I.3.3–5. VI.2.15, p. 253 (`6874`), even uses all freely reduced eighth-power-free words.
- VI.1.4–5, pp. 244–245, separately construct the group via coupling and establish the exponent law via VI.1.2 and IV.2.37, p. 188 (`6809`). With \(q=90\) (p. 1, `6623`), the proof works with powers through \(n-3q\) and compares \(A^{3q}\) with \(A^{3q-n}\). Its own required range \(3q\le n-3q\) fails at five even for a positive integer \(q=1\). VI.1.6 flags five explicitly. VI.2.6, pp. 248–249 (`6869`–`6870`), proves (33), identifying equality of the model classes with equality in the ordinary free Burnside group. Infinitude alone only requires a quotient onto the infinite model.
- VI.2.11–13, pp. 250–252 (`6871`–`6873`), introduce \(B_{i+1}=(B_i a_{t_i})^{37}\) to exhibit new elementary periods at successive ranks in a proof about finite presentation. This is a different sequence. Modulo the exponent-five law the recurrence becomes \(b_{i+1}=(b_i a_{t_i})^2\), giving no separation by itself.
- VI.3.1–8, pp. 254–266, concern centralizers, conjugacy and embeddings. VI.3.9, pp. 266–268, modifies selected rank-one reversal exponents to a proper divisor \(k\ge665\) of \(n\). The proof on p. 267 is in `IMG_6888.jpg`, whose text file is empty of mathematics. There is no such divisor of five.

A possible narrower target is to fix *one* sequence \(w\) and rule out the identity on every nonempty factor of \(w\). This is equivalent by cancellation to pairwise distinct prefix products. If only infinitude of the prefix image is needed, it suffices to do so on factors between an infinite selected set of cuts. The constructions above show why the choice of sequence and the extra invariant matter.
