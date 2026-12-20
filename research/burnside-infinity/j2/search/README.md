# J₂ and its square in exponent five

The input, in signed generators with A = a⁻¹ and B = b⁻¹, is

    aabABABaBBabAbABababABBABaBabAABabbabAbbAB

The spelling agrees with [the definition of J₂](https://github.com/agalatan/math-lean/blob/626fc4e273c2fae1bd304abcac7f9d7a57480da5/research/burnside-5/Burnside5/Pentagon/J2.lean#L80). Every reduction in the signed search preserves triviality in any group of exponent five. The search did not settle whether J₂ is trivial in B(2,5).

## What squaring changes

For every element g of an exponent-five group, (g²)³ = g⁶ = g. Thus proving g² = 1 is sufficient. J₂² has 84 letters, with no free cancellation at the join. Putting two fifth powers before it, putting one before each copy, and squaring the product with the two inserted fifth powers all left the same minimum of 84 in the bounded searches. See [the full table and commands](Two/README.md).

There is also a way to vary the join. Split the cyclic word into U and V. If (UV)(VU) = 1, rotation gives U²V² = 1, hence U² = (V⁻¹)². Cubing gives U = V⁻¹. Conversely UV = 1 makes both rotations trivial. This works even though the two rotations can represent different elements.

At cuts 7 and 41 the product of rotations begins with aBBa and ends with AbbA. Removing the two inverse ends gives the following 76-letter test.

    bAbABababABBABaBabAABabbabAbbABaabABABBaabABABaBBabAbABababABBABaBabAABabbab

[J2Square.lean](J2Square.lean) checks both equivalences, the literal spellings and the lengths. It uses Mathlib with Lean 4.36.0. Run lake env lean J2Square.lean in a matching Mathlib workspace. The enumeration results are separate computer experiments.

## Restricted quotient

Two collection implementations agree on all 43 prefixes, including the empty word. At length 39 the x₃₄ coordinate is 4. In this collector [b,a] = b⁻¹a⁻¹ba. The first 40 letters collect to x₁x₂x₃ = ab[b,a] = ba. The remaining letters A and B give b, then 1. All 34 coordinates vanish. This uses the relations of R(2,5). To conclude the same in B(2,5) requires another argument.

Inspect [the prefix table](HWW/prefix.csv). In HWW run `node Check.mjs`, `python3 Literal.py` and, after generating the orbit below, `node Images.mjs`. The two prefix checks compare independently against the table using the same [HWW data](../../../burnside-pentagon/hww.json).

## Additional searches

* [SeedSearch](SeedSearch/AllSeeds.md) tests every base through 12 with up to three subsequent moves of periods at most 12 and no cap on signed length.
* [Syllables](Syllables/Syllables.md) allows basis changes at each step. [Two inserted powers](Two/Syllables/TwoFifths.md) and [the square](Two/Syllables/squared/Square.md) include separate free-product searches. Their caps count alternating syllables.
* Orbit.py enumerates 3,943 representatives, with up to eight changes of generators and signed lengths up to 90 after normalization. HWW/Images.mjs checks all of them in the restricted quotient. The 189 representatives of lengths 44 through 56 in through56.txt were also used with one inserted fifth power through length 12. With a 65-letter cap the search visited 14,656,673 cyclic words. The six shortest have length 42 and are symmetry images of J₂.
* All 42 cyclic cuts of J₂ with a single power of base length up to 12 gave 44,640,960 trials, 147,517 starting classes within 66 letters and 10,112,778 visited classes. The minimum remained 42. Orders12.cpp checks the cyclic equivalence of left and right insertion.
* Exact.cpp separately tests every single base through 10 under the nonincreasing moves with at least two and a half copies. It reached no word below 42.
* FiveRows.py checks a five-block decomposition and a limitation of a proposed argument. In the group of upper unitriangular 4 by 4 matrices over the field of five elements a row of five elements and its reverse can both multiply to 1 while the row of individual squares has nontrivial product. This example concerns the inference from those two products only.

Run the following from the J2 directory with assertions enabled.

~~~sh
python3 -B Orbit.py
awk 'length >= 44 && length <= 56' J2orbit.txt > through56.txt
node HWW/Images.mjs
for t in Saturate Exact Orders12
do
  c++ -std=c++17 -O3 "$t.cpp" -o "$t"
done
./Orders12
./Saturate 12 66 1 1 14000000 < J2.txt
./Saturate 12 65 0 1 17000000 < through56.txt
for i in 0 1 2 3
do
  ./Exact 10 "$i" 4
done
c++ -std=c++17 -O3 Full.cc -o Full
./Full 65
./Saturate 10 65 0 1 2000000 < J2.txt
python3 FiveRows.py
~~~
