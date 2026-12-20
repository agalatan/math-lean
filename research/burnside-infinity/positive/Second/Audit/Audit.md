# Audit of the width-20 exclusion for UV⁻¹

The central search and second extension support the lower bound of 21 signed conjugates of powers of positive roots of length at most nine. These checks do not bound width 21 in that quotient, nor do they impose any lower bound of 21 for unrestricted roots.

## Independent search

I checked that the tower's `split` and `split.names` agree with the files from the central calculation. [allsecond.cpp](allsecond.cpp) uses the same split, with an independent search implementation. Instead of storing up to three fixed atoms in a hash table, it stores up to four and generates the other at most three. It enumerates the coefficients on each reversed pair directly in $[-2,2]^2$ at fixed difference, and stores the 18 coordinates in two 9-digit blocks. It retains all equal keys by linear probing. It allows up to two repetitions of each signed fixed atom and discards opposite pairs in either portion generated together. A central minimal representative always admits such a split. The run covered 1,344 antisymmetric solutions within budget, 2,500,462,548 choices on the paired atoms and 973,237,912 probes before checking collisions. The 14 distinct signed multisets matched the original list exactly. There was one of length 19 and thirteen of length 20.

A signed multiset can be shortened by at least two whenever opposite copies occur, at least four equal copies occur, or two length-reducing triples occur on disjoint atoms. This contradicts the preceding lower bound 19 within length 20. The only possible omitted classes are therefore a zero atom appended to the length-19 solution or the replacement of two equal atoms in it by three opposite copies. The length-19 solution has exactly two doubled types, and the zero atom has the four signed lifts $a^{\pm5},b^{\pm5}$ as roots. This gives another 288+72+72 choices to check. The original 14 multisets have 1396 choices. In total [verify.py](verify.py) checks 1828 lifts, counting assignments to slots of identical type separately. Of them 32 pass the two integer exponent equations. Their conjugation displacement spaces have dimensions 17, 18, 19 with counts 16, 7, 9. Adjoining the residue raises the rank in each case.

## The second extension

[auditpc.cpp](auditpc.cpp) takes the final table as data, so validity of the exclusion does not require the table construction to find all possible extensions. It checks all 130039 critical pairs directly by inserting from the left. The checker includes all shifts 1 through 4 of a fifth power against itself, both orientations of a swap against a fifth power, and the overlapping decreasing triples. It also checks all 129 images of the roots raised to their fifth powers and of U,V by a separate right-insertion procedure. In the latter the old suffix on generators 35–67 is set aside after its action is recorded. It is then restored with carries after collecting a lower pair.

Termination follows by induction on the size of the terminal alphabet. Its least letter cannot increase in count. In an infinite reduction, after a finite prefix the count would be constant. The segment preceding the first occurrence of that letter then undergoes only reductions on larger letters and occasional deletions of its last letter when this least letter swaps left. Such an evolution is finite. Indeed one can leave all deleted letters frozen on the right, simulating each reduction on the current active prefix. Infinitely many such reductions would contradict termination on the larger alphabet, and finitely many reductions only allow finitely many deletions. The first occurrence is therefore eventually stationary. Apply the same argument to each subsequent occurrence, then to the suffix. This excludes an infinite reduction. Thus the critical pair check gives unique normal forms, since disjoint reductions commute and every overlap is included. This monoid is a group by descending induction on the letters, since every generator has fifth power a product of already invertible letters.

The kernel on generators 35–91 is abelian. Two coordinates have order 25, with the independent carries $35^5=68$, $36^5=70$. The two generators 1 and 2 act by central displacements. In a normal form $U=g u$, $V=g v$ with the common base prefix $g$, the tested element $uv^{-1}$ is conjugate to $UV^{-1}$, so arbitrary conjugators suffice. The displacement of a signed power of a primitive root is the corresponding signed multiple of its two displacements. Omitting this multiplier in favor of allowing both full lines is a safe relaxation, and [verify.py](verify.py) includes the actual multiplier even when it vanishes. The order of product factors does not matter in this abelian kernel. All possible cyclic rotations and proper powers are covered by lifting each coordinate to every signed primitive root multiplicity with total root length at most nine. The integer test uses the exponent sums of the actual selected roots, preserving signs.

Run in this directory after generating `split` via `Split.py` in the parent directory. The supplied `allhits` can also be used for a quick check.

~~~sh
c++ -O3 -std=c++17 auditpc.cpp -o pc
./pc ../run0/group2.txt ../level2
c++ -O3 -std=c++17 allsecond.cpp -o check
./check <../split >allhits
python3 -B verify.py
~~~
