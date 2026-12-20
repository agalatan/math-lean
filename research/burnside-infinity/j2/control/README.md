# How to recover the 23 fifth powers of J₁

Capitals stand for inverse letters. The problem is to derive the following word in the free group as a product of fifth powers.

~~~text
aabAABaBBabAbbABababABABaBabAbABabbabABBAB
~~~

There are two different checks. [J1.lean](../../../burnside-widths/lean/magnus/J1.lean) checks that the saved product is correct. [reconstruct.py](reconstruct.py) finds the five pieces, finds a helper, searches for the cancellations, and regenerates the 23 roots in exactly the saved order. It reads [J1.txt](../../../burnside-widths/data/J1.txt) only after generating the list.

The original argument appears in [Burnside-Pentagon, sections 1 and 2](https://github.com/agalatan/math-lean/blob/626fc4e273c2fae1bd304abcac7f9d7a57480da5/research/burnside-5/sources/Burnside-Pentagon.tex#L86-L239). It uses the pentagon formed by conjugates of the shear in a semidirect product. [pentagon.py](pentagon.py) follows that choice of rotation. The following reconstruction uses the original orientation of the 42 letters. The small search is a reproducible way to rediscover the auxiliary words, without making a claim about the original search history.

## Finding five related pieces

Use the automorphism $\sigma(a)=ab^{-1},\ \sigma(b)=b$ in the free group of exponent five. It satisfies $\sigma^5=1$. For each nonempty prefix $w$ of the displayed word and each step $k=1,2,3,4$, concatenate the five images $\sigma^{kj}(w)$ for $j=0,1,2,3,4$. Freely reduce each image and shorten its runs of $b$ modulo five. Compare the concatenation literally with the target. Exactly one pair passes this spelling test. It gives $k=2$ and $w=\mathtt{aabAAB}$.

~~~text
aabAAB | aBBabAbbAB | ababABAB | aBabAbAB | abbabABBAB
~~~

This explains the obstacle to a direct reduction. The multipliers are five different images of the same word. A test looking for consecutive copies cannot see the relation. [Probe.lean](Probe.lean) checks that neither the cyclic word nor its square contains a segment longer than two periods. For a period $p<42$ the check compares two length-$(p+1)$ intervals starting $p$ letters apart at each of the 42 offsets. Every comparison fails. Larger periods cannot fit more than twice in 84 letters.

## Why this particular product equals one

A product of five shifted images need not vanish just because the shift has order five. The key is to find $c$ satisfying

$$c\sigma(c)\sigma^2(c)\sigma^3(c)\sigma^4(c)=1,\qquad c\sigma(w)=w\sigma^2(c).$$

Searching freely reduced words by increasing length finds $c=\mathtt{ABa}$. The first identity reduces in two ordinary fifth-power moves, the second in three. The first lines printed by [reconstruct.py](reconstruct.py) give the reductions. In the semidirect product, if $sxs^{-1}=\sigma(x)$ and $s^5=1$, this says that $C=cs$ has fifth power one and commutes with $g=ws^2$. Therefore $gC^{-2}$ lies in the exponent-five subgroup and commutes with $C$. Its fifth power and that of $C$ are both one, hence $g^5=1$. Expanding $g^5$ gives exactly the five pieces above, after reducing runs of $b$.

The same step can be read entirely in the original group. Write $c_i=\sigma^i(c)$, $w_i=\sigma^i(w)$, $C_j=c_0\cdots c_{j-1}$, and $z=w_0C_2^{-1}$. The second identity gives $C_jw_j=w_0c_2\cdots c_{j+1}=zC_{j+2}$, including $j=0$. Consequently

$$w_0w_2w_4w_6w_8=z^5C_{10}=1$$

because $C_{10}=C_5^2=1$.

## How to get literal roots

The last paragraph explains the identity modulo fifth powers. To extract an actual free-group product keep the five literal pieces $D_j$ printed above, set $z=\mathtt{aabAAAbaBAba}$ and insert the following words.

| $j$ | $H_j$ | length of $P_j$ | strict reductions |
|---|---|---:|---:|
| 0 | empty | 0 | 0 |
| 1 | bAbaBAba | 35 | 8 |
| 2 | BABab | 20 | 3 |
| 3 | Aba | 33 | 5 |
| 4 | BBABabABab | 32 | 6 |
| 5 | empty | | |

In the exponent-five group $H_j$ represents $C_{2j}^{-1}$, equivalently $s^{2j}C^{-e_j}$ in the extension with $e_j$ the representative of $2j$ modulo five between $-2$ and $2$. This gives short spellings for use back in the free group. Define $P_j=H_j^{-1}D_jH_{j+1}z^{-1}$. Multiplying and cancelling the adjacent $H$ terms gives the exact free identity

$$J_1=\left(\prod_{j=0}^4 z^jP_jz^{-j}\right)z^5.$$

Each $P_j$ is reduced separately by rotating it, matching more than half of a fifth power, and replacing that piece by the inverse of the complement. The code keeps the conjugating prefixes and checks the accumulated free-group equality after each step. The four nonempty words give $8+3+5+6=22$ roots. The last $z^5$ gives number 23.

The raw root spellings have total length 3,608. Commuting a factor past another with the requisite conjugation, $UV=V(V^{-1}UV)$, preserves the product. Each of 52 optimization steps chooses a move of one root across a consecutive block with maximal saving. The final length is 522 and the roots agree with the repository list in every position. No minimality is claimed.

## Other tests

* [small.py](small.py) gives a four-factor example of length 32. It cannot start with a half-power replacement even on its square. An expansion from 32 to 33 letters unlocks reductions to 30, 5 and 0.
* [Trap44.py](Trap44.py) gives a ten-factor example that also avoids the tested overlaps in alternating syllables of $C_5*C_5$. A change of generators unlocks it.

## Why neutral moves matter

One short insertion followed by **strict** overlaps never beats 42. The [strict test](Strict.md) checks all 118,096 nonempty reduced starting roots of length at most ten, including conjugates. [Audit.md](Audit.md) describes the independent test of children including ties. With ties allowed, [AllHalf.cpp](AllHalf.cpp) reports the first improvement at length ten, with precisely the mutually inverse initial roots in the first two rows below. That screen stops when it beats 42 for a given root. [Follow.cpp](Follow.cpp) continues these two to zero. [seeded.cc](seeded.cc) also allows length increases and gives a shorter initial root.

| First left root | Length after insertion | Remaining moves | Later increases | Product file |
|---|---:|---:|---|---|
| `abaabaBAba` | 92 | 28 | none | [29 roots](halfwin.txt) |
| `ABabABAABA` | 90 | 27 | none | [28 roots](second.txt) |
| `babbaBAB` | 48 | 26 | 47 to 50 and 48 to 50 | [27 roots](seed50.txt) |

The `*-steps.txt` files specify the new cyclic spelling (1 means empty), zero-based left rotation, root of a matching fifth power and number of matched letters. Offset −1 marks the initial insertion. [seedliteral.py](seedliteral.py) transports changes of basepoint by conjugation and checks a free equality at every step. The 29- and 27-root paths also have Lean checks in [FiveCommutators](../lean/FiveCommutators.lean) and [J1Fractional](J1Fractional.lean). These examples do not improve the 23-root result. Their value is to calibrate the move set.

Replay the witnesses from this directory with Python 3.10+ and assertions enabled.

~~~sh
for f in reconstruct pentagon small Trap44
do
  python3 -B "$f.py"
done
for f in halfwin second seed50
do
  python3 -B seedliteral.py "$f-steps.txt"
done
~~~

For rediscovery use C++17 with unsigned 128-bit integers. AllHalf is the large four-shard run. The two Follow commands and the seeded search target the individual paths.

~~~sh
for f in AllHalf Follow
do
  c++ -O3 -std=c++17 "$f.cpp" -o "$f"
done
for i in 0 1 2 3
do
  ./AllHalf 10 "$i" 4
done
./Follow abaabaBAba
./Follow ABabABAABA
c++ -O3 -std=c++17 seeded.cc -o seeded
./seeded 50 100000 3
~~~

The [tower experiment](../../../burnside-tower/notes/SYLLABLE_TOWER_AND_RADIAL_EXPANSION.md#L100-L106) from [PR #179](https://github.com/agalatan/math-lean/pull/179) uses the same law in a different way. Adding J₁ loops to a partially enumerated coset table caused outer merges but none inside the tested radius-four ball. That observation does not establish injectivity at all radii.
