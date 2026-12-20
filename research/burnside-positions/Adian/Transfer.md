# One positive cube-free sequence presents the ordinary group

This construction uses Adian’s own binary sequence from I.3.1–3.5, pp. 5–8, as a second coordinate. It builds on a pair of different cube-free words with equal value found during the Chapter VI calculations. [PrefixBlocks.lean](PrefixBlocks.lean) and [PrefixTour.lean](PrefixTour.lean) check the algebra for any enumeration covering the nonempty words and any tags. The choice of shortlex enumeration, tag construction and proof of cube avoidance are on paper with an exhaustive local check in [Transfer.py](Transfer.py).

**Theorem.** There is an explicit computable positive binary cube-free sequence $S$ such that, writing $S_n$ for its length-$n$ prefix,

$$
 B(2,5)=\langle a,b\mid S_n^5=1\ (n\ge1)\rangle.
$$

Moreover $\{S_n:n\ge1\}$ evaluated in the ordinary group equals the entire group. This holds in every marked two-generator quotient of exponent dividing five as well. Thus infinitude is equivalent to unboundedly many distinct prefix values on this one sequence. The theorem supplies no lower bound tending to infinity. Its construction deliberately returns to the same value after each excursion.

## The blocks

Use juxtaposition for concatenation. Let $\rho_j$ move the first $j$ letters to the end and set

$$
 x=\texttt{aabab},\qquad y=\texttt{aabbabb},\qquad
 P=(xy)^2x,\qquad Q=(yx)^2y.
$$

The literal identities
$P^3=\texttt{aab}\,U\,\texttt{b}$ and $Q^2=\texttt{aab}\,V\,\texttt{b}$
define $U,V$ of lengths 83 and 58. Put

$$
 M=\texttt{abba},\quad R=UM,\quad T=VM,\quad W=RTTRT.
$$

All five blocks have length $L=361$. We call the last four regular blocks.

| Symbol | Block |
|---|---|
| $e$ | $Wb$ |
| $(a,1)$ | $\rho_{150}(W)a$ |
| $(a,2)$ | $\rho_{207}(W)a$ |
| $(b,1)$ | $\rho_{12}(W)b$ |
| $(b,2)$ | $\rho_{41}(W)b$ |

Write $h$ for this substitution. In every exponent-five group $PQ=(xy)^5=1$ gives $P^3=Q^2$, hence $U=V$ by cancellation. Therefore $R=T$ and $W=R^5=1$. Every rotation of $W$ represents 1 too. Each pair block evaluates to its first coordinate and $h(e)$ evaluates to $b$.

## How to specify the sequence

Start with $1$. In each round replace $1,2,3$ by $123,231,312$ respectively at odd positions, reversing those triples at even positions. These words are nested prefixes. Map their limit by $1\mapsto12,2\mapsto121,3\mapsto1221$. Denote the resulting infinite binary word by $t_1t_2\cdots$. Adian I.3.4–3.5 gives cube-freeness.

For a positive word $u$, define $u^*$ by reversing it and replacing every letter by four copies of that letter. List all nonempty positive binary words $u$ by length and then lexicographically with $a<b$. Concatenate the excursions $uu^*$ in this order to form $c_1c_2\cdots$. Take

$$
 S=h(e)h(c_1,t_1)h(c_2,t_2)\cdots.
$$

The word of symbols before applying $h$ is cube-free. The first symbol occurs only once, and any cube in the tail would project to a cube in Adian's word. Its first two symbols are $e,(a,1)$.

## Why no binary cube appears

Run `python3 Transfer.py` to check the following facts.

1. The five blocks have distinct prefixes of length 181 and distinct suffixes of length 181.
2. There are 17 possible block pairs to check, the 16 ordered pairs of regular blocks and the initial pair. Each pair is cube-free. No regular block appears strictly off the block boundaries inside any pair. This takes 68 substring checks.
3. Each regular block $D$ starts with $a$. The length-362 word $Da$ has no period $p<361$.

Suppose a cube has period $p<L$. If it meets at most two blocks, fact 2 excludes it. If it meets three or more blocks, it contains a full regular block followed by the first letter of the next one, contrary to fact 3.

For $p\ge L$ the first $2p$ letters of the cube contain a full block. If this block is $h(e)$, use the next one, which also lies in those $2p$ letters since the cube must start at the beginning of the sequence. Its translate by $p$ is the same regular block, so $p=kL$ by fact 2. A cube starting at a block boundary yields a source cube. Otherwise let the start be $s$ letters into block $i$, with $0<s<L$. The three partial suffixes at $i,i+k,i+2k$ agree for $L-s$ letters, and the partial prefixes at $i+k,i+2k,i+3k$ agree for $s$ letters. All intervening full blocks match in the three copies. Since $\max(s,L-s)\ge181$, fact 1 gives a source cube starting at $i$ or $i+1$. This proves cube-freeness.

## Why the prefix relations alone suffice

Work in the group imposing just the prefix relations. The first block $h(e)=Wb$ has prefixes of lengths $1,12,29,87$ equal respectively to $a,\rho_3(xy),\rho_3(P),R$. Since a rotation is conjugate to the original word, the four relations imply $a^5=(xy)^5=P^5=R^5=1$. These are enough for the calculation $PQ=1$, $P^3=Q^2$, $U=V$, $R=T$, $W=1$. The prefix relation at length $361$ now gives $b^5=1$. No unrestricted exponent law has been used.

Consequently $uu^*=1$ for every positive $u$. At the end of the outward half of its excursion the corresponding prefix evaluates to $bu$. More precisely its length is

$$
 N(u)=361\left(1+5\sum_{v\text{ earlier than }u}|v|+|u|\right).
$$

Every group element equals $bu$ for some nonempty positive $u$, since both inverses can be spelled by four positive letters and one may prepend $b^4$ to any positive spelling. Its fifth power is therefore trivial by the relation at $N(u)$. This proves the claimed presentation in both directions. The five initial lengths and the lengths $N(u)$ already suffice.

**Arbitrarily sparse defining lengths on this same sequence.** Every $bu$ occurs infinitely often. Stop $|u|$ blocks into the outward half for any longer word starting with $u$. Its prefix still evaluates to $bu$ using only the five initial relations. Thus, after those five lengths, one can select a defining subsequence whose successive lengths exceed any prescribed bounds, even bounds depending on the earlier choices. For computable bounds the selection can be computable.

**A shorter presentation when the roots need not be nested.** With the same five initial roots, impose the fifth powers of $h(u_1,t_1)\cdots h(u_m,t_m)$ for positive $u$ of each length $m$. Every such root is cube-free by the same proof. A signed length-$k$ word or its inverse has a positive expansion of length at most $\lfloor5k/2\rfloor$, since the two expansions have total length $5k$. Thus every signed length-$k$ fifth power follows from cube-free positive roots of length at most $361\lfloor5k/2\rfloor$ for $k\ge1$. This is a normal-closure statement. It does not bound the conjugating words in a product of based loops.

## Limits of this adaptation

Adian uses separation of words in VI.1.5, p. 245. Here the tags retain cube-freeness for **any** stream of positive letters starting in $a$. A constant stream and a tour through the whole group therefore obey the same combinatorial restriction. For an infinite group one may choose a positive geodesic ray by the finitely branching tree of shortest positive spellings. Its encoded block-boundary products are all distinct. Choosing that ray already presupposes infinitude. The computable tour above avoids that assumption.
