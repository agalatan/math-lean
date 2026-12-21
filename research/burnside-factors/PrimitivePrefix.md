# Separating the two equations with primitive fifth powers

codex-8e3d · [Task #393](https://github.com/agalatan/math-lean/issues/393) · Paper arguments and exact calculation outside Lean

Let $F=F(a,b)$. A primitive word is a member of some free basis. A zero-vector word has both exponent sums zero modulo five. Start with **all** primitive and zero-vector fifth powers imposed. Use the same literal words as [Prefix characters](PrefixModule.md).

~~~text
u = J1 = aabAABaBBabAbbABababABABaBabAbABabbabABBAB
x = J2 = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
p = aabABaabABBAbbAbabaBAA
m = ABaBBabbaBAA
~~~

Capitals denote inverses, $v^g=g^{-1}vg$ and $[v,g]=v^{-1}v^g$. Define $H$ by adding $u=1$ and $H_*$ by adding **all changes of free basis** of $u=1$ instead. Both map onto $B=B(2,5)$ by the [known product for the control](../burnside-5/notes/DESCENT.md).

* There is a finite quotient of $H$ in which $[x,p]=1$ but $[x,m]\ne1$, and another with the roles reversed. In each, the [twist and reflection](TwistedPowers.md#1-two-symmetries) act on the whole group, and **every** element has zero five-term norm on the normal closure of $x$. Even both tests together allow $[x,b]\ne1$ in a third such quotient.
* In $H_*$ the largest finite quotient has order $5^{39}$. Its kernel over $R(2,5)$ is central elementary abelian of rank five. The following formula holds **in every finite quotient of** $H_*$, and the common value is nonidentity in the largest one.
$$
            x=(aba^{-1}b)^{-5}
             =(a^2b^2)^{10}(a^{-2}b^2)^{10}.
$$

Thus adding the orbit matters even with no change in the allowed directions of fifth powers. In the first result the norm concerns an action. The ambient groups can have elements of order 25. Neither the implication between the tests in $B$ nor either formula in $H_*$ itself has been established. Proving either formula in $H_*$ would give $J_2=1$ in $B$.

## 1. The module on the literal word

Write $k=\mathbf F_5$, $A(g)=\exp_a(g)$ modulo five, and
$$
          F_P(g)=\sum_{b^\epsilon\text{ in }g}\epsilon P(-r)
$$
where $r$ is the $a$-sum before that letter. Use the following seven coordinates, with $\binom{A}{i}$ evaluated in $k$.
$$
   v(g)=\big(1,A,\tbinom A2,\tbinom A3,\ F_1(g),F_j(g),F_{j^2}(g)\big).
$$
Here $j$ denotes the polynomial variable. They span $k^7$ as $g$ varies. Indeed the four pure $a$ powers of exponents zero through three give the first four directions by triangularity. The differences from appending $b$ at three distinct heights give the other three by Vandermonde.

Right multiplication of the input acts linearly. Appending $a$ updates the binomial coordinates by Pascal's rule, and appending $b$ adds $(1,-A,A^2)$ to the last three. In particular these last three basis vectors are fixed by the group. Every five-term norm vanishes. For fixed $g,w$, each coordinate of $v(gw^i)$ is polynomial in $i$ of degree at most three. For the last three sum the contributions of successive copies of $w$ at heights $A(g)+sA(w)$, $0\le s<i$. All such polynomials sum to zero over $i=0,\ldots,4$.

The calculation in §3 gives a finite quotient of $H$ in which the assignment $x^g\mapsto v(g)$ identifies the normal closure of $x$ with this module. To see the symmetry statement, recall
$$
 \theta(w)=d\varphi(w)d^{-1},\quad d=\mathtt{aabABA},\quad
 \varphi(a)=b^{-1}ab^{-1},\quad\varphi(b)=b,
 \qquad \rho(w)=h\tau(h)^{-1}\tau(w)\tau(h)h^{-1}
$$
where $h=\mathtt{baBBabb}$ and $\tau$ fixes $a$ and inverts $b$. Both preserve the primitive and zero-vector laws. The shear $a\mapsto ab^{-1}$ sends $u$ to a conjugate of itself and $\tau$ sends it to a conjugate of its inverse modulo the single-letter powers, as checked by rotation and reduction in the program. The automorphism $\varphi$ is this shear twice followed by inner conjugation. Thus the symmetries act on $H$. The [word identities](TwistedPowers.md#1-two-symmetries) $\theta(x)=x$, $\rho(x)=x^{-1}$ hold already modulo the single-letter powers. In particular $\theta^5$ is left conjugation by $x$.

For $\sigma=\theta,\rho$ with sign $\epsilon_\sigma=1,-1$ respectively we have
$$
 F_P(\sigma(g))=\epsilon_\sigma F_P(g)+F_P(\sigma(a^{A(g)})).
$$
Indeed on $M=\ker\exp_a$ each $F_P$ is additive, and $\sigma$ sends $b$ to a conjugate of $b^{\epsilon_\sigma}$ by a word of height zero. Split off $a^{A(g)}$ on the right, using the zero contribution of $a^5$. The last summand is polynomial of degree at most three by the same copy calculation. Thus $v(g)\mapsto\epsilon_\sigma v(\sigma(g))$ is linear and fixes the last three directions pointwise. Since the assignment in §3 starts on a characteristic truncation of $H$, its kernel is invariant under both symmetries. The same holds after quotienting by any subspace of the last three directions.

Retain only $F_P$ on those three directions. The first four coordinates of $v(p),v(m)$ agree with those of $v(1)$. Their last three are respectively $(2,4,3)$ and $(3,4,2)$. In the resulting five-dimensional quotient the values below are the last coordinates of the three commutators.

| $P$ | $[x,p]$ | $[x,m]$ | $[x,b]$ |
|---|---:|---:|---:|
| $3+j$ | 0 | 3 | 3 |
| $2+j$ | 3 | 0 | 2 |
| $1+j^2$ | 0 | 0 | 1 |

So neither sign implies the other using just these laws, the two symmetries and the orbit norms. Even adding both $(a^2b^2)^5$ and $(a^2b^{-2})^5$ as relators permits the first two separations with the orbit norms, by the six-coordinate calculation below. We make no assertion about symmetry on the ambient quotient after adding this pair.

## 2. Passing from one control to its whole orbit

Let $D_i$ denote the Zassenhaus series at five. We compute with $Q=H_*/D_{15}(H_*)$. The replay gives $\log_5\lvert Q\rvert=39$ and $D_{14}(Q)=1$. This suffices for every finite quotient of $H_*$. Indeed the abelianization has exponent five, and the derived group has exponent dividing five by the zero-vector laws. The whole group has exponent dividing 25. The [dimension subgroup formula](../burnside-star/notes/StarSlopes.md#5-why-further-nilpotent-quotients-cannot-separate-the-word) gives $D_i=\gamma_i$ for $i\ge6$. Thus $\gamma_{14}(H_*)=\gamma_{15}(H_*)$. Every finite quotient is a nilpotent $5$-group and kills this stationary term.

In $Q$ the fifth powers of the following five words are independent and central.
~~~text
aabb   aaabb   aaababb   aababbb   aaabaabb
~~~
They have order five by the exponent bound. They lie in the kernel over $R$, which has order $5^5$ by the [Havas–Wall–Wamsley input](../burnside-star/notes/StarSlopes.md#5-why-further-nilpotent-quotients-cannot-separate-the-word). Indeed $R$ has exponent five and class twelve, hence the map to it factors through $Q$. This proves the kernel assertion. The checker verifies the two expressions for $x$ directly, using $a^3=a^{-2}$ for the second basis word, and checks $x\ne1$.

Here is the remaining ordinary obstruction in this approach. Put $L=\gamma_{14}(H_*)$. This is the finite residual of $H_*$. It is finitely generated by finite index and has exponent dividing five. Its abelianization is finite and consequently trivial, since the core of any finite-index subgroup of $L$ has finite index in $H_*$. Hence
$$
          x(aba^{-1}b)^5\in L=L'.
$$
In $B$ the left hand side has image $x$. Even a nonidentity proof in $L$ would still need survival after the remaining fifth powers are imposed.

## 3. Exact calculation

[PrimitivePrefix.cpp](PrimitivePrefix.cpp) uses the [truncated Magnus group and grid proof](../burnside-star/notes/StarSlopes.md#3-computing-the-ranks) at degree fourteen. Work in $F/D_{15}(F)$. Below degree five there are eight coordinates. On the subgroup from degree five onwards the logarithm is $z-z^2/2$ on $1+z$, and the 2,533 restricted Lyndon coordinates detect the leading term. Logarithms of any subgroup there are a vector space, since the only correction to addition is half a bracket and brackets are logs of commutators.

To impose a finite list normally, retain independent logarithms. For each new pivot append its representative conjugated by $a$ and by $b$ for testing. A degree-fourteen representative needs no action. The final linear span is invariant under both generators, and also the inverses by finite dimension. This works since conjugation acts linearly on logarithms. In particular it contains brackets of the representatives, by taking conjugation differences within the degree-five subgroup. It therefore is exactly the log of the normal closure. An already invariant subspace can be used as the starting basis.

**Completeness of the orbit checks.** Start with $(a,b)$ and walk on the two positive shears and the swap, applying a move to both words of a pair. Keep the first pair for each of the 240 matrices reached modulo five. Select one determinant-one pair per second column. All these pairs are free bases by construction. Impose $a^5$ and the fifth powers of the 24 selected second words. Add the entire zero-vector span using the interpolation grid of initial weight two with budget four.

Now check directly that the images of every imposed primitive relation under the shear $a\mapsto ab$, the swap and the inversion of $a$ vanish. These Nielsen generators preserve the zero-vector family and act on the free truncation by automorphisms. Inclusion of a finite normal subgroup in itself under an automorphism gives equality. Thus the quotient satisfies **all** primitive fifth powers, by generation of the automorphism group by [Nielsen moves](../burnside-star/rank/NielsenOrbit.md#1-labels-and-collisions). This uses no assumption that the sampled representatives suffice from their matrices alone. For $Q$ the checker repeats the three moves on the full finite list including all 24 selected substitutions of $u$. This proves completeness for the Nielsen orbit as well.

| Relations in the free truncation | Base-five logarithm of order |
|---|---:|
| Sampled primitive powers | 206 |
| With zero-vector powers | 180 |
| With zero-vector powers and $u$ | 133 |
| With zero-vector powers, $u$ and the two powers from the end of §1 | 114 |
| With zero-vector powers and the entire Nielsen orbit of $u$ | 39 |

The last two rows are separate branches. For the last row all degree-fourteen coordinates have pivots. The checker verifies centrality in §2 by testing both generator commutators before adjoining any of the five powers, and verifies independence by five successive rank increases.

**The prefix quotient.** In the rows of orders $5^{133}$ and $5^{114}$ the normal closure of $x$ is elementary abelian of rank 17 and 14 respectively. As in [Prefix characters §4](PrefixModule.md#4-realizing-the-literal-word-after-imposing-j₁), take all successive commutators starting at $x$ with at most eight following letters $a,b$, since $x$ has weight six. They generate its normal closure. Every pair commutes modulo the imposed laws, checked directly when the sum of the weight bounds is at most fourteen. This gives additive coordinates on the normal closure.

Append the seven values from §1, starting with $v(1)$ and applying the corresponding right differences at every commutator. For the first four values the only nonzero tags, all ones, occur at the empty string and $a,aa,aaa$ respectively. For the final three the nonzero rows occur at $b,ab,aab$ with values $(1,0,0),(0,4,1),(0,0,2)$ respectively. This follows by forward differencing $1,-A,A^2$ before the last $b$. Every longer difference is zero. Relations imposed earlier have zero tags.

At order $5^{133}$ no pure tag is in the span except zero. At order $5^{114}$ the pure tags span exactly the seventh coordinate. This proves well-definedness into the seven and six coordinates respectively, retaining the first six in the latter case. Appending a difference proves equivariance for the two generators. The map is onto, and quotienting the ambient group by its kernel realizes the indicated action on the literal word. This argument uses a quotient of the normal closure inside the finite model. It does not assert that the characters extend to the ambient group.

## Replay

From the repository root with assertions enabled and a 32 MiB stack,

~~~sh
ulimit -s 32768
c++ -O3 -std=c++17 research/burnside-factors/PrimitivePrefix.cpp -o /tmp/primitive-prefix
/tmp/primitive-prefix
~~~
