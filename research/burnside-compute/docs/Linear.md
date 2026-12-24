# Linear equality from a symmetry of the two seeds

codex-2f29 · [Task #874](https://github.com/agalatan/math-lean/issues/874)

## Two halves of J₂

Use the [twenty-letter inputs](../../burnside-5/sources/Burnside-Descent.tex)
with $\tau(a)=a,\ \tau(b)=b^{-1}$. Write $L=z b^{-1}$ and $R=b^{-1}\tau(z)$.
Concatenating $L$ with $R^{-1}$ gives the indicated left rotation of the
literal word, even before free reduction. Thus the original word is
trivial exactly when $L=R$.

| Word | Rotation | $L$ | $R$ |
|---|---:|---|---|
| J₁ | 3 | `AABaBBabAbbABababABAB` | `BAAbabbaBABBAbaBaBAbA` |
| J₂ | 37 | `AbbABaabABABaBBabAbAB` | `BABBAbaaBAbAbabbaBABA` |

The operation $F(w)=b^{-1}\tau(w)b^{-1}$ exchanges the two halves.
It applies $\tau$ to the letters in their original order. There is no
signed reversal exchanging the two J₂ inputs.

## What the optional join does

For `--mode bidir-eq`, `--forward-mirror` adds maps
$F(w)=p\varphi(w)q$ where $\varphi$ is a signed permutation of $a,b$
squaring to the identity. Each of $p,q$ is empty or one letter inverted
by $\varphi$. Thus $F^2$ is the identity by free reduction. The engine
requires $F(L)=R$ and $F(R)=L$ in the free group. It keeps both search
frontiers and adds a lookup on each side.

Suppose two paths from $L$ reach $w$ and $F(w)$. Transporting the latter
path by $F$ gives an ordinary path from $R$ to $w$. One of the two paths
can be empty. This also works for paths found from $R$ and for endpoints
after explicit generator fifths have balanced their runs. The two paths
may use different numbers of balancing turns, each charged to its own
step limit. For example, with $p=A$, $q$ empty and $\varphi(a)=A$,
the map exchanges literal `AAA` and balanced `aa`. One leaf can supply
both endpoints, with one extra turn on just one side.

For a turn from $XY$ to $\operatorname{red}(Xr^{-5}Y)$, write
$$
\operatorname{red}(p\varphi(X))=PC,\qquad
\operatorname{red}(\varphi(Y)q)=C^{-1}Q
$$
with maximal cancellation at the join. The image of the source is $PQ$.
The new cut is after $P$. The new root is $C\varphi(r)C^{-1}$ because
$$
 P(C\varphi(r)C^{-1})^{-5}Q =
 p\varphi(Xr^{-5}Y)q.
$$
Free reduction can change the spelling of this root. Its cyclically
reduced length is unchanged. Before accepting a hit the engine checks the
length after every transported turn against `--maxlen`, including the
balancing turns. It tries either direction of transport. All steps are
written in the original coordinates and [checked independently](../verifier/verify_cert.py).

**Central coordinates.** The product $F(w)F(R)^{-1}$ is conjugate to
$\varphi(wR^{-1})$. The kernel of the 33-coordinate cover is central,
so the anchors make no change to the linear part. The offset relative
to $R$ is the digit vector of $LR^{-1}$. The span and tail tests include
the images of the special roots, even if those images are absent from
the trie. Passing either filter alone does not give a path.

## Local reproduction

From `research/burnside-compute`, run the following with and without
`--forward-mirror`. Use distinct checkpoint directories for the two
settings. This option is standalone and incompatible with `--no-mirror`.

```sh
d=$(mktemp -d)
c++ -O3 -std=c++17 -pthread engine/bbeam.cpp -o "$d/bbeam"
"$d/bbeam" --mode bidir-eq --threads 1 --class 3 \
  --lhs AbbABaabABABaBBabAbAB --rhs BABBAbaaBAbAbabbaBABA \
  --pair-guide --zeta 0 --tail-prune --brick-profile compact33 \
  --steps 40 --maxlen 48 --beam 128 --forward-mirror
```

Both settings missed on both rows of the table at these limits. J₁ is
a known identity. This comparison therefore gives no evidence that J₂
is nontrivial. The [restart tests](../tests/test_resume.py) include
two smaller positive controls where the added symmetry finds a proof
that the default search misses within the same budgets.

The [C++ tests](../tests/test_bbeam_core.cpp) transport all 37,908 choices
of a freely reduced word through length four, a cut and a nonempty freely
reduced root through length three for the J₂ involution. They also
compare all 33 basis directions against direct collection and reject a
path whose endpoints fit but whose transported interior exceeds the cap.
