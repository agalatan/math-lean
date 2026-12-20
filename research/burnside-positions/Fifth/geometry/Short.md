# A finite obstruction with 25 mixed roots

Assume only $a^5=b^5=1$ in a group $E$. Use capital letters for inverses. Suppose the fifth power of every word in the following list is central and has order dividing two.

```
AB  Ab  AAB  AAb  ABB  Abb  AABB  AAbb  ABAb  ABaB
AABaB  AAbab  ABAbb  ABBAb  AABAAb  ABBaBB  AABBaBB
AABBAAbb  AABBaaBB  AABBAAbab  AABBabaBB  AAbabAAbb
AAbbABAbb  AABBaBBAAbb  AABBAAbbABAbb
```

**Conclusion.** $(ab)^5=1$. The list has maximum signed length 13 and maximum syllable length eight. It includes the target since $AB$ is a rotation of $(ab)^{-1}$. These are upper bounds. The proof does not assume a common central involution for the 25 powers.

Call a word good if its fifth power lies in $K=\{z\in Z(E):z^2=1\}$. Write $t(w)=w^5$ additively in $K$ when $w$ is good. Goodness is unchanged by conjugation, inversion or multiplication by an element of $K$. Write $w\sim w'$ for equality up to conjugation and inversion, and $w\simeq w'$ when multiplication by a member of $K$ is also allowed. The former preserves the bit, the latter need only preserve goodness.

## A five-step loop

Write $W(p,y)=y^3p^{-1}y^2p^{-1}$. If $y$ and $y^2p$ are good, then $W(p,py)$ is conjugate to
$$
 (y^2p)^5 W(p,y).
$$
Indeed, conjugating the first word by $pyp$ gives $y^{-1}(y^2p)^3$. Factor out the central $(y^2p)^5$ and rotate the remainder to $y^{-3}p^{-1}y^{-2}p^{-1}$. This equals $W(p,y)$ because the two inserted $y^{-5}$ factors cancel. Consequently goodness of either $W$ propagates to the other, and the sum of their bits is $t(y^2p)$.

Set $p=z^2$, $y_j=z^j u$ and suppose $z$ is good. Then $W(p,y_{j+5})=z^5 W(p,y_j)$ and $W(p,y_{j+10})=W(p,y_j)$. Use five consecutive steps $j\mapsto j+2$, starting at any index with $W(p,y_j)$ good. If $y_j$ and $y_j^2p$ are good throughout, summing gives
$$
 \sum_{j=-3}^{1}t\big(z^2(z^j u)^2\big)=0.
$$
Here $y_j^2p$ is periodic modulo five exactly, since $(z^5)^2=1$. Goodness of $y_j$ is likewise periodic.

## Five loops with a common middle term

Take $x=a^{-2}$, $v=b^{-2}$, $u=xv$ and $z_i=u^i x$. For $-2\le i\le2$ use the following words.
$$
 q_i=z_i^2u,\qquad e_i=z_i^2u^2,\qquad f_i=z_i^2(z_i u)^2.
$$
The list gives goodness of $u,z_i,q_i,e_i,f_i$, and of one $W(z_i^2,z_i^j u)$ for each $i$. The starting indices $j$ in increasing order of $i$ are $1,1,-1,-1,1$. [Short.py](Short.py) checks precisely these reductions. It freely reduces modulo $a^5=b^5=1$, rotates and inverts, and replaces a prefix by the inverse of its complement in the fifth power of a previously verified root. The latter is a $\simeq$ step. No bit equality is inferred from such a step.

Apply the loop at $z=z_i$. Indices $i$ are taken modulo five for goodness, since $z_{i+5}=u^5z_i$. The five $y_j$ are good. Indeed $y_0=u$, $y_1\sim z_{i+1}$, $y_{-1}=z_{i-1}^{-1}$, $y_2=q_i$, and $y_{-2}=z_i^{-1}z_{i-1}^{-1}\sim q_{i-1}$. For the five output terms the following table uses only free cancellations and rotations, inversion, and $a^5=b^5=1$.

| $j$ | Representative up to $\sim$ of $z_i^2(z_i^j u)^2$ |
|---|---|
| $-3$ | $f_{i-1}$ |
| $-2$ | $e_{i-2}$ |
| $-1$ | $x^2v^2=ab$ |
| $0$ | $e_i$ |
| $1$ | $f_i$ |

For $-3,-2$ substitute $z_i=u z_{i-1}$ and $z_i=u^2 z_{i-2}$ respectively and cyclically reduce. For $-1$ rotate the word to $u z_i u z_i^{-1}$ and conjugate by $u^i$ to obtain $u x u x^{-1}$, a rotation of $x^2v^2$. The words $e_i,f_i$ are exactly periodic modulo five because $z_i$ occurs evenly. Thus the five row sums contain each $e_i,f_i$ twice, and $t(ab)$ five times. This gives $t(ab)=0$.

Run `python3 Short.py` to check the list, the shortening steps and the five identities in each row.
