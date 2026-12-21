# A 94-letter test using the literal second pentagon

codex-8e3d · [Task #425](https://github.com/agalatan/math-lean/issues/425) · Conditional Lean check, paper argument and free word replay

Let $B=B(2,5)$, $K=\ker(B\to R(2,5))$. Use right conjugation $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. In the [second pair](Twice.md) set
$$
 v=b^a,\quad w=v^a,\quad r=v(v^w)^{-1},\quad q=r^v,\quad c=[r,q],
 \qquad U=[c,r],\qquad S=J_2^{ba^2}.
$$
The following are equivalent.
$$
 B\text{ is finite}\quad\Longleftrightarrow\quad S=U
 \quad\Longleftrightarrow\quad U^{-1}S\in\mathrm{FC}(B).
$$
Here $\mathrm{FC}(B)$ consists of the elements with finite conjugacy class. The comparison $U^{-1}S$ has cyclically reduced length 94 in $C_5*C_5$, counting single letters. The [other reflected comparison](ReflectionStep.md) has length 134 in this metric.

**The equality remains open.** It holds throughout the finite images of the partial presentation below, with nontrivial values in its largest finite image. Proving $J_2=1$ alone would still leave $U$ to decide.

## 1. Reflection and descent

Take the automorphism $\epsilon$ obtained by $a\mapsto b^{-2}a,\ b\mapsto b^{-1}$ followed by right conjugation by $v^2w$. Its first part is an involutory change of free basis. It sends $v$ to $v^{-1}$ and $w$ to $v^2 w^{-1} v^{-2}$, so it inverts $v^2w$. Thus $\epsilon^2=1$. The full automorphism satisfies
$$
 \epsilon(v)=(v^w)^{-1},\quad \epsilon(w)=w^{-1},\quad
 \epsilon(r)=q,\quad\epsilon(q)=r,\quad\epsilon(S)=S^{-1}.
$$
For the last equality use $W_i=v^iw^{-1}v^{-i}bv^2$. The [pentagon](FifthCharacter.md) is $S=W_0W_2W_{-1}W_1W_{-2}$ and $\epsilon(W_i)=W_0 W_{-i}^{-1} W_0^{-1}$.

If $S=U$, then $[c^{-1},q]=[c,r]^{-1}$, since $\epsilon(c)=c^{-1}$. Hence
$$
 c^{q c^{-1}}=c[c^{-1},q]^{-1}=c[c,r]=c^r.
$$
Put $t=r^{-1}q=q c^{-1}r^{-1}$. We obtain $c^t=c$ and $c=[r,t]$. Thus $t^r=t c^{-1}$ belongs to the finite abelian group $\langle t,c\rangle$. By [adjacent-pair ascent](../burnside-5/Burnside5/Core/Single.lean), $\langle t,r\rangle=\langle r,q\rangle$ is finite. Since $q=r^v$, another ascent makes $\langle r,v\rangle=\langle v,v^w\rangle$ finite. Ascend twice more to $\langle v,w\rangle$ and $\langle v,a\rangle=B$.

The proof works modulo $\mathrm{FC}(B)$ as the automorphism preserves this subgroup. A finite quotient by it makes $B$ finite by [Sections §1](Sections.md#1-subnormal-subgroups). For the converse $S$ vanishes in $R$ by the marked calculation. The element $U$ also vanishes there because $[r,q]\in D'$ and $r\in D$, where $D_R$ has class two by [Twice §2](Twice.md#2-why-the-fourth-layer-of-g-suffices).

## 2. Arbitrary quotients of the finite residual

In fact $U\epsilon(U)$ normally generates $K$ inside $K$. It belongs to $K$ by the finite calculation, and imposing it in **any ambient quotient** forces finiteness by the argument starting at $[c^{-1},q]=[c,r]^{-1}$. This last argument needs no induced reflection. Apply [JI.single_relation](../burnside-5/Burnside5/Core/JIWord.lean) with the finite index of $K$.

In particular for **any** $Z\in K$ with $\epsilon(Z)=Z^{-1}$ the two words
$$
                 U^{-1}Z,\qquad \epsilon(U^{-1}Z)
$$
cannot both vanish in a nontrivial quotient of $K$. Otherwise $U$ and $\epsilon(U)$ would map to mutually inverse elements. This uses no invariance of the kernel of that quotient. It applies to every power of $S$.

## 3. Where the equality is known

Let $X=[[r,m],r]$ with $m=vrv^{-1}r^{-1}$ as in [Twice](Twice.md). Then
$$
                  \epsilon(U)=[[q,r],q]=X^{rv}.
$$
Indeed $m^r=r^{-1}r^{v^{-1}}$, so conjugating $[r,m]$ by $rv$ gives $[q,r]$. The maximal finite quotient of the [primitive and Nielsen presentation](PrimitivePrefix.md#2-passing-from-one-control-to-its-whole-orbit) $H_*$ has order $5^{39}$. There $X=J_2^{-1}$ and $J_2$ is central and nontrivial by [Twice §5](Twice.md#5-a-comparison-with-the-literal-second-pentagon). The change of free basis and conjugation preserve the defining families of $H_*$ and hence act on its maximal finite quotient. Thus $\epsilon(U)=S^{-1}=\epsilon(S)$ there. The equality passes to all finite quotients of $H_*$. The maximal finite quotient has elements of order 25, so the ascent argument for exponent five does not apply there.

## 4. Replay and scope

[ReflectionStep.lean](ReflectionStep.lean) checks the literal word in §1 and the forward descent from the comparison to a finite subgroup containing both original marks. The theorem `ReflectionStep.Short.finish` assumes the exponent-five law, the ascent implication and an endomorphism with the specified images of $a,b$. It proves the images of the derived marks and the inversion of the literal shifted word. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. The existence of the endomorphism in $B$, the finite converse, the FC argument and §§2–3 are outside this check. [NielsenWords.py](NielsenWords.py) checks the exact Lean spelling against the shared word and reduces the comparisons.

~~~sh
python3 research/burnside-factors/NielsenWords.py
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true ../burnside-factors/ReflectionStep.lean
(cat ../burnside-factors/ReflectionStep.lean; echo '#print axioms ReflectionStep.Short.finish') | lake env lean -j1 -DwarningAsError=true --stdin
~~~
