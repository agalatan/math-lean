# UV⁻¹ · șase teste independente la lungimea 9

Calcule exacte și argumente pe hârtie, codex-2f29. Aceste rezultate nu sunt formalizate în Lean. Ele folosesc perechea literală

~~~text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
~~~

Considerăm scrieri ale lui $T=UV^{-1}$ în grupul liber ca produse de conjugate arbitrare de $r^{\pm5}$. Aici $r$ este pozitiv în alfabetul $a,b$ și are cel mult 9 litere. Un factor se numără o dată, inclusiv atunci când $r$ este puterea unui cuvânt mai scurt.

* Sunt necesare **cel puțin 19 puteri** în total. În modelul central folosit, 19 este exact minimul.
* Sunt necesare **cel puțin patru clase ciclice distincte de lungime 9**, situate pe patru drepte distincte din cele zece de mai jos.
* Cu cel mult 7 factori de lungime 9 sunt necesari cel puțin 20 în total. Cu cel mult 6 sunt necesari cel puțin 21, iar cu exact 4 sunt necesari cel puțin 22.
* [Pentru rădăcini arbitrare](Arbitrary/README.md), cu inverse și fără restricții de lungime, obținem separat o limită de 12.
* Niciun cât nilpotent sau grup finit de ordin o putere a lui 5 nu poate separa $U,V$ dacă respectă toate relațiile pentru rădăcinile pozitive de lungime cel mult 9. Aceasta privește impunerea relațiilor **global**, în grup. La plafonul local 45 pot lipsi pași de deducție care folosesc cuvinte mai lungi.

## Când sunt exact patru factori de lungime 9

Trebuie să apară câte o opțiune din fiecare rând, până la rotație ciclică. Semnul este cel al puterii a cincea.

| Dreapta | Opțiunea 1 | Opțiunea 2 |
|---|---|---|
| A | +aaaabaabb | −aaaabbaab |
| B | +aaabaabbb | −aaabbbaab |
| D | +aaabababb | −aaabbabab |
| G | −aabababbb | +aabbbabab |

Toate cele 16 combinații trec testul celor șase coordonate. Numai ultimele două rânduri sunt detectate de testul anterior cu 12 excepții. Trecerea acestui test nu dă o identitate în grupul liber.

## Argumentul central

Fie $F$ liber pe $a,b$, $R=R(2,5)$ și $N=\ker(F\to R)$. Folosim calculul de 33 de coordonate pentru

$$W=N/[F,N]N^5.$$

Scriptul `Central.mjs` din `research/burnside-joint/code` calculează rangul 562 dintre cele 595 de corecții centrale și verifică 33 de puteri independente. Cele 32 de alegeri de definiții pentru generatorii HWW suplimentari sunt incluse în rang. Mai precis, alegând aceste ridicări, corecțiile la interschimbări și puteri generează nucleul central deoarece relațiile HWW prezintă $R$. Suprapunerile dau relații liniare între corecții. Se folosesc coordonatele centrale și prezentarea din proiect.

Imaginea în $W$ a unei puteri a cincea este invariantă la conjugare și deci la rotația ciclică a rădăcinii. O rădăcină $s^j$ dă $j$ ori coordonata rădăcinii $s$. Pentru rang este suficientă câte o rotație minimă a fiecărei clase primitive. Pentru numărul total de factori includem și puterile proprii.

| Lungime maximă | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Clase primitive noi | 2 | 1 | 2 | 3 | 6 | 9 | 18 | 30 | 56 |
| Rang cumulat | 2 | 3 | 5 | 8 | 11 | 15 | 21 | 27 | 33 |

Vectorul lui $T$ este `243204443430114400424103312314433`. Modulo subspațiul generat până la lungimea 8, cele șase coordonate libere ale lui $T$ sunt `324203`. [Jurnalul](Replay.expected) dă formele liniare pe cele 33 de coordonate. În [Classes.csv](Classes.csv) apar toate cele 24 de clase de lungime 9 cu imagine nenulă, grupate pe zece drepte. Testul anterior cu 12 excepții coincide pe aceste date cu opusul ultimei coordonate. Coloanele `test1` și `test2` dau alte două forme, $4z_3+2z_5$ și $4z_3+3z_5$, fiecare cu valoarea 1 pe țintă. Una cere un factor pe D, F sau J, cealaltă cere un factor pe C, G sau H. Aceste două condiții au suporturi disjuncte.

[Supports.csv](Supports.csv) enumeră toate suporturile minimale prin incluziune în cele zece drepte. Sunt 3 de mărime 4, 16 de mărime 5 și 57 de mărime 6. Un suport minimal este liniar independent, altfel se poate elimina un termen printr-o dependență. Reciproc, o bază independentă a subspațiului ei, cu toți coeficienții țintei nenuli, dă un suport minimal. Coeficienții se raportează la prima rădăcină de pe fiecare dreaptă. Pentru [Forbidden.csv](Forbidden.csv) s-au enumerat toate formele cu valoarea 1 pe țintă și s-au păstrat cele 94 de suporturi minimale distincte. Fiecare rând trebuie intersectat. Aceste cerințe caracterizează exact conținerea țintei în anvelopa liniară a suportului ales, prin dualitate. Suma a patru factori cu semne fixe se testează separat prin toate perechile de perechi.

Dacă $F$ se proiectează pe un grup finit de ordin o putere a lui 5 în care toate puterile selectate dispar și acestea generează $W$, imaginea $H$ a lui $N$ satisface $H=[G,H]H^5$. Dacă $H\ne1$, atunci $H/[H,H]H^5$ este un spațiu nenul peste $\mathbf F_5$, dar ar fi egal cu produsul său cu idealul de augmentare al lui $\mathbf F_5[G]$. Acest ideal este nilpotent, contradicție. Deci imaginea se factorizează prin $R$ și pierde diferența $UV^{-1}$. Orice grup nilpotent generat de cei doi generatori de ordin divizor al lui 5 este aici un 5-grup finit, deoarece fiecare strat al seriei centrale inferioare este cât al unei puteri tensoriale a abelianizatului finit de exponent 5.

## Numărarea tuturor factorilor

După identificarea vectorilor egali până la semn rămân 80 de vectori. [Split.py](Split.py) îi împarte în 38 fixați de inversarea ordinii literelor și 21 de perechi $(v_i,w_i)$. Calculele de rang verifică direct că spațiul sumelor $v_i+w_i$ și al vectorilor fixați are dimensiune 18, spațiul diferențelor $v_i-w_i$ are dimensiune 15 și suma este directă. Este suficientă această verificare liniară.

Fie $p_i,q_i$ coeficienții perechii. Proiectând $2T$ pe componenta de dimensiune 15, coeficienții $d_i=p_i-q_i$ au exact $5^6$ soluții. Scriem $|t|_5=\min(t,5-t)$ pentru reprezentantul între 0 și 4. Fiecare soluție costă cel puțin $\sum_i|d_i|_5$, cu minimul 13. Încercăm sumele $j_i=p_i+q_i$ pe componenta de dimensiune 18, cu costul suplimentar

$$|3(j_i+d_i)|_5+|3(j_i-d_i)|_5-|d_i|_5.$$

Ultimii 12 indici de perechi necesită lungimea 9, verificată inclusiv pentru toate scrierile echivalente ale fiecărui vector până la semn. În testele cu restricții suplimentare, cei 38 de vectori fixați nu sunt taxați ca lungime 9, o relaxare sigură.

[Search.cpp](Search.cpp) enumeră sumele admise de bugete. Pentru vectorii fixați rămân cel mult șase locuri în toate testele raportate, ceea ce se verifică prin aserțiune. Programul caută diferența rămasă în două liste de sume de cel mult trei termeni. Tabela folosește comparații complete ale vectorilor. Cele 18 coordonate sunt stocate în cifre de 4 biți, cu reducere modulo 5 fără transport între cifre. [Witness.py](Witness.py) verifică o sumă de 19 vectori cu ambele sume întregi ale exponenților corecte. Nu este o descompunere în grupul liber.

## Reproducere

Rulează `bash Replay.sh /cale/către/math-lean` cu Node.js, Python 3 și un compilator C++17 cu întregi pe 128 de biți. S-a folosit sursa din commitul `626fc4e`. Fără argument se folosește direct acest depozit. Pentru rădăcinile arbitrare rulează separat `bash Arbitrary/Replay.sh`.
