# Patru direcții distincte din rădăcini de nouă litere

Folosim cuvintele pozitive

~~~text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
~~~

**Necesitate.** Dacă în grupul liber obișnuit $UV^{-1}$ este un produs de conjugate ale unor puteri $r^{\pm5}$, cu toate rădăcinile $r$ pozitive de cel mult nouă litere, atunci printre rădăcinile de nouă litere apar cel puțin patru dintre cele zece rânduri distincte din tabel. Se admit rotații ciclice ale rădăcinilor din tabel. Conjugatorii pot fi arbitrari, inclusiv cu inverse. Același rezultat se aplică oricărei deducții locale la un plafon între 45 și 49, prin trecerea la grupul cu relațiile de putere corespunzătoare.

| Rând | Direcție normalizată | Rădăcini reprezentative |
|---|---|---|
| A | 001000 | aaaababbb, aaaabbbab, aaabaabbb, aaabbbaab |
| B | 011224 | aaaabaabb, aaaabbaab |
| C | 012220 | aabbabbbb, aabbbbabb |
| D | 014221 | aaababbbb, aaabbabbb, aaabbbabb, aaabbbbab |
| E | 102442 | aabaababb, aabaabbab |
| F | 104340 | aaabababb, aaabbabab |
| G | 112441 | aababbabb, aabbabbab |
| H | 131322 | aaabaabab, aaababaab |
| I | 141322 | ababbabbb, ababbbabb |
| J | 144011 | aabababbb, aabbbabab |

Dacă apar exact patru rânduri, singurele posibilități rămase sunt **ABFJ**, **AEFG** și **BEGJ**. În particular, oricâte utilizări ale unor relații luate din cel mult trei rânduri, alături de toate cele 510 relații mai scurte și toate relațiile de nouă litere din afara tabelului, nu sunt suficiente.

## Certificatul

Lucrăm peste $\mathbb F_5$ în algebra necomutativă trunchiată după gradul 12. Notăm cu $M$ dezvoltarea Magnus $a\mapsto1+X$, $b\mapsto1+Y$. În [witness.txt](witness.txt), fiecare linie este o triplă de întregi $q,t,c$. Valoarea $q$ alege coordonata în ordinea $1239,1365,1399,4757,5483,4949$. Din scrierea binară a lui $t$ ștergem primul bit 1. Biții 0 și 1 rămași indică, în ordine, literele $X$ și $Y$ ale unui monom. Numărul $c$ este ponderea coeficientului acestui monom în forma liniară corespunzătoare. Cele 965 de înregistrări definesc împreună $L$ cu valori în $\mathbb F_5^6$.

Punem $D_r=M(r)^5-1=(M(r)-1)^5$. Are grad minim cel puțin 5. [Four.py](Four.py) evaluează direct $L(PD_rQ)$ pentru toți monomii $P,Q$ și toate cele 1.022 de rădăcini pozitive de lungime între 1 și 9. Pentru fiecare monom din suportul lui $L$ este suficientă descompunerea în prefix $P$, mijloc de lungime cel puțin 5 și sufix $Q$. Coeficientul mijlocului este numărul aparițiilor ca subșir cu salturi în $r^5$, calculat modulo 5. Verificarea dă

* $L(PD_rQ)=0$ dacă $|r|\le8$ sau $|P|+|Q|>2$.
* Pentru $|r|=9$, expresia depinde de $P,Q$ numai prin produsul $PQ$.

Prin liniaritate, aceste reguli se aplică și în dezvoltări cu factori exteriori arbitrari. Astfel $L$ anulează idealul bilateral generat de relațiile cu rădăcini de cel mult opt litere. Pentru orice conjugator $g$, avem

$$L(M(g)D_rM(g)^{-1})=L(M(g)M(g)^{-1}D_r)=L(D_r).$$

Orice produs care conține doi asemenea termeni de eroare este anulat, deoarece cel de-al doilea are grad minim cel puțin 5. Înlocuirea lui $r^5$ cu inversul schimbă doar semnul contribuției. Rezultă că, pentru produsul de conjugate din enunț, vectorii $L(D_r)$ se adună cu semn.

Pentru $UV^{-1}$ se obține $231132$. Scriptul evaluează inversele literelor prin patru copii pozitive, lucru permis de anularea idealului ce conține $M(a)^5-1$ și $M(b)^5-1$. Din toate rădăcinile, exact 24 de clase ciclice au vectori nenuli. Normalizăm primul coeficient nenul la 1 și obținem zece direcții. Verificarea directă a combinațiilor cu valori nenule în $\mathbb F_5$ găsește zero reprezentări ale țintei pe cel mult trei direcții. Pe patru direcții avem exact soluțiile

$$231132=4A+4B+F+J=3A+2E+2F+3G=3B+3E+2G+2J.$$

Acestea sunt egalități între vectori. Existența unei deducții în grup sau la plafonul 45 rămâne deschisă.

## Reproducere

Rulează `python3 -B Four.py` din acest director. [Four.expected](Four.expected) conține valorile efective ale claselor înainte de normalizare. Verificatorul folosește biblioteca standard și certificatul, fără tabela HWW. Pentru a regenera certificatul prin eliminare liniară în idealul bilateral se poate folosi `c++ -O3 -std=c++17 dual.cpp -o dual`, apoi `./dual 12 8 2> regenerated.txt` și `diff -u witness.txt regenerated.txt`.
