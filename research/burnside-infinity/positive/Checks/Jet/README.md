# O obstrucție de grad 10

Fie $F$ grupul liber obișnuit pe a,b. În algebra necomutativă peste corpul cu cinci elemente, trunchiată după gradul 10, trimitem $a$ în $1+X$ și $b$ în $1+Y$. Aceasta dă un morfism M pe tot grupul F, deoarece seriile cu termen constant 1 sunt inversabile. Pentru un cuvânt pozitiv, coeficientul unui monom numără aparițiile sale ca subșir, cu salturi admise, modulo 5.

[witness.txt](witness.txt) descrie o formă liniară L pe cei 2.047 de monomi. Cei 40 de coeficienți nenuli sunt dați prin codul binar al monomului și valoarea modulo 5. Ignorăm primul bit 1, apoi 0 indică X și 1 indică Y.

[Dual.py](Dual.py) verifică direct valorile $L(M(U))=0$, $L(M(V))=3$ și, pentru toate cele 510 cuvinte pozitive r de lungime 1–8, toate egalitățile

$$L(P(M(r)^5-1)Q)=0$$

pentru monomi P,Q. Este suficientă descompunerea fiecărui monom din suportul lui L în prefix, mijloc nevid și sufix. Prin liniaritate, L anulează idealul bilateral generat de aceste relații. Așadar U și V sunt distincte în câtul algebrei după acest ideal. Concluzia admite oricâte conjugări, factori și inverse. Restricția privește forma rădăcinilor r, care trebuie să fie pozitive în alfabetul ales.

Pentru lungimea 9, aceeași expresie e zero de îndată ce cel puțin unul dintre P sau Q e nevid. Pentru P și Q vide rămân următoarele valori nenule, până la rotație ciclică.

| Valoare | Rădăcini |
|---|---|
| 1 | aaabababb, aabaabbab, aababbabb, aabbbabab |
| 2 | aaabaabab, ababbbabb |
| 3 | aaababaab, ababbabbb |
| 4 | aaabbabab, aabaababb, aabababbb, aabbabbab |

Rezultă o condiție chiar pentru produse de puteri cu rădăcini pozitive de cel mult 9 litere. Dacă $UV^{-1}$ este un produs de conjugate ale unor astfel de puteri, suma valorilor de mai sus, luate cu semnele puterilor, trebuie să fie $2$ modulo 5. Într-adevăr, într-un produs putem înlocui factorii pe rând cu 1. Factorii exteriori au termen constant 1 și termenii lor de grad pozitiv nu contribuie. Pentru o putere inversă se schimbă semnul, deoarece $A^{-1}-1=-A^{-1}(A-1)$. În final folosim $U=(UV^{-1})V$.

Forma liniară poate fi reprezentată pe un spațiu de dimensiune 20. Plecăm de la L și generăm spațiul derivatelor sale prin îndepărtarea primei litere X sau Y din suport. La citirea unei litere aplicăm identitatea plus derivata corespunzătoare. În baza obținută, imaginile vectorului inițial prin U și V diferă la coordonata 18, indexată de la zero. [dual.expected](dual.expected) dă matricile prin liniile părții adăugate la identitate.

Din acest director, `python3 -B Dual.py` verifică certificatul fără a folosi algoritmul care l-a găsit. Pentru a reface și căutarea rulează

~~~bash
c++ -O3 -std=c++17 Jet.cpp -o jet
./jet 10 8 > result.expected 2> candidate.txt
diff -u witness.txt candidate.txt
~~~

Programul de căutare închide spațiul relațiilor prin înmulțiri la stânga și la dreapta cu X și Y și folosește eliminare modulo 5. Rădăcinile ciclic permutate impun același ideal, iar puterile unei rădăcini mai scurte sunt deja acoperite. Pentru verificatorul independent se testează toate rădăcinile.
