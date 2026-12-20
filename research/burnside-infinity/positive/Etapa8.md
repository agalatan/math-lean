# O pereche de cuvinte pozitive care decide B(2,5)

**Problema rămâne deschisă.** Am obținut o echivalență cu o singură egalitate de cuvinte pozitive, un test finit care exclude o familie de demonstrații ale egalității și un criteriu de creștere. Rezultatele se referă la grupul Burnside liber obișnuit. Câtul Havas–Wall–Wamsley este folosit doar în calculele finite indicate.

## 1. Perechea

~~~text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
~~~

În orice grup H de exponent 5 și pentru orice a,b din H, subgrupul generat de a și b este finit dacă și numai dacă U(a,b) = V(a,b). În particular, în grupul Burnside liber B pe a și b,

$$ B(2,5) \text{ infinit } \iff U \ne V. $$

[Positive34.lean](Lean/Positive34.lean) demonstrează acest fapt pe baza teoremei [SecondFortyTwo.pair_iff](https://github.com/agalatan/math-lean/blob/626fc4e/research/burnside-5/Burnside5/Core/SecondFortyTwo.lean). Aceasta este ortografia din acel fișier. Argumentul nu presupune identificarea ei cu alte șiruri de 42 de litere din conversație.

~~~text
W = xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy
~~~

Substituim x = b³a, y = b². Perechea generează același subgrup fiindcă b = y³ și a = yx. Cu majusculele pentru inverse obținem X = a⁴b² și Y = b³. Pentru

~~~text
Q = bbbababbaaabbaaaabbbbaaaabbaaabbaaaabbbbaaaabbbaabbbaaaabbbbaaaa
~~~

avem identitatea $W(b^3a,b^2) Q V = Q U$. După substituție, din ambele părți se pot șterge blocuri de cinci litere identice până se obține același șir. [Positive.lean](Lean/Positive.lean) verifică această reducere prin nucleul Lean. Anulând Q, rezultă că W e trivial exact atunci când U și V sunt egale. Numărul 34 indică lungimea lui U, fără a-l identifica cu generatorul 34 din prezentarea HWW.

## 2. Cât de izolat este U

În câtul finit R, dintre toate scrierile pozitive de cel mult 34 de litere, exact 33 au aceeași valoare ca U. Ele sunt U, V și cele 31 de scrieri distincte obținute inserând a⁵ sau b⁵ într-o poziție din V. V este unica scriere mai scurtă decât U din această clasă. Nici prefixul și nici sufixul de 33 de litere ale lui U nu au reprezentanți mai scurți în R.

Orice egalitate în B se proiectează în R, iar cele 31 de inserții sunt egale cu V chiar în B. Prin urmare apar numai două posibilități.

| În B | Numărul scrierilor lui U până la 34 de litere | Lungimea pozitivă minimă a elementului |
|---|---:|---:|
| Dacă B e finit | 33 | 29 |
| Dacă B e infinit | 1 | 34 |

În primul caz U este un tipar minimal care se scurtează. În al doilea caz este unic până la lungimea lui, proprietate moștenită de fiecare factor. [Geodesic34.lean](Lean/Geodesic34.lean) separă implicația generală de ipoteza privind imaginea în cât. [Fiber.cpp](Checks/Fiber.cpp) și [fiber.py](Checks/fiber.py) verifică separat ipoteza folosind tabela HWW. Calculul pe tabelă este extern lui Lean.

## 3. Ce exclude argumentul cu matrici

În algebra necomutativă trunchiată la gradul 10 peste corpul cu cinci elemente există o formă liniară cu 40 de coeficienți nenuli care separă U de V. Ea anulează idealul bilateral al tuturor relațiilor r⁵ = 1 pentru r pozitiv de lungime cel mult 8. [Certificatul și demonstrația](Checks/Jet/README.md) dau și lista celor 12 clase ciclice de lungime 9 care scapă testului.

În grupul liber obișnuit, o scriere a lui UV⁻¹ ca produs de conjugate de puteri ±5 trebuie deci să folosească cel puțin o rădăcină pozitivă de lungime ≥9 dacă toate rădăcinile sunt pozitive. Conjugatorii sunt arbitrari. Nu rezultă o restricție de nouă litere pentru rădăcini cu inverse. Matricile găsite eșuează deja pentru rădăcina aaabaabab. Ele nu constituie o reprezentare a grupului Burnside.

[Separate.lean](Lean/Separate.lean) construiește explicit relația locală dată de cele două matrice de dimensiune 20. [Jurnalul Lean](Axioms.md) indică cele două calcule prin `native_decide`, unul pentru toate rădăcinile până la 8 și unul pentru U, V și primul eșec. Calculul cu cele 12 clase și coeficienții lor se verifică separat în Python.

## 4. Ce trebuie arătat la toate lungimile

Pentru fiecare n, considerăm cuvintele pozitive de lungime cel mult n, inclusiv șirul vid. Impunem r⁵ = 1 când 5|r| ≤ n și închidem la echivalență, la adăugarea aceleiași litere în stânga sau în dreapta și la anularea ei, păstrând toate cuvintele în acest interval de lungimi. Aceasta este relația locală `forced n` din [Frontier.lean](Lean/Frontier.lean).

Orice egalitate reală devine vizibilă la toate plafoanele suficient de mari. Pentru demonstrație, relația de egalitate de la un anumit plafon încolo este o congruență de monoid. Câtul satisface legea puterii a cincea, deci este un grup, iar proprietatea universală a lui B încheie demonstrația. Rezultă exact că B este infinit atunci când U și V rămân separate la fiecare plafon. [Growth.lean](Lean/Growth.lean) dă alternativ criteriul existenței la fiecare n a cel puțin unui cuvânt de lungime n care nu se scurtează local.

[Boundary.lean](Lean/Boundary.lean) leagă testul matricial de perechea fixă. Lean verifică echivalența

$$B(2,5) \text{ infinit } \iff \forall n \ge 45,\quad \neg \operatorname{forced}_n(U,V).$$

La orice plafon sub 45, toate puterile cerute au rădăcina de lungime cel mult 8. Matricile lor satisfac legea, iar cei doi generatori sunt inversabili. Egalitatea matricilor definește deci o relație admisibilă care separă U și V. **45 este o limită inferioară, nu un plafon la care am obținut egalitatea.**

Testele locale finite pot induce în eroare. La plafonul 25, dintre 13.754.468 de scrieri care trec testul, exact 5.712 se scurtează totuși în B. Am verificat exhaustiv lungimea pozitivă minimă în B până la 27 prin comparație cu R, urmată de verificarea în B a fiecărei scurtări minimale. Până aici, minimalitatea unei scrieri în B coincide cu minimalitatea sa în R. Nu se afirmă că toate perechile cu valori egale în R sunt egale în B.

| Lungime | Scrieri minime | Tipare minimale noi care se scurtează |
|---:|---:|---:|
| 24 | 7.178.414 | 508 |
| 25 | 13.748.756 | 790 |
| 26 | 26.331.956 | 1.334 |
| 27 | 50.430.624 | 2.150 |

[Rezultatele complete](Checks/radius.csv) numără scrieri, nu elemente distincte. Dintre cele 5.764 de scurtări minimale, 78 au necesitat o căutare suplimentară, redusă la șase cazuri prin simetrii.

[Argumentul cu ponderi](Ponderi.md) și [Criterion.lean](Lean/Criterion.lean) arată că finitudinea ar impune la o singură lungime k ≥ 27 mai mult de 1,52 la puterea k tipare minimale vizibile. La 27 ar fi necesare cel puțin 81.242. Avem doar 2.150, deci o asemenea lungime trebuie să fie cel puțin 28. Pentru a deduce infinitatea pe această cale rămâne de exclus fenomenul pentru orice k ≥ 28. Numărătorile finite nu dau singure o asemenea estimare.

## 5. O limită pentru metoda cu J₂

[Demonstrația despre puteri](Width/Width.md) dă o limită uniformă de 2.689 de puteri a cincea pentru orice cuvânt trivial în R, în fiecare cât nilpotent integral al grupului liber. Folosește prezentarea HWW, două calcule finite din proiect și argumente pe hârtie. Cu rădăcini arbitrare, o limită inferioară dedusă numai din aceste câturi nu poate tinde la infinit. Rădăcinile pot depinde de cât, deci nu se obține o scriere în grupul liber obișnuit. [Dicționarele fixe](Width/Thin.md) cer o analiză separată.

Alte două direcții verificate sunt [colorările tuplurilor](Lean/Color.md) și [unitățile algebrei integrale](Lean/IntegralWalk.md). Ambele identifică o condiție care ar trebui satisfăcută într-un exemplu infinit, fără a construi un asemenea exemplu.

## 6. Reproducere și limitele verificării

Comenzile actuale pentru toate modulele se află în [ghidul de reproducere](README.md).

[Verificarea criteriului de creștere](Axioms.md) și [conversia cuvântului](Axioms.md) folosesc numai axiomele standard. [Echivalența cu finitudinea](Axioms.md) moștenește din proiect verificările compilate pentru Axis.passA, Axis.passB și PC.rank_test. [Ipoteza de izolare](Lean/Geodesic34.lean) privind imaginea în cât este explicită. Pentru [calculele de lățime](Width/Snapshot.md) scriptul citește cele patru fișiere direct din acest depozit.
