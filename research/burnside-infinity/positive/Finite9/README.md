# Ce se schimbă la rădăcinile pozitive de nouă litere

Fie $F$ grupul liber pe $a,b$ și

$$G_9=F/\langle\!\langle r^5 : r\text{ pozitiv},\ |r|\le9\rangle\!\rangle.$$

Folosim perechea

~~~text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
~~~

**Rezultat.** Cel mai mare cât nilpotent al lui $G_9$ este deja $R(2,5)$. În particular, $U=V$ în toate câturile nilpotente ale lui $G_9$. Orice imagine finită rezolubilă a lui $G_9$ în care $U\ne V$ are ordin cel puțin

$$5^9\cdot 11^{125}>10^{136}.$$

Mai precis, orice cât finit rezolubil care nu este un 5-grup are un cât $D\rtimes P$, unde $D$ este elementar abelian de caracteristică $\ell\ne 5$, iar $P$ este un 5-grup de exponent 5 și de clasă cel puțin 6. Peste închiderea algebrică, o componentă ireductibilă a lui $D$ are dimensiune cel puțin 125. În caracteristica 2 rezultă $\dim_{\mathbf F_2}D\ge500$.

Acesta este un rezultat despre o prezentare trunchiată. Existența unei imagini care separă cuvintele rămâne deschisă. Demonstrația este pe hârtie, cu verificări finite exacte. Nu este formalizată în Lean.

## 1. De ce se opresc câturile nilpotente

Folosim drept ipoteză externă prezentarea Havas–Wall–Wamsley a celui mai mare cât finit $R$ de exponent 5, ca în depozitul math-lean. Punem $N=\ker(F\to R)$. Spațiul

$$C=N/[F,N]N^5$$

are dimensiune 33 peste $\mathbf F_5$. [Central.mjs](../../../burnside-joint/code/Central.mjs) verifică socoteala cu cei 595 de termeni centrali adăugați relațiilor de comutare și de putere din prezentarea lui $R$. Alegerea celor 32 de generatori definiți prin comutatori și cele 7106 suprapuneri dau rang 562. Termenii centrali generează nucleul fiindcă regulile prezintă $R$. Cele 33 de atribuiri de coordonate anulează constrângerile și evaluează 33 de puteri a cincea în baza canonică. Pentru utilizarea de aici este suficient că matricea suprapunerilor are nucleu de dimensiune 33 și că aceste atribuiri îi dau o bază. Astfel, dacă niște puteri au rang 33 în coordonate, expresiile lor împreună cu rândurile constrângerilor generează toate cele 595 de coordonate formale.

[rootrank.mjs](rootrank.mjs) aplică această colecție la rădăcinile pozitive. O rotație dă o conjugată, iar o putere a unei rădăcini mai scurte dă un multiplu în $C$.

| Lungime maximă | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Rang | 2 | 3 | 5 | 8 | 11 | 15 | 21 | 27 | 33 |

Același calcul colectează $UV^{-1}$ la identitate în $R$. La lungimea 8 vectorul său încă este în afara spațiului generat.

Pentru orice cât nilpotent $Q$ al lui $G_9$, fiecare factor al seriei centrale inferioare este generat de finit de mulți comutatori multiliniari de generatori de ordin cel mult 5. Rezultă că $Q$ este un 5-grup finit. Dacă imaginea $J$ a lui $N$ în $Q$ ar fi netrivială, $J/[Q,J]J^5$ ar fi nenul. Într-adevăr $J=[Q,J]$ este imposibil prin nilpotență, iar orice 5-grup abelian finit netrivial are un cât de ordin 5. Dar $C$ se proiectează pe acest spațiu și generatorii lui de lungime a rădăcinii cel mult 9 se anulează. Deci $Q$ provine din $R$.

## 2. Reducerea la transformări afine

Dintr-o imagine rezolubilă finită care nu este un 5-grup alegem un cât $L$ de ordin minim cu această proprietate. Un subgrup normal minimal $D$ este elementar abelian de caracteristică $\ell$, deoarece ultimul termen netrivial al seriei derivate a lui $D$ și subgrupurile sale caracteristice primare sunt normale în $L$. Avem $\ell\ne5$, fiindcă $L/D$ este un 5-grup. Un subgrup Sylow $P$ pentru 5 se proiectează izomorf pe $L/D$, deci $L=D\rtimes P$. Grupul $P$ este cât al lui $R$ prin punctul 1.

Reprezentarea lui $P$ pe $D$ este ireductibilă peste $\mathbf F_\ell$ prin minimalitatea lui $D$. Ea este fidelă, deoarece nucleul acțiunii ar fi normal în $L$, iar câtul ar avea încă un subgrup de ordin divizibil cu $\ell$. Grupul $P$ este netrivial, deoarece $L$ este generat de elemente de ordin care divide 5.

Lucrăm peste închiderea algebrică $k$ a lui $\mathbf F_\ell$. Descompunerea în componente ireductibile se obține prin medierea proiecțiilor peste $P$. Cel puțin o componentă trebuie să admită transformări afine $z\mapsto Az+u$, $z\mapsto Bz+v$ care satisfac toate relațiile lui $G_9$ și nu au punct fix comun. Altfel punctele fixe ale componentelor ar da un punct fix pentru $L$, deși $D$ conține translații netriviale. Nu presupunem că perechea $U,V$ rămâne separată în acest cât minimal.

Orice reprezentare ireductibilă a unui 5-grup de exponent 5 este monomială peste $k$, cu intrări nenule în $\mu_5$. Iată un argument direct. În imaginea fidelă, dacă grupul nu e abelian alegem un element necentral a cărui clasă e centrală modulo centru. Împreună cu centrul generează un subgrup normal abelian. Spațiile proprii simultane ale acestuia sunt permutate tranzitiv și sunt cel puțin două. Stabilizatorul unui spațiu este propriu și acționează ireductibil acolo, căci translațiile unui subspațiu invariant propriu nenul ar genera un subspațiu propriu nenul al reprezentării inițiale. Inducția și transportarea bazei prin reprezentanții claselor laterale dau afirmația. Cazul abelian se diagonalizează. În particular dimensiunea $d$ este o putere a lui 5.

Pentru $d=1$, dacă ambii generatori liniari sunt identitatea atunci ambele translații sunt nule. Altfel schimbăm eventual generatorii, astfel încât $A$ să fie o rădăcină primitivă de ordin 5. Mutăm originea în punctul fix al primei transformări. Există $0\le i\le4$ cu $A^iB=1$. Atunci $a^i b$ acționează prin translație, care trebuie să fie nulă. Rezultă $v=0$.

## 3. Testul de rang pentru dimensiunile 5, 25 și 125

În toate cazurile testate, după schimbarea eventuală a generatorilor, permutarea lui $A$ are numai cicluri de lungime 5. Schimbând baza diagonal pe fiecare ciclu putem lua, pentru o rădăcină primitivă $\zeta$,

$$(Az)_i=z_{\alpha(i)},\qquad (Bz)_i=\zeta^{p_i}z_{\beta(i)}.$$

Produsul scalarilor în fiecare ciclu al lui $A$ este 1 prin $A^5=1$. Transformarea afină a lui $a$ are punct fix prin medierea unei orbite. Alegem originea acolo și obținem $u=0$. Rămân $d$ necunoscute $v_i$. Pentru relația $r^5$ pornim din fiecare poziție cu exponent cumulat $s=0$. La litera $a$ mergem la $\alpha(i)$. La litera $b$ adunăm $\zeta^s v_i$ la translația totală, apoi punem $s\gets s+p_i$ și mergem la $\beta(i)$. Suma trebuie să fie zero. Aceste ecuații sunt liniare.

Într-o componentă ireductibilă de dimensiune $d>1$, vectorii $v=(1-B)w$ cu $Aw=w$ formează un spațiu de dimensiune $d/5$. Într-adevăr nucleul ar fi format din vectori fixați de ambele matrice. Aceste soluții dau puncte fixe comune. Este suficient, așadar, un rang de cel puțin $4d/5$. Toate certificatele lucrează uniform în caracteristicile diferite de 5. O schimbare de la $\zeta$ la orice altă rădăcină primitivă este permisă.

### Dimensiunea 5

Imaginea pe poziții este ciclică tranzitivă. Pe $\mathbf F_5$ scriem $\alpha(i)=i+1$ și $\beta(i)=i+t$. Exponenții lui $B$ sunt un șir neconstant $p$ cu sumă zero. Dacă $t=0$, suma zero rezultă din $(AB)^5=1$. Un șir constant ar da o acțiune reducibilă. Până la rotații și scalări nenule ale șirului rămân 31 de posibilități pentru fiecare dintre cei cinci pași $t$.

[degree5.py](degree5.py) fixează o coordonată $v_i=0$ cu $p_i\ne0$ folosind translațiile constante ale originii. Coeficientul $1-\zeta^{p_i}$ este inversabil în orice caracteristică diferită de 5. Pentru celelalte patru coloane codul dezvoltă rândurile și multiplii lor prin $1,\zeta,\zeta^2,\zeta^3$ în baza integrală a lui $\mathbf Z[\zeta]$. Reducerea euclidiană dă 16 pivoți al căror produs în valoare absolută este o putere a lui 5. Rândurile generează astfel cele patru coloane după inversarea lui 5. Toate cele 155 de cazuri se închid folosind rădăcini de lungime cel mult 7.

### Dimensiunea 25

Orice 5-subgrup al lui $S_{25}$ este, după renumerotare, conținut în $C_5\wr C_5$. Acest produs are ordin $5^6$, partea de 5 din $25!$. Din tranzitivitate, măcar unul dintre generatori mișcă cele cinci blocuri ciclic. Îl luăm pe primul. Alegem aceeași origine verticală transportată prin $A$ și renumerotăm blocurile. Astfel

$$\alpha(i,j)=(i+1,j),\qquad \beta(i,j)=(i+t,j+q_i).$$

Șirul $q$ este nenul și de sumă zero, inclusiv pentru $t=0$ prin $(AB)^5=1$. Până la rotații și scalări verticale sunt 32 de posibilități, incluzând cazul constant nenul.

[phases.py](phases.py) impune pe fazele lui $B$ condițiile liniare modulo 5 date de întoarcerea fazei pentru fiecare $r^5$. Rămâne posibilă schimbarea de bază diagonală constantă pe fiecare ciclu al lui $A$. Aceasta adună la faze un vector $w_i-w_{\beta(i)}$ cu $w_{\alpha(i)}=w_i$. Se fixează la zero coordonatele pivot ale acestui spațiu. Pentru cele 160 de acțiuni obținem 150 de spații de dimensiune 4, cinci de dimensiune 5 și cinci de dimensiune 6. Cazul fazei nule este reducibil. După scalarea fazelor nenule rezultă

$$150\frac{5^4-1}{4}+5\frac{5^5-1}{4}+5\frac{5^6-1}{4}=46835$$

de teste. [lift.cpp](lift.cpp) obține 20 de pivoți în fiecare caz. Calculul este în $\mathbf Z[\zeta]$ cu $1+\zeta+\zeta^2+\zeta^3+\zeta^4=0$. Un pivot se acceptă când produsul cu celelalte trei conjugate Galois este o putere a lui 5. Toate operațiile păstrează apartenența la spațiul rândurilor după inversarea lui 5. Rândurile nefolosite pot fi omise. Schimbarea ordinii de examinare servește doar la obținerea pivoților. Dimensiunea 25 este exclusă.

### Dimensiunea 125 când clasa este cel mult 5

Dacă $P$ are clasa cel mult 5, atunci $\gamma_3(P)$ este abelian și de indice cel mult 125. Alegem un vector propriu simultan. Translațiile lui prin reprezentanții claselor laterale generează întreaga componentă. Rezultă $d\le125$. Pentru $d=125$ ele formează o bază, iar acțiunea permută regulat pozițiile prin $P/\gamma_3(P)$. Acest grup este grupul Heisenberg de ordin 125. În coordonatele

$$(i,j,k)(u,v,w)=(i+u,j+v,k+w+iv)$$

generatorii marcați sunt $(1,0,0)$ și $(0,1,0)$. Aceasta rezultă din prezentarea pe doi generatori de exponent 5 și clasă 2, cu comutator central. Putem indexa funcțiile pe grup astfel încât $\alpha,\beta$ să fie înmulțirile la dreapta cu acești generatori.

[class5.py](class5.py) impune pe faze relațiile pozitive și, numai pentru **partea liniară**, cei 16 comutatori simpli $[a,b,z_1,z_2,z_3,z_4]$ cu $z_i\in\{a,b\}$. La litera $B=b^{-1}$ se merge întâi la poziția anterioară și se scade faza de acolo. După eliminarea schimbărilor diagonale de bază rămân șapte parametri. Înmulțirea la stânga pe grupul Heisenberg comută cu ambele permutări. Pe cele 19.531 de drepte nenule ale parametrilor ea dă 211 orbite, cu distribuția de mai jos.

| Mărimea orbitei | 1 | 5 | 25 | 125 |
|---|---:|---:|---:|---:|
| Număr de orbite | 6 | 30 | 25 | 150 |

[minors.cpp](minors.cpp) selectează minori de ordin 100 ai ecuațiilor de translație obținute **doar** din relațiile pozitive. [reconstruct.py](reconstruct.py) verifică pentru fiecare reprezentant că normele întregi ale minorilor aleși au cel mai mare divizor comun o putere a lui 5. Rezultă rang cel puțin 100 în orice caracteristică diferită de 5. Într-adevăr, dacă toți minorii s-ar anula pentru o rădăcină primitivă într-o asemenea caracteristică, normele lor s-ar anula și ele.

Norma fiecărui determinant este calculată exact. Pentru fiecare prim $p\equiv1\pmod5$ din [primes.py](primes.py), se evaluează același minor la toate cele patru rădăcini primitive din $\mathbf F_p$ și se înmulțesc determinanții. Dacă rândul $j$ conține $m_j$ contribuții înainte de reducere, norma euclidiană a rândului în fiecare încorporare complexă este cel mult $m_j$. Inegalitatea Hadamard dă o limită $2^b$ pentru norma determinantului, cu $b=4\sum_j\lceil\log_2 m_j\rceil$. Norma este un întreg nenegativ prin conjugarea complexă în perechi. Modulul cumulat depășește $2^b$, deci reconstrucția chineză este univocă. Alegerea minorilor poate fi arbitrară, iar rezultatul este acceptat numai dacă testul divizorului comun reușește pentru toate cele 211 cazuri.

## 4. Ordinul minim

Am demonstrat că $P$ are clasă cel puțin 6 și $d\ge125$. Centrul lui $P$ conține un element $z$ de ordin 5, care nu poate fixa niciun vector nenul din $D$ prin ireductibilitate și fidelitate. Pe componenta absolut ireductibilă, $z$ acționează printr-o rădăcină primitivă de ordin 5. Automorfismul Frobenius produce $e=\operatorname{ord}_5(\ell)$ valori proprii diferite, fiecare având multiplicitate cel puțin $d$. Astfel $|D|\ge(\ell^e)^{125}\ge11^{125}$, deoarece $\ell^e$ este o putere de prim mai mare decât 1 congruentă cu 1 modulo 5, iar 6 nu e putere de prim.

Pentru limita $|P|\ge5^9$ folosim primele straturi ale tabelei HWW. [rootrank.mjs](rootrank.mjs) verifică ponderile prin comutatorii definitori și verifică faptul că fiecare comutare dă termeni de pondere cel puțin suma ponderilor. Deci generatorii de pondere cel puțin $j$ generează $\gamma_j$ și în orice cât. În stratul 5 folosim o formă liniară nenulă, cu valori $c,d'$ pe generatorii 9 și 10. Stratul 5 e nenul pentru că grupul are clasă cel puțin 6. Comutarea cu primul și cu al doilea generator, urmată de forma liniară, dă pentru elementele 6, 7, 8 din stratul 4 rândurile

$$ (0,3c),\qquad(c,2d'),\qquad(d',0). $$

Rangul lor este 2. Pentru elementele 4 și 5 din stratul 3, două comutări succesive dau rândurile

$$(0,3c,c,2d'),\qquad(c,2d',d',0),$$

tot de rang 2. Aceste operații sunt liniare pe straturile respective. Primele șase straturi au astfel dimensiuni cel puțin $2,1,2,2,1,1$, cu suma 9. Pentru primul strat folosim că un grup nilpotent neabelian nu poate avea abelianizarea ciclică. Înmulțind limitele de ordin pentru $D$ și $P$ obținem afirmația.

## Reproducere

Rulează `bash replay.sh` cu Node.js 20+, Python 3.9+ și un compilator C++17. Verificarea durează aproximativ un minut. [Replay.expected](Replay.expected) păstrează rezultatul. Scriptul de reproducere verifică rangurile și ipotezele numerice, fără a decide dacă există o imagine care separă perechea. Se folosesc direct fișiere din `research`.
