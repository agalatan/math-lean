# De ce sunt necesari cel puțin 21 de factori

Notăm cu $F$ grupul liber pe $a,b$. Cuvintele $U,V$ sunt cele din [pagina principală](../README.md). Considerăm o egalitate în $F$

$$UV^{-1}=\prod_{i=1}^{m} h_i r_i^{5\epsilon_i}h_i^{-1},\quad \epsilon_i\in\{-1,1\},\quad r_i\in\{a,b\}^{1\ldots9}.$$

Conjugatorii sunt arbitrari. Concluzia este $m\ge 21$. Nu afirmăm existența unei asemenea scrieri, nici pentru 21 și nici pentru mai mulți factori.

## 1. Două niveluri de coordonate

[Check91.cpp](Check91.cpp) și [argumentul de consistență](Check91.md) verifică direct un grup auxiliar $P$ cu $5^{91}$ forme normale. Pentru această limită este suficientă tabela [group2.txt](run0/group2.txt) și verificarea suprapunerilor ei. Nu avem nevoie de maximalitatea lui $P$ sau de ipoteza că acesta ar avea exponent 5.

În $P$, imaginile tuturor puterilor considerate sunt în subgrupul abelian $A$ pe generatorii 35–91. Ultimele 24 de coordonate constituie un subgrup central $D$. În $A/D$ sunt 33 de coordonate peste $\mathbf F_5$. În $A$, numai coordonatele 35 și 36 au transport la ridicarea la puterea a cincea, spre 68 și respectiv 70. Folosim deci două coordonate modulo 25 și celelalte 53 modulo 5. Din $U=g u$ și $V=g v$ cu același prefix de 34 de coordonate rezultă $V^{-1}U=v^{-1}u$, conjugat cu $UV^{-1}$. Calculăm diferența în $A$, inclusiv transporturile.

O rădăcină se scrie, până la rotație, ca o putere $s^j$ a unei rădăcini primitive. Rotația schimbă doar conjugatorul. Programul verifică toate cele 127 de rădăcini primitive până la nouă litere, apoi ridicăm la toate multiplicitățile semnate permise. Cele două calcule independente ale primelor 33 de coordonate dau o schimbare de bază inversabilă, inclusiv pentru țintă.

## 2. Căutarea la primul nivel

Folosim [Split.py](../Positive9/Split.py) și [descrierea descompunerii](../Positive9/README.md). Avem 80 de vectori nenuli până la semn. Reversia cuvintelor dă 38 de vectori ficși și 21 de perechi. Pe partea antisimetrică de dimensiune 15 există $5^6$ soluții pentru diferențele coeficienților perechilor. Dintre ele, 1.344 au costul minim cel mult 20. Niciuna nu are cost sub 13.

[All.cpp](All.cpp) fixează fiecare astfel de diferență și enumeră toate posibilitățile pentru sumă. Coeficienții sunt aleși în $[-2,2]$. În componenta simetrică de dimensiune 18 rămân cel mult șapte locuri pentru vectori ficși, împărțite în cel mult patru plus cel mult trei. Se păstrează toate reprezentările, inclusiv cele cu aceeași cheie. După eliminarea permutărilor rezultă o singură multimulțime de lungime 19 și treisprezece de lungime 20. [A doua implementare](Audit/allsecond.cpp) inversează părțile căutării și reface independent enumerarea.

Costul minim de 19 lasă loc pentru o singură unitate suplimentară. La soluția de 19 putem adăuga un vector zero sau putem înlocui două copii identice cu trei copii opuse. Există două astfel de tipuri dublate. Orice pereche de semne opuse ar economisi două locuri, la fel și două înlocuiri independente. Patru copii identice ar economisi trei locuri. Aceste observații justifică trecerea de la 14 la 17 cazuri.

## 3. Conjugatorii

[Verify.py](Verify.py) ridică aceste cazuri la 1.828 de alegeri de rădăcini și multiplicități semnate, numărând locurile separat. În abelianizarea liberă vectorul sumelor de exponenți ale țintei este $(0,5)$. Prin urmare suma semnată pentru rădăcini trebuie să fie $(0,1)$. Rămân 32 de alegeri.

Conjugarea unui element din $A$ adaugă un vector din $D$. Fiindcă $D$ este central și $P$ e generat de primele două litere, toate modificările posibile sunt în spațiul generat de cele două deplasări elementare pentru fiecare factor. Dacă reziduul după scăderea factorilor neconjugați e în afara acestui spațiu, niciun conjugator nu poate repara ecuația. Pentru toate cele 32 de alegeri, adăugarea reziduului mărește rangul cu unu. Rangurile inițiale sunt 17 în 16 cazuri, 18 în 7 cazuri și 19 în 9 cazuri. [Auditul](Audit/Audit.md) include o implementare distinctă care înmulțește deplasările chiar și cu multiplicitățile nule modulo 5.

## 4. Câturile nilpotente exacte ale prezentărilor trunchiate

Fie $G_k$ câtul lui $F$ prin puterile a cincea ale tuturor rădăcinilor pozitive de lungime cel mult $k$. Aici folosim ca dată prezentarea HWW a lui $R$. Cerem imagini de grup ale întregii prezentări trunchiate, spre deosebire de deducția locală cu un plafon asupra cuvintelor intermediare.

[Tower.cpp](Tower.cpp) pornește de la prezentarea triunghiulară cu 34 de generatori. Testează toate extensiile centrale elementar abeliene obținute prin ridicarea celor doi generatori. La fiecare regulă adaugă un termen central formal. La regulile care definesc generatorii ulteriori se alege termenul zero, fiindcă putem defini ridicarea acelui generator prin regula însăși. Inițial există 32 de astfel de alegeri. În pasul următor fiecare coloană liberă definește exact un generator nou cu coeficient unu în regula corespunzătoare. Acesta se poate izola după literele deja definite. În total se fixează astfel $n-2$ ridicări pentru o tabelă cu $n$ litere.

Pentru fiecare suprapunere se colectează ambele ramuri și se impune egalitatea termenilor centrali. Cazurile sunt trei litere strict descrescătoare, o putere urmată de o literă mai mică, o literă mai mare urmată de o putere și o literă care se suprapune cu propria putere. În ultimul caz relația de comutare a literei cu rezultatul puterii implică toate deplasările, iar pentru rezultat vid este automată. Suprapunerile disjuncte comută. Terminarea urmează din forma triunghiulară, ca în [verificarea independentă](Check91.md). Se adaugă și ecuațiile de putere cerute în $G_k$. O bază a nucleului sistemului dă extensia simultană. Într-adevăr, orice extensie centrală elementar abeliană cu ridicările alese satisface toate aceste ecuații în fiecare coordonată. Reciproc, ecuațiile rezolvă toate suprapunerile și dau forme normale unice, iar regulile de definire asigură generarea de primele două litere.

| Bază | Suprapuneri calculate | Dimensiune disponibilă | Legi adăugate | Dimensiune rămasă |
|---|---:|---:|---|---:|
| 34 | 7.106 | 33 | până la 8 | 6 |
| 40 | 11.441 | 28 | până la 8 | 0 |
| 34 | 7.106 | 33 | până la 9 | 0 |

De ce este suficient acest test? O imagine nilpotentă generată de două elemente de ordin care divide 5 este un 5-grup finit. Fiecare factor al seriei centrale inferioare este generat de un număr finit de comutatori simpli, de ordin care divide 5 prin multiliniaritate pe straturi. Dacă o asemenea imagine nu ar factoriza prin câtul terminal $Q$, luăm imaginea diagonală în produsul ei cu $Q$. Nucleul $K$ al proiecției pe $Q$ ar fi nenul. În acest 5-grup finit $E$, câtul $K/[E,K]K^5$ este nenul. Într-adevăr $K/[E,K]$ nu poate fi nul prin nilpotență, iar un 5-grup abelian finit nenul are un cât nenul modulo puteri a cincea. Obținem o extensie centrală elementar abeliană proprie, generată de ridicările celor două litere, în contradicție cu dimensiunea zero.

Rezultă că cel mai mare cât nilpotent al lui $G_8$ are ordinul $5^{40}$ și nucleu central de dimensiune 6 deasupra lui $R$. Cel al lui $G_9$ este chiar $R$. Orice familie suplimentară de legi de lungime 9 se impune în primul cât prin factorizarea cu spațiul generat de vectorii ei. Dacă rangul e $r$, ordinul maxim devine $5^{40-r}$. Egalitatea $U=V$ în toate câturile nilpotente este echivalentă cu apartenența țintei la acel spațiu.

[Chart.py](Chart.py) verifică aceeași schimbare de coordonate simultan pentru cele 24 de clase și țintă, între cele trei calcule. Literele A–J din [Subsets.csv](Subsets.csv) aparțin tabelului [Four.md](../Checks55/Four.md). Corespondența către [Classes.csv](../Positive9/Classes.csv), în ordinea A–J, este B, A, I, E, F, D, H, C, J, G. Pentru 638 din 1.024 de selecții există separare nilpotentă. În celelalte 386 orice cât nilpotent identifică perechea. Acest ultim rezultat nu implică egalitatea în prezentarea trunchiată.

## Reproducere

Rulează `bash Replay.sh` cu Python 3.9+ și Clang sau GCC în mod C++17, cu aserțiunile active. Sunt regenerate grupurile, coordonatele și clasificarea. Se verifică ambele liste de rezultate ale enumerării. Pentru a reface și cele două enumerări complete, folosește `FULL=1 bash Replay.sh`. Rezultatele păstrate sunt [Replay.expected](Replay.expected), [hit20](hit20) și [allhits](Audit/allhits). Verificarea grupului și căutarea din acest director sunt externe lui Lean.
