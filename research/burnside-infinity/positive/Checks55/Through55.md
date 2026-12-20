# Toate cuvintele pozitive triviale în R până la 55 de litere

**Calcul extern lui Lean.** Pentru orice cuvânt pozitiv $w$ de cel mult 55 de litere,

$$\pi(w)=1\text{ în }R(2,5)\quad\Longleftrightarrow\quad w=1\text{ în }B(2,5).$$

Aici $\pi$ este proiecția HWW. Pentru sensul dificil se folosesc tabela HWW, cele 5.548 de scurtări din [lista obținută prin excluderea a 216 intrări](omitted.txt), verificate ca identități în B în [verificatorul de scurtări](../Checks/replay.py), și căutarea de mai jos. Afirmația privește cuvinte pozitive comparate cu identitatea. Pentru comparația directă a două cuvinte pozitive ar trebui să luăm în calcul și costul transcrierii inversei.

## Căutarea

Ca în [Boundary45.md](Boundary45.md), rotim și scurtăm în cerc până nu mai rămâne un factor stâng din dicționar. Este suficientă o singură ordine a scurtărilor, fără ipoteza de confluență. [Through55.cpp](Through55.cpp) enumeră toate rezultatele ireductibile din clasa identității în R, câte un minim prin rotație ciclică. Fiecare are lungimea multiplu de cinci.

Pentru economia de memorie, în prima jumătate a cuvântului se testează o condiție necesară pentru a fi minim printre rotații. Dacă prefixul curent are lungime $i$ și perioadă $p$, litera următoare nu poate fi mai mică decât litera de indice $i-p$ (indexare de la zero). Altfel rotația începând la $p$ ar fi mai mică. În caz de egalitate se păstrează perioada, iar dacă litera este strict mai mare se reține perioada trivială $i+1$. La $i=0$ ambele litere sunt permise. Această filtrare nu depinde de teoreme despre numărul de coliere.

| Lungime | Prime jumătăți testate | Candidați ciclici după primele 18 coordonate | Minime ciclice în R |
|---:|---:|---:|---:|
| 5–40 | | | 0 |
| 45 | 308.134 | 184 | 26 |
| 50 | 1.034.879 | 1.059 | 64 |
| 55 | 6.454.161 | 5.776 | 132 |

Toate cele [222 de cuvinte](Through55.rows) se reduc la identitate prin reducere liberă, rotații și înlocuirea unor porțiuni din puteri a cincea cu inversele complementelor, verificată în [Context.py](Context.py). Orice succesiune de rotații, scurtări și reduceri folosite aici păstrează proprietatea de a fi trivial în B. Prin urmare niciunul dintre cuvintele pozitive prin lungimea 55 nu poate fi martor de infinitate prin netrivialitate în B și trivialitate în R.

## O restricție asupra locului în care se poate obține semnătura lui U,V

Notăm cu $L$ cele [șase forme](Four.md) și cu $D_z=M(z)-1$ diferența de dezvoltări Magnus. Cuvintele pozitive de cel mult 55 de litere din clasa identității dau exact 127 de semnături $L(D_z)$, inclusiv zero. Nicio diferență între două dintre ele nu este vectorul $231132=L(D_{UV^{-1}})$.

Pentru a verifica afirmația, [Context.py](Context.py) controlează fiecare dintre cei 222 de reprezentanți. Coeficienții monomilor de gradele 1 și 2 ai lui $D_z$ sunt zero, iar $L(PD_zQ)$ depinde numai de $PQ$ și se anulează când $|P|+|Q|>2$. Aceste reguli se păstrează la rotații și la refacerea scurtărilor, ca în argumentul până la 45. Pentru partea de grad mic se verifică direct și egalitatea acelor coeficienți pe ambele părți ale fiecărei scurtări. În consecință $L(D_{z_1z_2^{-1}})=L(D_{z_1})-L(D_{z_2})$ pe această familie, deoarece produsele ce conțin două erori sunt anulate.

Fie acum $45\le n\le55$, iar $p,q$ cuvinte pozitive de cel mult $n$ litere cu aceeași imagine $g$ în R. Dacă $g^{-1}$ are o scriere pozitivă $t$ de lungime cel mult $59-n$, atunci $pt,qt$ au cel mult 55 de litere, întrucât lungimile sunt divizibile cu cinci. Rezultă simultan

$$p=q\text{ în }B,\qquad L(D_{pq^{-1}})\ne231132.$$

În particular, la plafonul 45, o pereche purtând întreaga semnătură a lui U,V trebuie să se afle într-o clasă a cărei inversă cere cel puțin 15 litere pozitive. Într-o deducție locală ipotetică a lui U=V, prima apariție a semnăturii complete trebuie să fie o tranzitivitate în afara acestor clase. Adăugările, anulările și simetria nu o pot produce pentru prima dată, dacă identificăm semnătura cu opusul ei. Din aceleași calcule nu reiese o interdicție pentru celelalte clase.

## Reproducere

Din directorul acestui fișier se rulează `c++ -O3 -std=c++17 Through55.cpp -o through` și `./through > fresh.rows`, apoi `diff -u Through55.rows fresh.rows`. Pentru verificarea reducerilor în B se rulează separat `(cd ../Checks && python3 -B replay.py)` pentru scurtările până la 27 și `PYTHONPATH=../Checks python3 -B Context.py`. Verificatorul controlează că dicționarul este o sublistă din fișierul `cut.txt` de lângă `compress.py`. [Rezultatul C++](Through55.expected) și [verificarea independentă a semnăturilor](Context.expected) sunt incluse.
