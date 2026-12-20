# La plafonul 45, primele anulări sunt forțate

Considerăm proiecția $\pi$ în câtul Havas–Wall–Wamsley și cele [șase forme](Four.md) reunite în $L$. Pentru un cuvânt $w$ punem $D_w=M(w)-1$, unde $M$ este dezvoltarea Magnus în caracteristica 5 trunchiată după gradul 12.

**Rezultat finit.** Dintre toate cuvintele pozitive $w$ cu $|w|\le45$ și $\pi(w)=1$, exact 216 au $L(D_w)\ne0$. Sunt tocmai $r^5$ pentru cele nouă rotații ale fiecăreia dintre cele 24 de rădăcini din [tabel](Four.md). Toate au lungimea exact 45. Rezultatul folosește colectarea HWW externă lui Lean.

## Ce elimină în deducțiile locale

La plafonul 45, în orice deducție a lui $U=V$, trebuie să apară cel puțin patru dintre cele zece rânduri din tabel **în pași de anulare care scot o egalitate din clasa identității în R**. În fiecare dintre acești pași cel puțin o parte este literal o putere $r^5$ din cele 216, iar imediat după anulare are 44 de litere. Dacă se văd doar patru rânduri în astfel de pași, ele sunt ABFJ, AEFG sau BEGJ.

Într-adevăr, asociem oricărei egalități deduse $p=q$ diferența $L(D_{pq^{-1}})$. Ea este aditivă la tranzitivitate, își schimbă semnul la simetrie și se păstrează la adăugarea sau anularea aceleiași litere în stânga sau în dreapta. Aceste reguli rezultă din [calculul cu conjugate](Four.md), deoarece $pq^{-1}$ este produs de conjugate ale puterilor permise. Desfășurăm deducția sub formă de arbore, începând de la concluzie, și oprim fiecare ramură la prima egalitate proiectată în clasa identității. Concluzia este în altă clasă, căci $|U|=34$ nu e multiplu de 5. Frunzele de tip reflexivitate contribuie zero. Celelalte contribuții nenule intră din clasa identității printr-o adăugare sau o anulare, deoarece tranzitivitatea nu schimbă clasa. O adăugare se poate face numai dacă ambele cuvinte au lungimea cel mult 44, caz în care ambele au semnătură zero. Rămân numai anulările descrise, iar cele două valori se scad. O diferență între două puteri poate folosi două rânduri în același pas. Concluzia despre rânduri rezultă din cele șase forme.

Mai departe, pentru orice cuvânt pozitiv $t$ de lungime între 1 și 4, dacă $\pi(w)=\pi(t)^{-1}$ și $|w|\le45$, atunci $|wt|\le45$ prin congruența lungimilor modulo 5. Prin urmare orice valoare nenulă $L(D_{wt})$ cere ca $wt$ să fie una dintre cele 216 de puteri literale. Astfel, pentru mulțimile de cuvinte din aceste clase, cunoaștem toate valorile nenule și scrierile lor exacte. Rămâne posibil ca după alte operații contribuțiile să se combine în restul claselor.

## Verificare

[Boundary45.cpp](Boundary45.cpp) verifică mai întâi cele 5.548 de perechi $s,t$ din [lista obținută prin excluderea a 216 intrări](omitted.txt), luate dintre scurtările până la 27 de litere din calculul distanțelor. Pentru fiecare avem $|t|<|s|$, $\pi(s)=\pi(t)$ și

$$ L\big(P(M(s)-M(t))Q\big)=0 $$

pentru toți monomii $P,Q$. Se verifică toate descompunerile relevante ale celor 965 de monomi, inclusiv segmentele de lungime sub 5. Segmentul vid are automat diferența zero. Numărul de apariții ale unui subșir într-un cuvânt de lungime cel mult 27 e cel mult $2^{27}$, deci încape în tipul folosit. **Nu se presupune completitudinea listei de scurtări.**

După rotații și înlocuiri $s\to t$, orice cuvânt din clasa identității se reduce la unul care nu mai conține vreun $s$ circular. Programul caută aceste ultime cuvinte la toate lungimile nenule divizibile cu cinci până la 45. Un automat de sufixe evită întâi tiparele în fiecare jumătate. Se compară imaginea primei jumătăți cu inversa imaginii celei de-a doua, inițial pe primele 18 coordonate. Se rețin toate coliziunile, cu verificare finală pe cele 34 de coordonate. La trecerea la cuvinte circulare sunt folosite exclusiv tipare de lungime cel mult cea a cuvântului.

[Rezultatul](Boundary45.rows) constă din exact 26 de minime ciclice, toate puteri a cincea de lungime 45. Două au valoarea zero. Valoarea calculată se păstrează când refacem invers scurtările și rotațiile. Mai precis, pentru un cuvânt final, expresia $L(PD_wQ)$ depinde numai de $PQ$, prin verificarea din [Four.py](Four.py). Refacerea unei scurtări păstrează toate aceste expresii. O rotație înseamnă o conjugare, care păstrează aceeași proprietate și valoarea, prin anularea conjugatorului cu inversul său în produsul exterior. Un cuvânt cu semnătură nenulă așadar nu poate fi scurtat deloc, fiindcă rezultatul final are deja lungimea 45. Invers, toate cele 216 puteri sunt în clasa identității și au semnătură nenulă. Programul nu susține că o scurtare individuală este vizibilă la plafonul 45.

Se verifică din acest director cu `python3 -B Four.py`, apoi `c++ -O3 -std=c++17 Boundary45.cpp -o boundary` și `./boundary`. Sunt necesare [Split.hpp](Split.hpp), [HWW.hpp](../Checks/HWW.hpp), [witness.txt](witness.txt) și [lista obținută prin excluderea a 216 intrări](omitted.txt). [Jurnalul](Boundary45.expected) arată câte cazuri au rămas la fiecare lungime.
