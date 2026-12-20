# Cât de multe scurtări noi ar forța finitudinea

Lucrăm cu scrieri pozitive, inclusiv cuvântul vid. Notăm cu $G$ mulțimea tuturor scrierilor de lungime minimă în grupul Burnside liber. Un cuvânt $d$ este un **tipar minimal** dacă nu este în $G$, dar ștergerea primei sau a ultimei litere dă în ambele cazuri un cuvânt din $G$. Aceasta este definiția `Critical` din [Tail.lean](Lean/Tail.lean). Dacă un cuvânt are lungime minimă, fiecare factor al lui are lungime minimă. Prin urmare orice cuvânt care nu e minim conține un tipar minimal.

## Rezultatul condițional

Dacă pentru orice $k$ de la 27 în sus numărul de tipare minimale noi de lungime $k$ este cel mult $(38/25)^k$, atunci $B(2,5)$ e infinit. De fapt, e suficient să numărăm numai tiparele vizibile definite mai jos. Argumentul folosește un calcul finit până la lungimea 26 și o implicație verificată în Lean. Ipoteza pentru lungimi arbitrare nu este demonstrată. Calculul suplimentar la 27 verifică prima instanță din ea.

## Partea finită

[seeds.txt](Checks/seeds.txt) conține cele 3.614 tipare minimale până la 26. Automatului îi dăm ca stări prefixele acestor tipare. La adăugarea unei litere păstrăm cel mai lung sufix care este un prefix din listă. Un tipar complet este o stare de respingere. Dacă o stare primește scorul zero, procesul rămâne definitiv la zero pe acea ramură.

Pentru un cuvânt $w$ notăm cu $v(w)$ scorul său, cu $Z(w)$ potențialul său și cu $I(w)$ indicatorul că scorul este pozitiv. Scorul la rădăcină e 1, potențialul acolo e 0. Avem $0≤v≤1$, $Z≥0$. Ambele sunt zero după respingere. Pentru $q=46/25$ sunt verificate inegalitățile

$$v(wa)+v(wb) ≥ (191/100)v(w),$$
$$v(w)-(87/100)I(w) ≥ (Z(wa)+Z(wb))/q-Z(w).$$

[Discount.cpp](Checks/Discount.cpp) construiește scorurile și potențialul în milionimi întregi. Se folosește primul rând din [DiscountCheck.expected](Checks/DiscountCheck.expected). Sunt 33.513 stări, dintre care 29.043 cu scor pozitiv. Verificarea Python [replay.py](Checks/replay.py) reconstruiește tranzițiile prin sufixe de șiruri și reface iterația simultan, independent de ordinea actualizărilor C++. Verificarea se face prin înmulțiri întregi.

## Partea formală

Luăm $f(w)=q^{-|w|}v(w)$, $m(w)=q^{-|w|}I(w)$ și $z(w)=q^{-|w|}Z(w)$. Pentru o mulțime finită $S$ de scrieri minime închisă la prefixe, a doua inegalitate se însumează. Fiecare potențial interior se anulează, iar termenii rămași pe muchiile care ies sunt nenegativi. Rezultă

$$F=∑_{w∈S} f(w) ≥ (87/100)∑_{w∈S}m(w).$$

Un tipar $d$ este vizibil dacă există un $u∈G$ pentru care $v(ud)>0$. Niciun tipar scurt din listă nu e vizibil. Fie $b_k$ numărul celor vizibile de lungime $k$. Deoarece un prefix cu scor zero nu se reactivează, pentru orice $d$ avem

$$∑_{u∈S} f(ud) ≤ q^{-|d|}∑_{u∈S}m(u) ≤ (100/87)q^{-|d|}F.$$

Dacă grupul ar fi finit, am putea lua $S=G$, fiindcă toate lungimile minime ar fi mărginite. Orice extensie cu o literă a unui cuvânt din $G$ fie rămâne în $G$, fie are ca sufix un tipar minimal. Acest sufix trebuie să conțină ultima literă, altfel prefixul inițial nu era minim. Prefixul dinaintea lui rămâne minim. Numărând extensiile cu scor pozitiv, fiecare dintre ele are un singur părinte. Prima inegalitate și estimarea de mai sus dau

$$191/184 ≤ 1 + (100/87)∑_{k≥27} b_k q^{-k}.$$

Dacă $b_k ≤ (38/25)^k$, termenul suplimentar e cel mult

$$(100/87)(19/23)^{27}/(1-19/23) < 7/184.$$

Aceasta este contradicția. [Weighted.lean](Lean/Weighted.lean), [Discount.lean](Lean/Discount.lean), [Tail.lean](Lean/Tail.lean) și [Criterion.lean](Lean/Criterion.lean) implementează argumentul la fiecare plafon finit. Pentru fiecare n se iau scrierile din G până la n și se presupune că nu mai există nicio scriere nouă la n în testul local. Se obține aceeași contradicție, cu sume finite. [Growth.lean](Lean/Growth.lean) trece de la toate aceste niveluri la infinitate.

Demonstrația Lean primește ca date ipotezele `Weight`, `Potential` și `Tail`. Scripturile și construcția prin automat justifică primele două pe baza calculului HWW. Lean nu citește tabelele. `Tail` rămâne obstacolul matematic. Chiar dacă pragul ar fi depășit, acest lucru singur nu ar demonstra finitudinea.
