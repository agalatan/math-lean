# Prima ecuație a lui Șlepkin și cuvintele pozitive de 60 de litere

Fie $B=B(2,5)$ și $R=R(2,5)$. Numim excepție un cuvânt scris numai cu $a,b$ care este 1 în $R$ și diferit de 1 în $B$.

**Rezultat.** Nu există excepții de lungime mai mică decât 60. La 60, numărul exact este fie zero, fie 120. Este 120 dacă și numai dacă prima ecuație a lui Șlepkin e falsă în $B$. Existența unei excepții ar demonstra infinitatea lui $B$. Posibilitatea ca acea ecuație să fie adevărată într-un $B$ infinit rămâne deschisă.

## Reducerea la două rotații

Pornim de la cele 5.548 de scurtări din [lista obținută prin excluderea a 216 intrări](omitted.txt), submulțime verificată a [dicționarului](../Checks/cut.txt). Sunt identități în $B$ prin [verificatorul](../Checks/replay.py) din prima etapă. Aplicarea oricărei scurtări într-o rotație păstrează proprietatea de a fi 1 în fiecare dintre grupuri. Orice scurtare reduce strict lungimea. În particular, un cuvânt de lungime 60 care se poate scurta și e trivial în $R$ este deja trivial în $B$, folosind [verificarea până la 55](Through55.md). Un cuvânt pozitiv trivial în $R$ are numărul de apariții al fiecărei litere divizibil cu 5, prin abelianizare.

La 60 căutăm toate cuvintele care nu admit niciuna dintre aceste scurtări pe cerc, alegând minimul lexicografic al fiecărei clase de rotații. [Beyond.py](Beyond.py) generează din [Through55.cpp](Through55.cpp) calculul pentru lungimea 60. Fiecare jumătate are 30 de litere, iar codificarea unei jumătăți folosește un bit inițial și 30 de biți de date. Căutarea pe prima jumătate păstrează doar prefixe posibile ale minimelor ciclice. A doua jumătate se citește invers, cu litere inversate în grup. Pentru produsul cu $g^{-1}$ se pregătesc aceleași patru blocuri de coordonate ca pentru produsul cu $g$, înlocuind pasul din tabelă cu patru înmulțiri cu $g$. Cele trei blocuri finale aparțin unui subgrup abelian modulo coordonatele 19–34. Pentru ele se salvează conjugarea $t\mapsto g t g^{-1}$. Pentru o cheie se caută toate potrivirile din tabela sortată, începând de la prima poziție cu același prefix de 22 de biți. Testul final compară toate cele 34 de coordonate HWW.

| Etapă | Număr |
|---|---:|
| Prime jumătăți păstrate | 22.031.033 |
| Potriviri pe primele 18 coordonate | 9.529.578 |
| Minime ciclice după filtrare | 56.527 |
| Identități pe toate cele 34 de coordonate | 188 |
| Reduse la 1 prin puteri a cincea | 186 |
| Rămase | 2 |

[Rezultatele brute](Beyond.rows) și [verificatorul](Check60.py) dau exact următoarele două minime după eliminarea celor 186.

~~~text
P = aabababbaabbaabababbaabbabaababbabaabbababaabbabaababbabaabb
Q = aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb
~~~

Aceste două clase au câte 60 de rotații distincte și se schimbă între ele prin permutarea literelor. În $B$, permutarea celor doi generatori este un automorfism. Astfel fie toate cele 120 de cuvinte sunt triviale, fie toate sunt excepții.

## Identificarea ecuației

Folosim rândul 1 din [transcrierea celor 89 de cazuri](../../shlepkin/Shlepkin-89.csv), corespunzător [articolului lui Șlepkin](https://sciup.org/148176923). Rândul 2 schimbă $a,b$ și inversează ordinea celor două părți. Scriem

~~~text
L = abbabaababbaabababbaababbabaab
R₀ = bababaabbaabbababaabbaabbababa
T = abbaabbababaabbaabbababaabbaab
D = bababaabbaab
~~~

Avem trei egalități **literale**, înainte de a impune orice relații de grup. Cu $\rho_i$ rotația la stânga cu $i$ litere și $\sigma$ permutarea alfabetului,

$$\rho_{49}(Q)=LT=\sigma(\rho_{25}(P)),\qquad R_0 T = D^5.$$

Prin urmare $Q=1$ exact când $L=R_0$. Această echivalență este valabilă pe orice pereche într-un grup de exponent 5. Cuvântul $P$ dă aceeași ecuație pe perechea schimbată. În [Sixty.lean](../Formal/Sixty.lean) egalitățile literale și implicațiile sunt verificate prin nucleul Lean. [Ball60.lean](../Formal/Ball60.lean) verifică inducția completă pentru lungimi sub 60 și echivalența cu legea la lungimea 60, cu două ipoteze explicite despre enumerare, `scan` și `secondHit`. Acestea provin din calculul extern și nu au fost importate ca axiome în Lean.

## Completarea perechii U,V

[Suffix.cpp](Suffix.cpp) enumeră toate scrierile pozitive ale inversei lui $V$ în $R$ până la 41 de litere. Metoda desparte cuvântul în două fără eliminări lexicografice, folosind aceeași proiecție și testul complet HWW. Se verifică toate lungimile posibile, congruente cu 1 modulo 5. [Rezultatul](Suffix.expected) este unic.

~~~text
t = aaabbbabababbbaaabbbabababbbbaabbbbababab
~~~

În $B$, produsul $Vt$ se reduce prin 11 rotații și ștergeri literale de puteri cu rădăcinile $a$, $b$ și $ba$. Astfel $t$ este și unica scriere pozitivă minimă a inversei lui $V$ în $B$. Deoarece $U=V$ în $R$, nici $U$ nu se poate completa la identitate cu un sufix pozitiv mai scurt, nici măcar în $R$. Produsul $Ut$ de 75 de litere este 1 în $B$ exact când $U=V$ în $B$. Acest minim de completare se referă strict la perechea fixată $U,V$.

## Reproducere

Rulează `bash Replay.sh` din acest director cu Python 3 și un compilator C++17, cu aserțiunile pornite. Varianta `SKIP60=1 bash Replay.sh` recalculează lungimile mai mici și verifică cele 188 de rezultate stocate, omițând căutarea exhaustivă la 60. Identificarea matematică a tabelei HWW cu grupul restricționat este o intrare a calculelor.

## Singura coliziune pe segmentele cuvântului de 60

[Pairs.cpp](Pairs.cpp) ia toate segmentele circulare ale lui $P$ de lungime $1\le k\le30$. Pentru fiecare segment $p$ enumeră toate scrierile pozitive $p'$ cu aceeași imagine în $R$ de lungime cel mult $k$. Lungimile posibile sunt $k,k-5,\ldots$. Tabela se construiește pentru prima jumătate a lui $p'$, iar din imaginea lui $p$ se scot din dreapta ultimele litere ale lui $p'$ folosind puterea a patra. După potrivirea pe 18 coordonate se compară cele 34 de coordonate.

[Numărătoarea](Pairs.expected) dă zero alternative prin 29. Din cele 60 de segmente de lungime 30, unul singur admite o scriere diferită. Are [exact o alternativă](Pairs.rows), tot de lungime 30. Este segmentul de la poziția 25, cu indexare de la zero, iar cele două scrieri sunt $\sigma(L)$ și $\sigma(R_0)$. Pentru $Q$ se obține rezultatul corespunzător prin schimbarea literelor. Așadar, pe acest cuvânt, ecuația lui Șlepkin este unica posibilitate de înlocuire locală netrivială care nu mărește lungimea și folosește un segment de cel mult 30 de litere. Afirmația nu clasifică perechile din întreaga bilă de rază 30.
