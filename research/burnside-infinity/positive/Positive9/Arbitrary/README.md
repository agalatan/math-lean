# UV⁻¹ necesită cel puțin 12 puteri a cincea cu rădăcini arbitrare

Acesta este un calcul separat de testul cu 19 factori. Permitem rădăcini de orice lungime cu litere pozitive și negative și orice conjugări. Dacă există o descompunere în grupul liber, sunt necesari cel puțin 12 factori, dintre care cel puțin 11 au vectorul sumelor de exponenți nenul modulo 5. Argument matematic cu verificări exacte în Python, Node.js și C++17, fără formalizare Lean. Rulează `bash Replay.sh` pe o mașină little-endian. Fișierele intermediare se generează temporar.

## Primul test

Lucrăm modulo 5 cu serii Magnus necomutative trunchiate la gradul 12. Pentru un element $1+u$ cu $u$ de ordin cel puțin 5 luăm $L(1+u)=u-u^2/2$. Pentru puterea a cincea a rădăcinii $r$ aceasta dă coloana $(r-1)^5-(r-1)^{10}/2$. La produse, pe lângă suma coloanelor apar jumătățile comutatorilor algebrici dintre perechi. Toate produsele de trei termeni neconstanți dispar. Un asemenea comutator este diferența dintre două coloane, întrucât conjugarea unei puteri a cincea cu altă putere a cincea adaugă exact comutatorul, cu semnul potrivit. Rădăcina conjugată își păstrează coeficienții până la gradul 5 inclusiv.

Pe fiecare dreaptă neverticală folosim $g=ab^i$ cu $i=0,\ldots,4$, pe verticală $g=b$. Numim vizibile rădăcinile cu vector liniar nenul. O rădăcină cu vectorul $\lambda$ ori vectorul lui $g$ se normalizează ridicând-o la puterea inversului lui $\lambda$ modulo 5. Coloana originală este $\lambda$ ori coloana normalizată, deoarece $L$ este aditiv pe puteri. [Sample.mjs](Sample.mjs) verifică independența celor șase componente de grad 5 și faptul că $UV^{-1}$ coincide cu $b^5$ până la acest grad. Suma ponderilor pe fiecare dreaptă neverticală este deci zero, iar pe verticală este 1. Sunt necesare cel puțin două rădăcini pe fiecare dreaptă neverticală ocupată și cel puțin una pe verticală.

Pentru $K=a^{-1}b^{-1}ab$, luăm prefixele

$$g K^\alpha [K,a]^\beta [K,b]^\gamma,$$

unde $[x,y]=x^{-1}y^{-1}xy$. Putem continua cu puteri întregi ale comutatorilor simpli de greutate 4 până la 8 și ale lui $a^5,b^5$. Aceasta rezultă prin eliminarea vectorului liniar modulo 5, scoaterea puterilor multiple de 5 la dreapta și colectarea pe straturile seriei centrale inferioare. Exponenții lui $K,[K,a],[K,b]$ se pot reduce modulo 5 deoarece puterile lor a cincea încep în grade cel puțin 10 și nu afectează coloanele prin gradul 12. Dacă vectorul e zero, se începe cu $K$ după normalizarea coeficientului de grad 2. Un ordin inițial de cel puțin 3 dă coloana zero.

Se eșantionează un factor cu ordin minim $d$ la exponenți nenegativi $e$ simultan cu ceilalți factori variabili, impunând

$$\sum(d-m)e\le 12-5m,$$

unde $m=1$ în cazul vizibil și $m=2$ altfel. Într-un produs de cinci sau zece termeni fiecare inserție costă cel puțin $d-m$ peste ordinul minim. Dezvoltarea în coeficienți binomiali în exponenți permite interpolarea pe această mulțime închisă în jos. Produsele de coeficienți binomiali ai aceleiași variabile se scriu integral în baza binomială până la suma indicilor, numărând submulțimile după reuniune. Evaluarea pe indicii admiși este unitriunghiulară, deci eșantioanele acoperă toți exponenții întregi. Același argument se aplică diferențelor față de un prefix fix.

Reținem câte un coeficient pentru fiecare monom minim între rotațiile lui ciclice în gradele 5–12, în total 786. Proiecția liniară este suficientă pentru excludere. [Screen.cpp](Screen.cpp) exclude toate cele 15 alegeri de patru drepte, permițând arbitrar de multe coloane de vector zero. Așadar un produs cu cel mult 11 rădăcini vizibile ocupă cinci sau șase drepte.

## Momentele de grad mic

[Lower.py](Lower.py) folosește până la gradul 8 coordonate exponențiale pentru litere, cu $e^X,e^Y$ trunchiate la gradul 4 și inversele lor efective. Pentru o rădăcină normalizată cu termenul liniar $xX+yY$, logaritmul prin gradul 4 are forma

$$xX+yY+cC+dD+eE+f[X,D]+h[X,E]+j[Y,E],$$

unde $C=XY-YX$, $D=[X,C]$ și $E=[Y,C]$ cu paranteze algebrice. Aceasta rezultă din formula Baker–Campbell–Hausdorff până la gradul 4, unde numitorii sunt inversabili. Puterea a cincea a acestui logaritm dă exact contribuția până la gradul 8, deoarece este un polinom în seria rădăcinii minus 1 și termenii neliniari în aceasta, ridicați la a cincea, încep în gradul 10.

Prin gradul 8, în aceste coordonate se scade coloana verticală $Y^5$ calculând seria lui $UV^{-1}b^{-5}$. Nu s-a adăugat niciun factor în buget. În gradele 6–8, sistemele liniare pentru sumele ponderate de monoame în coeficienții logaritmului sunt neschimbate. Codul folosește toate permutările distincte ale factorilor din fiecare monom cu restul pozițiilor ocupate de termenul liniar. Proiecțiile afine pe fiecare moment sunt permise independent, lărgind căutarea.

[Plans.py](Plans.py) enumeră multiseturile de perechi $(c,\lambda)$ de mărime cel mult 4 pe fiecare dreaptă. Bugetul 11 și minimele pe celelalte drepte justifică plafonul. Impunem sumele ponderate pentru $1,c,c^2,c^3$. La șase drepte trebuie să fie exact 11 factori dacă totalul este cel mult 11. Atunci folosim și $\sum \lambda c=2$, obținut din coeficientul lui $XY$ în dezvoltarea integrală a țintei împărțit la 5, apoi redus modulo 5. Într-adevăr, prin gradul 2, împărțirea părții neconstante a unei puteri a cincea la 5 dă logaritmul modulo 5 și produsele devin sume. O rădăcină invizibilă ar putea modifica această sumă, motiv pentru care nu se aplică filtrul pe cinci drepte.

Prin gradul 12 se scad coloanele ponderate ale prefixelor $gK^\alpha$ cu $\alpha=c-xy/2$. Se admit toate diferențele cu același prefix. Pentru 9 sau 10 factori vizibili se permit și toate coloanele invizibile. Nu trece niciuna din cele 10 și respectiv 50 de configurații. Pentru 11 factori nu mai avem loc de un factor invizibil. Dintre cele 420 configurații pe cinci drepte și 25 pe șase, rămân cinci pe cinci drepte.

## Ultimele cinci configurații

Fiecare are patru perechi și o triplă, cu toate etichetele $c$ distincte pe aceeași dreaptă. Se încearcă toate proiecțiile admise pentru momentele lui $d,e,cd,ce$. Pe fiecare pereche cei doi $d$ se deduc din sumele ponderate pentru $d$ și $cd$ printr-un sistem de două ecuații inversabil. Analog pentru $e$. [Refine.py](Refine.py) convertește coordonatele în prefixe de grup, pentru $x=1,y=i$ sau $x=0,y=1$,

$$\beta=xy/12+\alpha(x-1)/2-d,\qquad
\gamma=-xy^2/12+\alpha(y-1)/2-e.$$

Aici $x^2=x$ pentru cele două tipuri de vectori și $\log K=C-(D+E)/2$ prin gradul 3. Pe triplă păstrăm numai $\alpha$. Se obțin 125 de configurații și 435 de prefixe distincte. [Pairs.mjs](Pairs.mjs) și [Pairs.cpp](Pairs.cpp) scad coloanele prefixelor și încearcă toate diferențele păstrând prefixele alese, deci și corecțiile de comutator. Niciuna nu admite reziduul. Astfel cel mult 11 factori în total sunt imposibili.

Calcul adaptat după metoda de interpolare din `research/burnside-5/notes/PAIRWIDTH.md` și verificatorul anterior pentru cele 89 de cuvinte.
