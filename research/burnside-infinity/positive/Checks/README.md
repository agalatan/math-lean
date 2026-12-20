# Cum se verifică datele

Toate lungimile sunt pozitive, în alfabetul format din a și b. Cuvântul vid este permis.

Cu Python 3.9+ și un compilator C++17 rulează `bash replay.sh`. Verificarea citește lista de scurtări deja calculată, reconstruiește numărătorile printr-un automat și verifică cele două inegalități de ponderare. Ea reface de la zero și calculul pentru cuvântul de 34 de litere. Rezultatul se află în [quick.expected](quick.expected).

## Cuvântul fix

[Fiber.cpp](Fiber.cpp) împarte fiecare candidat în două jumătăți. Pentru ținta t, egalitatea t = pq este echivalentă cu p = t q⁻¹. Sunt generate toate prefixele p și toate sufixele q de lungimile respective, inclusiv cele vide. În fiecare caz se caută toate lungimile până la cea a țintei, congruente cu aceasta modulo 5. Restricția rezultă din omomorfismul care trimite ambii generatori în 1 din grupul aditiv de ordin 5.

Mai întâi se compară imaginile în primele 18 coordonate. Orice coincidență în index este verificată pe toate cele 34 de coordonate. [fiber.py](fiber.py) clasifică mulțimea tuturor rezultatelor și verifică numărul lor, inclusiv cele 31 de inserții distincte. [Fiber.expected](Fiber.expected) păstrează răspunsul complet.

## Toate lungimile până la 27

Pentru a reface și căutarea exhaustivă a scurtărilor, folosește `FULL=1 bash replay.sh`. [Distances.cpp](Distances.cpp) generează doar candidații al căror prefix și sufix cu câte o literă mai puțin sunt minimi. Orice factor care se poate scurta permite scurtarea cuvântului întreg. Pentru fiecare lungime k e suficientă compararea cu scrierile minime de lungimi k−5, k−10 etc. O scriere mai scurtă, dacă există, poate fi aleasă minimă. Inducția dă exact cuvintele minime și toate tiparele minimale care se scurtează. [radius.csv](radius.csv) conține totalurile, iar [cut.txt](cut.txt) dă câte o scurtare pentru fiecare tipar. Când sunt mai multe ținte posibile, ordinea de sortare a bibliotecii C++ poate influența alegerea lor.

Ambele programe folosesc tabela Havas–Wall–Wamsley din [HWW.hpp](HWW.hpp), cu sursa și amprenta în antet. S-a folosit relația de colectare xⱼxᵢ = xᵢxⱼ[xⱼ,xᵢ] pentru j > i. Modulo generatorii 19–34, subgrupul generat de 6–18 este abelian. Acest fapt permite împărțirea părții finale în trei blocuri conjugate separat la înmulțirea cu un generator. În calculul cu toate cele 34 de coordonate, comutatorii din subgrupul generat de 6–34 se află în 19–34 și comută cu acel subgrup. Verificarea depinde de faptul că tabela prezintă câtul finit de exponent 5 cu forme normale unice. Acest fapt nu este demonstrat de scripturi.

## De la câtul finit la grupul liber Burnside

Orice cuvânt minim în cât rămâne minim în grup. Pentru sensul opus, [replay.py](replay.py) verifică în grupul de exponent 5 fiecare egalitate din listă. Se formează produsul cu inversul țintei, se reduc perechile inverse, se înlocuiesc trei copii identice cu două inverse și se fac permutări ciclice. Dacă o bucată este prefixul unei puteri a cincea, o putem înlocui cu inversul complementului. Pentru 78 de cazuri rămase, [traces.json](traces.json) conține șase trasee după normalizare.

În [rules.py](rules.py) cifrele 1–4 sunt puterile nenule ale unor generatori alternanți. Normalizarea poate face rotații, inversarea ordinii literelor, schimbul generatorilor și înmulțirea independentă a exponenților acestora cu unități modulo 5. Inversarea ordinii este un antiautomorfism. Pentru un pas S, un generator x se înlocuiește cu (x yᵐ)ᵏ, celălalt rămâne fix. Substituția este inversabilă deoarece k este o unitate modulo 5. Pasul P folosește înlocuirea prin complementul invers dintr-o putere a cincea. Toate aceste operații păstrează în ambele sensuri testul de trivialitate. Pentru refacerea căutării traseelor se pot rula într-o copie de lucru `python3 -B compress.py` și `python3 -B solve.py`, urmate de `python3 -B replay.py`.

## Controlul calculelor locale

[Local/front.cpp](Local/front.cpp) schimbă plafonul la fiecare rând. [Local/common.cpp](Local/common.cpp) fixează plafonul la 25. Cele două calcule au semnificații diferite, iar coloana minimal din primul folosește testul de la plafonul precedent pentru factorii proprii. Niciuna dintre ele nu înlocuiește calculul de distanțe prin HWW. Cu `LOCAL25=1 bash replay.sh` se refac ambele fișiere CSV, cu un consum de câțiva GB de memorie. Testul scurt reproduce prin alt algoritm primele 15 rânduri din full.csv.

Separat, în Local se poate rula `c++ -O3 -std=c++17 probe.cpp -o probe && ./probe 8`. În această variantă fără relații suplimentare, la pasul 8 apar 328 de identificări între clase începute anterior, deși contorul forced este zero. Acesta numără doar cazul în care întregul drum înainte era deja definit. Două drumuri citite de la capete pot ajunge la o identificare care se propagă mai departe. Observația privește interpretarea contorului și nu invalidează acțiunile finite verificate.
