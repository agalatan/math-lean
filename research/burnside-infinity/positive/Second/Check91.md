# Verificarea independentă a grupului de ordin \(5^{91}\)

Se rulează din directorul în care se găsesc datele, ajustând calea la fișierul C++ după caz.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror Check91.cpp -o check91
./check91 run0/group2.txt level2 cols
```

Programul citește direct tabela, fără să folosească generatorul turnului. Argumentul final este opțional și verifică schimbarea de bază pentru căutarea în 33 de dimensiuni. Acesta este un certificat verificat în C++ cu justificarea matematică de mai jos. Nu este o formalizare Lean.

## De ce tabela definește un grup

Scriem \(i\) pentru litera \(g_i\). Linia \(i,j,n,t_1,\ldots,t_n\) dă cuvântul \(t_{ij}\). Pentru perechi omise, acesta este vid. Regulile sunt
\[
ji\longrightarrow ij t_{ij}\quad(i<j),\qquad i^5\longrightarrow t_{ii}.
\]
Toate literele din \(t_{ij}\) sunt strict mai mari decât \(j\).

**Terminare.** Demonstrăm prin inducție descendentă după indicele minim permis \(i\) că pe alfabetul \(i,\ldots,91\) orice succesiune de reguli se termină, chiar dacă permitem și ștergerea ultimei litere a cuvântului. Cazul alfabetului vid e imediat. Într-o presupusă succesiune infinită, numărul de litere \(i\) nu crește și în cele din urmă se stabilizează. Scriem de atunci cuvântul ca \(W_0 i W_1 i\cdots i W_m\), cu litere strict mai mari în fiecare bloc. În \(W_0\) pot avea loc numai reguli interne sau ștergerea ultimei litere, inclusiv atunci când o literă trece peste primul \(i\). Prin inducție, blocul se stabilizează. Din acel moment \(W_1\) nu mai primește litere din stânga și se stabilizează prin același argument. Repetăm până la ultimul bloc. Contradicție.

**Confluență.** Pentru două aplicații distincte cu suport disjunct putem aplica apoi fiecare regulă pe celălalt suport. Pentru suporturi suprapuse, programul reduce separat cele două rezultate ale primei alegeri. Verifică toate cele 130 039 de cazuri.

| Cuvânt | Condiție | Cazuri |
| --- | --- | ---: |
| \(i^{5+\ell}\) | \(1\le\ell\le4\) | 364 |
| \(ji^5\) și \(j^5i\) | \(i<j\) | 8 190 |
| \(kji\) | \(i<j<k\) | 121 485 |

Acestea epuizează suprapunerile deoarece cele două tipuri de părți stângi sunt un bloc de cinci litere egale și o pereche strict descrescătoare. Nu există includeri proprii.

Pentru această verificare, `directed` folosește exclusiv reguli orientate. Introduce câte o literă în stânga unui sufix normal. Litera trece peste toate literele mai mici cu coadă vidă până la prima \(j\) cu coadă nevidă. Aplică atunci \(ijW\to ji t_{ji}W\) pentru \(j<i\). Fixează \(j\), reduce \(t_{ji}W\) și apoi introduce \(i\) la stânga rezultatului. Numărul de litere \(j\) nu se schimbă în această parte, deoarece toate literele introduse sunt mai mari. Dacă trece peste toate literele mai mici, incrementează exponentul lui \(i\) și reduce eventuala putere a cincea. Prin urmare fiecare egalitate între formele obținute dă efectiv o continuare comună a celor două reduceri.

Confluența locală împreună cu terminarea dau confluența prin lema lui Newman. Fiecare clasă a monoidului prezentat are exact o formă normală \(1^{e_1}\cdots91^{e_{91}}\) cu \(0\le e_i<5\). Toți generatorii sunt inversabili prin inducție descendentă, fiindcă a cincea putere este produs de generatori deja inversabili. Un element cu putere inversabilă are invers la stânga și la dreapta. Obținem deci un grup de ordin \(5^{91}\). Pentru fiecare \(k\ge3\), o coadă se termină într-o singură apariție a lui \(k\), iar toate celelalte litere ale relației sunt mai mici. Astfel, prin inducție ascendentă, \(1,2\) generează grupul.

## Evaluarea cuvintelor și conjugarea

Subgrupul \(T\) generat de indicii 35–91 este abelian. Cei de la 68 în sus sunt centrali de ordin cinci. Singurele puteri a cincea netriviale din tabelă pentru generatorii lui \(T\) sunt \(g_{35}^5=g_{68}\) și \(g_{36}^5=g_{70}\). Folosim deci două coordonate modulo 25, \(e_{35}+5e_{68}\) și \(e_{36}+5e_{70}\), și alte 53 modulo 5. Toate aceste proprietăți sunt verificate la citirea tabelei.

Pentru \(v\in T\) și \(i=1,2\), în notație aditivă pe \(T\),
\[
 g_i^{-1}v g_i=v+\delta_i(v),\qquad
 \delta_i(v)=\sum_{j=35}^{67} e_j(v)t_{ij}.
\]
Corecțiile sunt centrale și dispar pe subgrupul generat de indicii 68–91. Astfel \(T\) este normal, iar mulțimea tuturor conjugatelor lui \(v\) este exact \(v+\mathrm{span}_{\mathbb F_5}\{\delta_1(v),\delta_2(v)\}\). Într-adevăr, acțiunile succesive adună corecțiile, iar toate combinațiile sunt realizate prin puteri ale lui \(1,2\).

Pentru cuvintele lungi, `eval` folosește o stivă. Mută noua literă \(i\) la stânga literelor \(j>i\) din prefixul normal, înlocuind fiecare asemenea \(j\) în sufix cu \(j t_{ij}\). Pune pe stivă numai porțiunea afectată și eventuala coadă a puterii a cincea. Componentele din \(T\) se adună direct, cu corecțiile de mai sus dacă \(i=1,2\). Când se repune pe stivă litera 2, vechiul sufix necentral din \(T\) se repune și el la dreapta ei. În rest acest sufix comută cu toate literele repuse. Codul verifică acordul între cei doi algoritmi pe ambele ramuri ale fiecărei suprapuneri și pe cuvintele binare până la lungime 5.

Cu \(a=g_1,b=g_2\), cuvintele sunt

```text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
```

Formele normale au același prefix \(P\) până la indicele 34 inclusiv. Dacă \(U=Pu, V=Pv\), atunci \(UV^{-1}=P(uv^{-1})P^{-1}\). Pentru produse de conjugate arbitrare putem lucra deci cu diferența \(u-v\), conjugând simultan toți factorii.

Programul generează toate cele 1 022 de cuvinte binare nevide de lungime cel mult 9. Păstrează cuvintele strict mai mici lexicografic decât fiecare rotație netrivială. Găsește respectiv 2, 1, 2, 3, 6, 9, 18, 30, 56. Orice bază pozitivă de lungime cel mult 9 este o rotație a unei puteri a unui astfel de cuvânt. Rotația dă o conjugare, iar multiplicitatea se păstrează. Pentru toate cele 127 de cazuri programul verifică \(w^5\in T\) și compară cu `level2` cele 57 de coordonate, inclusiv cele pentru \(u,v\).

Dacă se dă și `cols`, pentru fiecare \(w\) alipim coordonatele 35–67 ale lui \(w^5\) cu cele 33 de cifre din `cols`. Fiecare jumătate a matricei are rang 33 peste \(\mathbb F_5\). Matricea întreagă are tot rang 33 chiar și după adăugarea liniei formate din primele 33 de coordonate ale lui \(u-v\) și ținta `243204443430114400424103312314433`. Spațiul liniilor este deci graficul unei transformări inversabile între cele două sisteme de coordonate. Astfel toate ecuațiile de sumă și ținta se transportă exact.

Acest test certifică grupul auxiliar și datele pentru căutarea de factorizări. Grupul auxiliar are elemente de ordin 25. Nu este un model al identității de exponent cinci. O obstrucție pentru un număr limitat de factori cu baze pozitive scurte nu decide infinitatea lui \(B(2,5)\).
