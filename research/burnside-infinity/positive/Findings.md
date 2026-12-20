# Cuvinte pozitive pentru B(2,5)

**Încă nu am decis dacă grupul este infinit.** Am identificat prima lungime la care toate cazurile rămase coincid cu o singură ecuație din articolul lui Șlepkin și un cuvânt de 75 de litere care decide problema în ambele sensuri.

Notăm cu $B$ grupul Burnside liber obișnuit, cu $R$ câtul restricționat Havas–Wall–Wamsley și cu $\pi:B\to R$ proiecția. O excepție este un cuvânt **pozitiv** $w$ în alfabetul $a,b$ cu $\pi(w)=1$ și $w\ne1$ în $B$. Existența unei excepții implică infinitatea lui $B$, fiindcă, dacă $B$ este finit, proiecția este un izomorfism.

## 1. La 60 de litere rămâne exact primul test al lui Șlepkin

Toate cuvintele pozitive de lungime sub 60 triviale în $R$ sunt triviale și în $B$. La 60 de litere există fie zero, fie exact 120 de excepții. Sunt 120 dacă și numai dacă următoarele două cuvinte au valori diferite în $B$.

~~~text
L = abbabaababbaabababbaababbabaab
R₀ = bababaabbaabbababaabbaabbababa
~~~

Explicația ține de o completare comună foarte scurtă. Pentru

~~~text
T = abbaabbababaabbaabbababaabbaab
~~~

avem literal $R_0T=(\mathtt{bababaabbaab})^5$. Din toate cuvintele examinate la 60, singurele rămase fără o reducere certificată sunt rotațiile lui $LT$ și ale variantei cu literele schimbate. Așadar o singură inegalitate ar dovedi infinitatea. O egalitate ar rezolva toate cazurile pozitive față de identitate până la 60 inclusiv.

[Argumentul și enumerarea](Checks55/Through60.md) folosesc tabela HWW, scurtări verificate în grupul de exponent 5 și un calcul exhaustiv al celor două jumătăți de cuvânt. [Identificarea în Lean](Formal/Sixty.lean) este necondiționată pentru grupuri de exponent 5. [Inducția în Lean](Formal/Ball60.lean) ia rezultatul enumerării ca ipoteză explicită. Aceste calcule privesc egalitatea cu identitatea. Nu afirmă că orice două cuvinte pozitive scurte cu aceeași imagine sunt egale în $B$.

## 2. Un singur cuvânt care decide problema

~~~text
Z = bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab
~~~

$$B(2,5)\text{ infinit }\quad\Longleftrightarrow\quad Z\ne1\text{ în } B(2,5).$$

Folosim perechea din [etapa anterioară](Etapa8.md).

~~~text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
t = aaabbbabababbbaaabbbabababbbbaabbbbababab
~~~

Produsul $Vt$ se reduce prin 11 rotații și ștergeri literale de puteri a cincea. Prin urmare $Z=Ut=UV^{-1}$ în $B$. [Verificarea Lean a acestei echivalențe](Formal/Thin.lean) se combină cu [teorema Lean pentru pereche](Lean/Positive34.lean). [Calculul în R](Checks55/Suffix.expected) arată că $t$ este unicul cuvânt pozitiv de cel mult 41 de litere reprezentând inversa lui $V$. Acest fapt certifică lungimea minimă pentru metoda cu sufix comun aplicată acestei perechi.

Dacă $B$ este infinit, lungimea minimă a unei excepții pozitive aparține deci mulțimii

$$\{60,65,70,75\}.$$

Limita de jos vine din enumerare, cea de sus din $Z$, iar divizibilitatea cu 5 din abelianizare. Încă trebuie demonstrat că unul dintre aceste cuvinte nu este 1 în $B$, sau găsită o demonstrație a egalității $Z=1$.

## 3. Ce exclude testul cu puteri a cincea

Aici ținta este $UV^{-1}$ în **grupul liber obișnuit**. În acel grup $Z$ și $UV^{-1}$ sunt cuvinte diferite. Limitele de mai jos nu se transferă automat de la unul la celălalt.

| Rădăcini permise pentru factorii conjugați $h r^{\pm5} h^{-1}$ | Concluzie verificată |
|---|---|
| Pozitive, lungime cel mult 8 | Nu există nicio descompunere. |
| Pozitive, lungime cel mult 9 | Orice descompunere are cel puțin 21 de factori și folosește cel puțin patru dintre zece direcții. |
| Orice lungime, inclusiv cu inverse | Limita verificată separat este de cel puțin 12 factori. |

[Patru direcții](Checks55/Four.md) și [verificarea Lean](Formal/Four.lean) dau condiția de suport. [Calculul central](Positive9/README.md) lasă un minim de 19, iar [al doilea calcul](Second/README.md) încorporează conjugatorii și exclude atât 19 cât și 20. Din 1.828 de alegeri, 32 satisfac ecuațiile în abelianizarea liberă, iar în toate cele 32 reziduul mărește rangul. [Rădăcinile arbitrare](Positive9/Arbitrary/README.md) sunt tratate separat. Aceste limite finite nu dovedesc inexistența unei descompuneri fără limite.

## 4. Unde se opresc reprezentările nilpotente

Impunem global în grup numai relațiile pozitive $r^5=1$ până la o lungime fixată a rădăcinii. Cu limita 8, cel mai mare cât nilpotent are ordinul $5^{40}$ și separă $U,V$. Cu limita 9, acesta este deja $R$ de ordin $5^{34}$. Nicio creștere a clasei de nilpotență nu poate remedia această pierdere. Pentru [toate cele 1.024 de selecții](Second/Subsets.csv) ale celor zece direcții, 638 permit separare nilpotentă. Alegerea tuturor direcțiilor este una dintre celelalte 386.

[Argumentul pentru câturile rezolubile finite](Finite9/README.md) dă limita inferioară $5^9\cdot 11^{125}$ pentru ordinul unei imagini rezolubile finite care respectă relațiile până la 9 și separă perechea. Nici existența unei asemenea imagini a prezentării trunchiate nu ar decide singură problema pentru exponentul 5 complet.

## Verificare

[Instrucțiunile Lean](Formal/README.md) delimitează calculele prin nucleu, cele prin `native_decide` și ipotezele externe. Pentru restul testelor, din directorul acestui fișier se pot rula separat

~~~sh
bash Checks55/Replay.sh
bash Second/Replay.sh
FULL=1 bash Second/Replay.sh
bash Positive9/Replay.sh
bash Positive9/Arbitrary/Replay.sh
bash Finite9/replay.sh
python3 -B Formal/Catalogue.py
~~~

Scripturile complete necesită Python 3, Node.js și un compilator C++17 cu suport pentru întregi pe 128 de biți. Ține aserțiunile activate. Pentru comenzi și dependențe vezi [ghidul](README.md).

**Două verificări suplimentare.** [Single.lean](Formal/Single.lean) verifică direct teorema `single_infinite` pornind de la rezultatul pentru pereche, cu [jurnalul axiomelor](Axioms.md). [Căutarea pe segmente](Checks55/Pairs.expected) arată că primul test al lui Șlepkin este unica rescriere alternativă în $R$ pe segmente circulare de cel mult 30 de litere ale candidatului de 60, până la permutarea literelor și rotire.

[Orbit60.lean](Formal/Orbit60.lean) verifică în Lean clasificarea exactă a excepțiilor sub ipotezele de enumerare. [Exemplul de ordin 5²¹](Checks55/Reversal.md) arată de ce cele opt relații obținute prin schimbul literelor și puteri simultane pe o singură pereche nu ajung pentru pasul de inversare din demonstrația cu 42 de litere.
