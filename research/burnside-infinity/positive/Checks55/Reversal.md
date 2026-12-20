# Ce informație se pierde la schimbarea generatorilor

Fie $P$ primul dintre cele două cuvinte de [lungime 60](Through60.md). După o rotație de o literă el se citește în blocuri de câte două litere, fiecare bloc fiind $ab$ sau $ba$. Astfel, pentru $v=ab$ și $w=ba$, relația $P=1$ devine $p(v,w)=1$, unde $p$ este cuvântul de 30 de litere

~~~text
vvvwvwvvvwvwwvvwwvwwwvwwvvwwvw
~~~

Condiția $P=1$ în grupul Burnside liber implică o lege pe perechile conjugate. Într-adevăr $ba=b(ab)b^{-1}$ și se poate recupera $a$ din $ab$ și $b$. În particular, pe o pereche conjugată avem și toate consecințele date de schimbarea celor două valori și ridicarea lor la aceeași putere $j\in\{1,2,3,4\}$.

Ar fi util dacă aceste opt relații pe perechea fixată ar forța direct relația de inversare din [SecondFortyTwo.lean](https://github.com/agalatan/math-lean/blob/626fc4e/research/burnside-5/Burnside5/Core/SecondFortyTwo.lean). Pentru $[s,t]=s^{-1}t^{-1}st$ scriem

$$d=[s,t],\qquad E(s,t)=(s d s s d d)(d d s s d s)^{-1}.$$

În argumentul pentru o pereche conjugată $(v,w)$ se folosesc $s=vw$ și $t=v$.

**Obstacol.** Există un grup finit $Q$ de exponent 5 și ordin $5^{21}$, generat de $x,y$, în care toate cele opt relații pe $x,y$ sunt adevărate, dar $E(s,t)\ne1$ pentru orice pereche care generează $Q$. Deci folosirea celor opt relații pe doi generatori independenți, împreună cu legea de exponent 5, nu poate da acest pas al demonstrației. Generatorii exemplului sunt independenți în abelianizare. Exemplul nu infirmă relația la perechea $ab,ba$ și nu produce un cât infinit.

## Construcția și verificarea

Calculul este extern lui Lean și folosește identificarea HWW a grupului restricționat $R$ de rang 2 și exponent 5. Folosim literele $x,y$ și pentru generatorii lui $R$.

1. [Weights.py](Weights.py) recuperează ponderile din regulile în care un comutator definește direct un generator. Verifică și că toate celelalte comutări respectă suma ponderilor. De aceea $\gamma_i(R)$ este exact subgrupul pe literele de pondere cel puțin $i$. O incluziune rezultă din aceste reguli, cealaltă din expresiile ca iterări de comutatori. În particular, $\gamma_7$ este elementar abelian, pe coordonatele 15–34, iar $\gamma_{10}$ ocupă coordonatele 29–34.
2. Fie $N$ închiderea normală a lui $p(x,y)$ în $R$. [RevCheck.cpp](RevCheck.cpp) verifică $p(x,y)\in\gamma_7$. În acest strat închiderea normală este spațiul liniar generat de vectorul inițial și închis la conjugare cu $x,y$. Stabilitatea la conjugarea inversă urmează din ordinul cinci. Rezultă dimensiunea 13. Celelalte șapte relații nu cresc dimensiunea, iar adăugarea lui $\gamma_{10}$ nu o crește nici ea. Punem $Q=R/N$.
3. Orice pereche generatoare din $Q$ are în abelianizare o matrice inversabilă. Sunt 480 de posibilități. Folosim reprezentanții $s_0=x^a y^b$ și $t_0=x^c y^d$. Prin conjugare simultană eliminăm orice corecții de ordinul doi. Într-adevăr, modulo $\gamma_3$, comutatorul pe abelianizare este forma determinant cu valori în $\langle g_3\rangle$. Pentru două rânduri independente, aplicația care evaluează această formă pe ambele rânduri este bijectivă. Conjugarea simultană păstrează apartenența lui $E$ la $N$.
4. Este suficient să tratăm corecțiile rămase în $\gamma_3/\gamma_4$, pe generatorii 4 și 5. Mai precis, $E(x,y)$ se află în $\gamma_7(R)$ prin colectare. Orice substituție a lui $x,y$ în $R$ se extinde la un endomorfism, prin proprietatea universală a grupului restricționat. Putem deci calcula $E(s,t)$ substituind în expresia colectată a lui $E(x,y)$ ca produs de comutatori de ponderi cel puțin 7.
5. Într-un comutator de pondere $k$, schimbarea unui argument printr-un factor de pondere 3 modifică rezultatul în $\gamma_{k+2}$. Modulo $\gamma_{k+3}$ modificarea este suma termenilor cu o singură inserție a corecției. Aceasta rezultă prin inducție pe arborele comutatorului, din identitățile de produs pentru comutatori și $[\gamma_i,\gamma_j]\subseteq\gamma_{i+j}$. O conjugare suplimentară crește ponderea cu cel puțin unu. Două corecții cresc ponderea cu cel puțin patru. Astfel modulo $\gamma_{10}$ contează doar inserțiile simple în termenii de pondere 7. Dependența de cele patru coordonate de corecție este liniară.
6. Pentru fiecare pereche de bază programul colectează $E(s_0,t_0)$. Doar 80 de matrice trec testul modulo $N\gamma_8$. Pentru fiecare se calculează separat cele patru diferențe, înlocuind câte un argument cu produsul său cu generatorul 4 sau 5. Toate diferențele sunt în $\gamma_9$. În niciun caz vectorul de bază nu aparține sumei dintre $N$ și spațiul acestor diferențe. Cum $\gamma_{10}\subseteq N$, testul acoperă toate ridicările. Vezi [jurnalul](RevCheck.expected).

Verificarea se reproduce prin `python3 -B Weights.py`, apoi `c++ -O3 -std=c++17 RevCheck.cpp -o rev` și `./rev`. Se folosesc aserțiunile C++ și Python. Nicio ipoteză despre infinitatea lui $B$ nu intervine în calcul.
