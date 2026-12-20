# O condiție locală pentru infinitatea lui B(2,5)

Se caută două permutări $p,q$ ale unei mulțimi infinite $X$, care acționează tranzitiv împreună și păstrează o colorare $C$ a tuturor tuplurilor ordonate de cinci puncte, inclusiv cele cu repetiții. Singura regulă asupra culorilor este

$$C(a,b,c,d,e)=C(b,c,d,e,f)\quad\Longrightarrow\quad f=a.$$

**Echivalență.** Orice permutare $g$ care păstrează culorile satisface $g^5=1$. Se aplică regula celor șase puncte consecutive $x,gx,\ldots,g^5x$. Astfel grupul generat de $p,q$ este un cât al lui $B(2,5)$ și este infinit prin tranzitivitate. Reciproc, pe grupul Burnside însuși, se colorează prin $(a^{-1}b,b^{-1}c,c^{-1}d,d^{-1}e)$. Egalitatea culorilor obligă cele cinci diferențe să fie egale, de unde $f=a$. Se iau translațiile la stânga cu cei doi generatori. [OrbitColor.lean](OrbitColor.lean)

Mai general, pentru orice grup de permutări $H$ de exponent 5 se poate folosi drept culoare orbita tuplului sub $H$. [OrbitNecessity.lean](OrbitNecessity.lean)

## Trei obstacole

**Patru poziții nu ajung în general.** Pe $\mathbb F_5^2$ considerăm grupul $H$ al tuturor permutărilor $(i,j)\mapsto(i+c,j+p(i))$ cu $\sum_i p(i)=0$. Grupul are ordin $5^5$. Este generat de translația $S$ cu $(1,0)$ și schimbarea verticală $p=\delta_0-\delta_1$. Într-adevăr, conjugatele prin $S$ dau diferențele consecutive, care generează toate funcțiile cu sumă zero. Orice element are puterea a cincea trivială, deoarece pentru $c\ne0$ o orbită vizitează toate cele cinci coloane.

Considerăm însă schimbarea verticală $L$ dată de $p=\delta_0$. Pe orice tuplu de patru puncte există o coloană $k$ nefolosită. Înlocuind $\delta_0$ cu $\delta_0-\delta_k$ obținem un element al lui $H$ care coincide cu $L$ pe tuplu. Așadar $L$ păstrează toate relațiile de aritate cel mult patru invariante prin $H$, chiar simultan. Dar $(SL)^5$ translatează vertical cu 1. [Sharp.lean](Sharp.lean) demonstrează proprietatea de exponent, imitația pe patru puncte și eșecul puterii a cincea. Ordinul și generarea de mai sus sunt argumente pe hârtie.

**Extensia liberă a automorfismelor parțiale eșuează.** Pe $\mathbb F_5$ folosim culoarea $(b-a,c-b,d-c,e-d,[a=0\land e=4])$. Primii patru termeni garantează regula. Translația cu 1 restrânsă la $0,1,2,3$ păstrează culorile tuturor tuplurilor din domeniu. Ultimul bit este mereu zero, întrucât lipsește 4 în domeniu și 0 în imagine. Orice extensie la un automorfism ar trebui să trimită 4 în 0, dar culorile lui $(0,1,2,3,4)$ și $(1,2,3,4,0)$ diferă. Nici adăugarea de puncte sau culori noi nu poate rezolva acest conflict. [Extension.lean](Extension.lean)

**O paletă finită nu ajunge.** Pe orice submulțime ordonată, celor patru puncte strict crescătoare le asociem mulțimea culorilor obținute prin adăugarea unui al cincilea punct mai mare. Două ferestre consecutive de patru puncte într-un șir strict crescător au culori diferite. Altfel culoarea primelor cinci s-ar repeta la fereastra următoare, chiar dacă punctul final este strict mai mare decât primul. Repetând construcția până la un singur punct obținem o injecție în mulțimea părților iterată de patru ori asupra paletei. Pentru $k$ culori rezultă $|X|\le 2^{2^{2^{2^k}}}$. [FiniteColors.lean](FiniteColors.lean)

Rămâne deschisă construcția unei colorări infinite cu doi automorfiști tranzitivi împreună. Obstacolul privind extensia privește clasa tuturor colorărilor care respectă regula. O subclasă cu reguli suplimentare de compatibilitate ar putea evita exemplul.
