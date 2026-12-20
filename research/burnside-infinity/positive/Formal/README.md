# Verificări Lean 4.36

Din acest director, rulează `python3 ../verify_lean.py --all`. Compilarea se face într-un director temporar. Testul integral al matricilor din Power.lean poate dura câteva minute.

* [Sixty.lean](Sixty.lean) demonstrează direct echivalența celor două cuvinte rămase cu primul test al lui Șlepkin, prin rotații și completarea la o putere a cincea.
* [Ball60.lean](Ball60.lean) demonstrează că nu există excepții până la 59 și că absența lor până la 60 echivalează cu legea din primul rând. Ipotezele `scan` și `secondHit` descriu partea de enumerare externă. [ShortIdentity.lean](ShortIdentity.lean) folosește același principiu pentru inversele scurte.
* [Thin.lean](Thin.lean) definește literal perechea U,V, sufixul de 41 și cuvântul de 75. Demonstrează `single_equiv` fără a importa teorema pentru pereche. Se compune matematic cu [Positive34.lean](../Lean/Positive34.lean), unde sunt aceleași definiții ale celor două cuvinte și ale evaluării. Cele două fișiere sunt unități separate, cu nume de definiții comune. Rezultatele din Thin, Sixty, Ball60 și ShortIdentity nu depind de calcule native.
* [Power.lean](Power.lean) verifică în dimensiune 103 toate puterile a cincea din lista de 127 de rădăcini. [Roots.lean](Roots.lean) calculează semnătura exactă a perechii. [Mark.lean](Mark.lean) verifică aditivitatea și injectivitatea marcajelor. [Group.lean](Group.lean) trece la grupul liber obișnuit. [Kernel.lean](Kernel.lean) construiește subgrupul normal urmărit prin marcaje.
* [Four.lean](Four.lean) demonstrează `Six.separate` pentru orice subgrup aditiv al celor șase coordonate care nu conține ținta. Relațiile impuse sunt toate puterile din listă al căror marcaj aparține subgrupului. `Six.four` specializează la orice trei dintre cele zece direcții. [Rezumatul axiomelor](../Axioms.md) arată verificările prin `native_decide`, care se bazează pe compilatorul Lean.

Rotația unei rădăcini schimbă doar conjugatorul, iar puterea a cincea a unei puteri este o putere a relației primitive. De aceea lista primitivă este suficientă. Faptul că această listă acoperă toate cuvintele pozitive de lungime cel mult 9 se poate verifica separat prin [scriptul de control](Catalogue.py). Formalizarea vorbește direct despre lista explicită. Nu atribuie calculele HWW sau limita de 21 lui Lean.

## Legătura completă cu infinitatea

[Single.lean](Single.lean) importă direct Positive34 și verifică `single_pair` și `single_infinite`. [Rezumatul axiomelor](../Axioms.md) arată cele trei verificări native moștenite din teoremele proiectului. Comanda implicită `python3 ../verify_lean.py` include Single. Thin și Single se verifică separat, fără a le importa împreună.

[Orbit60.lean](Orbit60.lean) demonstrează `exact_failures` pentru fiecare cuvânt separat. Sub ipotezele externe ale enumerării, un cuvânt pozitiv de cel mult 60 de litere dă identitatea în cât și nu este lege în grupul testat exact dacă prima ecuație e falsă ca lege și cuvântul aparține listei celor 120 de rotații. Lungimea listei, lipsa duplicatelor și alfabetul sunt verificate prin `native_decide`. Pentru grupul liber Burnside, a fi lege înseamnă exact a fi 1 la perechea liberă, prin proprietatea universală.
