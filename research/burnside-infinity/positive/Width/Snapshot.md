# Verificarea datelor pentru limita de 2689

Din acest director, cu Node.js 20 sau mai nou, rulează `bash replay.sh`. Rezultatul așteptat se găsește în [Replay.expected](Replay.expected). Nu este nevoie de conexiune la internet. Cu `bash replay.sh /cale/absoluta/spre/math-lean` se folosesc aceleași fișiere dintr-un checkout local.

Scriptul citește direct cele patru fișiere din [research la revizia 626fc4e](https://github.com/agalatan/math-lean/tree/626fc4e/research). [Central.mjs](../../../burnside-joint/code/Central.mjs) citește [HWW.json](../../../burnside-collision/checks/HWW.json) și [tails.json](../../../burnside-5/code/membership/original/tails.json). [check.mjs](../../../burnside-widths/checks/engel-lie/lie/check.mjs) construiește matricele pe care le folosește [Dimensions.mjs](Dimensions.mjs). Scriptul de reproducere le concatenează în același modul JavaScript.

Calculele verifică rangurile care intră în [demonstrația limitei uniforme](Width.md). Ipoteza despre prezentarea Havas–Wall–Wamsley a celui mai mare cât finit și pașii teoretici sunt precizați acolo. [Rezultatul pentru dicționare fixe](Thin.md) folosește separat o ipoteză despre câtul nilpotent al unei alte prezentări. Acest pachet nu verifică acea ipoteză.
