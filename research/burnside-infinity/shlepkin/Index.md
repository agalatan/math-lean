# The 89 equations by printed identifier

[Catalogue and words](Shlepkin-89.csv) · [Width data](width/Results.csv) · [Proof of the bounds](width/Proof.md) · [Interpretation](README.md)

**All 89 original words require at least 13 fifth powers** by the
[six-pair exclusion](width/Pairs.md) together with the first stage.
The tables below show the first stage alone so the remaining 30 cases
can be identified for replay. The three sets below are disjoint.
Width is a **lower bound** on the
number of unrestricted fifth powers for the original signed word.
It need not be attained or carry over to the changed spelling.

| Set | First stage 12 | First stage 13 | Total |
|---|---:|---:|---:|
| Criterion | 3 | 27 | 30 |
| Row 1 class | 13 | 17 | 30 |
| Other | 14 | 15 | 29 |

Side counts letters in either original side. Changed counts signed letters
in the transformed relator. Class is the smallest printed identifier
in the bounded search component. A theorem link proves equivalence
with finiteness on the free generators. A dash records no such claim.

| ID | Side | Changed | Class | First stage | Lean criterion |
|---:|---:|---:|---:|---:|---|
| 1 | 30 | 44 | 1 | 12 | — |
| 2 | 30 | 44 | 1 | 12 | — |
| 22 | 32 | 49 | 1 | 13 | — |
| 23 | 32 | 49 | 1 | 13 | — |
| 25 | 32 | 49 | 25 | 13 | [`criterion25`](lean/Catalogue.lean#L65) |
| 26 | 32 | 49 | 25 | 13 | [`criterion26`](lean/Catalogue.lean#L79) |
| 27 | 32 | 54 | 27 | 13 | [`free_row27`](lean/Shlepkin.lean#L241) |
| 28 | 32 | 49 | 25 | 13 | [`criterion28`](lean/Catalogue.lean#L93) |
| 29 | 32 | 54 | 29 | 13 | — |
| 30 | 32 | 49 | 25 | 13 | [`criterion30`](lean/Catalogue.lean#L107) |
| 33 | 32 | 56 | 33 | 13 | [`criterion33`](lean/Catalogue.lean#L16) |
| 34 | 32 | 56 | 33 | 13 | [`criterion34`](lean/Catalogue.lean#L30) |
| 36 | 32 | 46 | 25 | 13 | [`criterion36`](lean/Catalogue.lean#L119) |
| 42 | 32 | 50 | 25 | 13 | [`criterion42`](lean/Catalogue.lean#L133) |
| 44 | 32 | 56 | 33 | 13 | [`criterion44`](lean/Catalogue.lean#L44) |
| 45 | 32 | 56 | 33 | 13 | [`criterion45`](lean/Catalogue.lean#L58) |
| 46 | 32 | 49 | 1 | 13 | — |
| 47 | 32 | 49 | 1 | 13 | — |
| 223 | 34 | 53 | 223 | 12 | — |
| 225 | 34 | 48 | 1 | 13 | — |
| 228 | 34 | 53 | 223 | 12 | — |
| 232 | 34 | 51 | 1 | 13 | — |
| 233 | 34 | 51 | 233 | 13 | — |
| 234 | 34 | 51 | 1 | 13 | — |
| 235 | 34 | 51 | 233 | 13 | — |
| 248 | 34 | 48 | 1 | 12 | — |
| 249 | 34 | 48 | 1 | 12 | — |
| 250 | 34 | 54 | 250 | 12 | — |
| 251 | 34 | 54 | 250 | 12 | — |
| 252 | 34 | 48 | 1 | 12 | — |
| 253 | 34 | 49 | 1 | 12 | — |
| 254 | 34 | 48 | 1 | 12 | — |
| 266 | 34 | 48 | 27 | 13 | [`free_row266`](lean/Shlepkin.lean#L245) |
| 274 | 34 | 51 | 1 | 13 | — |
| 276 | 34 | 51 | 1 | 13 | — |
| 278 | 34 | 52 | 278 | 13 | — |
| 279 | 34 | 52 | 278 | 13 | — |
| 284 | 34 | 53 | 223 | 12 | — |
| 295 | 34 | 53 | 223 | 12 | — |
| 296 | 34 | 48 | 1 | 13 | — |
| 297 | 34 | 50 | 297 | 13 | [`criterion297`](lean/Catalogue.lean#L240) |
| 1733 | 36 | 52 | 278 | 12 | — |
| 1734 | 36 | 52 | 278 | 12 | — |
| 1755 | 36 | 54 | 1 | 13 | — |
| 1757 | 36 | 53 | 25 | 13 | [`criterion1757`](lean/Catalogue.lean#L149) |
| 1758 | 36 | 51 | 1 | 12 | — |
| 1764 | 36 | 51 | 1 | 12 | — |
| 1780 | 36 | 54 | 1 | 13 | — |
| 1781 | 36 | 53 | 25 | 13 | [`criterion1781`](lean/Catalogue.lean#L165) |
| 1797 | 36 | 51 | 1 | 12 | — |
| 1798 | 36 | 58 | 1 | 12 | — |
| 1799 | 36 | 51 | 1 | 13 | — |
| 1801 | 36 | 51 | 1 | 13 | — |
| 1805 | 36 | 46 | 25 | 13 | [`criterion1805`](lean/Catalogue.lean#L177) |
| 1806 | 36 | 46 | 25 | 13 | [`criterion1806`](lean/Catalogue.lean#L189) |
| 1822 | 36 | 48 | 27 | 13 | [`free_row1822`](lean/Shlepkin.lean#L249) |
| 1823 | 36 | 48 | 27 | 13 | [`free_row1823`](lean/Shlepkin.lean#L253) |
| 1845 | 36 | 43 | 297 | 12 | [`criterion1845`](lean/Catalogue.lean#L252) |
| 1846 | 36 | 55 | 1846 | 13 | [`criterion1846`](lean/Catalogue.lean#L271) |
| 1850 | 36 | 55 | 1846 | 13 | [`criterion1850`](lean/Catalogue.lean#L287) |
| 1853 | 36 | 53 | 1 | 12 | — |
| 1855 | 36 | 52 | 1855 | 12 | — |
| 1856 | 36 | 55 | 1856 | 13 | — |
| 1857 | 36 | 48 | 27 | 13 | [`free_row1857`](lean/Shlepkin.lean#L257) |
| 1859 | 36 | 54 | 250 | 13 | — |
| 1860 | 36 | 55 | 1856 | 13 | — |
| 1861 | 36 | 58 | 1855 | 12 | — |
| 1862 | 36 | 54 | 1855 | 12 | — |
| 1891 | 36 | 55 | 1846 | 13 | [`criterion1891`](lean/Catalogue.lean#L303) |
| 1893 | 36 | 54 | 250 | 13 | — |
| 1894 | 36 | 58 | 1855 | 12 | — |
| 1895 | 36 | 55 | 1856 | 13 | — |
| 1896 | 36 | 48 | 27 | 13 | [`free_row1896`](lean/Shlepkin.lean#L261) |
| 1900 | 36 | 53 | 1 | 12 | — |
| 1901 | 36 | 55 | 1856 | 13 | — |
| 1902 | 36 | 52 | 1855 | 12 | — |
| 1903 | 36 | 54 | 1855 | 12 | — |
| 1906 | 36 | 43 | 297 | 12 | [`criterion1906`](lean/Catalogue.lean#L264) |
| 1907 | 36 | 55 | 1846 | 13 | [`criterion1907`](lean/Catalogue.lean#L319) |
| 1933 | 36 | 51 | 1 | 13 | — |
| 1934 | 36 | 51 | 1 | 13 | — |
| 1935 | 36 | 53 | 1935 | 13 | — |
| 1936 | 36 | 57 | 1936 | 13 | — |
| 1981 | 36 | 57 | 25 | 13 | [`criterion1981`](lean/Catalogue.lean#L205) |
| 1997 | 36 | 51 | 1 | 13 | — |
| 1998 | 36 | 45 | 1998 | 13 | — |
| 2027 | 36 | 49 | 25 | 13 | [`criterion2027`](lean/Catalogue.lean#L219) |
| 2035 | 36 | 50 | 25 | 12 | [`criterion2035`](lean/Catalogue.lean#L233) |
| 2036 | 36 | 45 | 1998 | 13 | — |

Regenerate with `python3 -B index.py --write` in this directory.
