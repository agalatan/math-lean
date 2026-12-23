import Audit7.Local
/-! Exact implications of the 31 listed mixed fifth powers. Each factor is
a conjugator, an inversion flag and a zero-based index in the table. -/
namespace Wheel125.Local
open Wheel125.Polygon

variable {G : Type*} [Group G] {x y : G}
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def fs1131 : List Factor :=
  [([(false,1),(true,1),(false,3),(true,1),(false,1)],true,3),
   ([(false,1),(true,1),(false,3),(true,1),(false,3),(true,4),(false,2),(true,3)],true,26),
   ([(false,1)],true,3),
   ([(false,3),(true,4),(false,2),(true,4)],false,7),
   ([(false,3),(true,4),(false,2),(true,1),(false,3),(true,4)],true,6),
   ([(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],false,2),
   ([(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2)],false,2),
   ([(true,4),(false,3)],false,26),
   ([(true,4),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],true,13),
   ([(true,4),(false,3),(true,1),(false,2),(true,4),(false,3)],true,1),
   ([(true,4),(false,3),(true,1),(false,2),(true,4),(false,4),(true,4),(false,1),(true,4),(false,3)],true,1),
   ([(true,4),(false,3),(true,1),(false,1),(true,1)],true,9),
   ([(true,4),(false,2)],false,0),
   ([(true,4),(false,2),(true,4),(false,4),(true,4),(false,2)],false,0)]
theorem code1131 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,1),(true,1),(false,3),(true,1)] ^ 5 = 1 :=
  verify hx hy l [(false,1),(true,1),(false,3),(true,1)] fs1131 (by decide +kernel)
#print axioms code1131

def fs1213 : List Factor :=
  [([(false,1),(true,2),(false,1),(true,3),(false,1),(true,2)],false,5),
   ([(false,1),(true,2),(false,1),(true,3),(false,1),(true,4),(false,4),(true,1)],true,1),
   ([(false,1),(true,2)],false,5),
   ([(false,1),(true,4),(false,4),(true,2),(false,4),(true,1)],true,1),
   ([(false,1),(true,4),(false,4),(true,1)],true,1),
   ([(false,1),(true,4),(false,4),(true,1),(false,1),(true,4),(false,4)],false,16),
   ([(false,1),(true,4),(false,4),(true,1),(false,1),(true,4),(false,4),(true,1),(false,4)],true,3),
   ([(true,4)],true,10),
   ([(true,4),(false,1),(true,1),(false,4),(true,4),(false,1),(true,1),(false,4)],true,2),
   ([(true,4),(false,1),(true,1),(false,4),(true,4),(false,4)],false,11),
   ([(true,4),(false,1),(true,2)],true,0),
   ([(true,4),(false,1),(true,2),(false,1),(true,2)],true,0),
   ([(true,4)],false,4),
   ([(true,2),(false,4),(true,3),(false,4),(true,4),(false,1),(true,2)],true,0),
   ([(true,2),(false,4),(true,3),(false,4),(true,4)],false,4),
   ([(true,2),(false,4),(true,3),(false,4),(true,2),(false,4),(true,3),(false,4),(true,2),(false,4)],false,10)]
theorem code1213 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,1),(true,2),(false,1),(true,3)] ^ 5 = 1 :=
  verify hx hy l [(false,1),(true,2),(false,1),(true,3)] fs1213 (by decide +kernel)
#print axioms code1213

def fs1312 : List Factor :=
  [([(false,1),(true,3),(false,1),(true,2),(false,1),(true,3)],false,4),
   ([(false,1),(true,3),(false,1),(true,2),(false,1),(true,1),(false,4),(true,4)],true,0),
   ([(false,1),(true,3)],false,4),
   ([(false,1),(true,1),(false,4),(true,3),(false,4),(true,4)],true,0),
   ([(false,1),(true,1),(false,4),(true,4)],true,0),
   ([(false,1),(true,1),(false,4),(true,4),(false,1),(true,1),(false,4)],false,11),
   ([(false,1),(true,1),(false,4),(true,4),(false,1),(true,1),(false,4),(true,4),(false,4)],true,2),
   ([],false,10),
   ([(true,1),(false,1),(true,4),(false,4),(true,1),(false,1),(true,4),(false,4)],true,3),
   ([(true,1),(false,1),(true,4),(false,4),(true,1),(false,4)],false,16),
   ([(true,1),(false,1),(true,3)],true,1),
   ([(true,1),(false,1),(true,3),(false,1),(true,3)],true,1),
   ([(true,1)],false,5),
   ([(true,3),(false,4),(true,2),(false,4),(true,1),(false,1),(true,3)],true,1),
   ([(true,3),(false,4),(true,2),(false,4),(true,1)],false,5),
   ([(true,3),(false,4),(true,2),(false,4),(true,3),(false,4),(true,2),(false,4),(true,3),(false,4),(true,4)],true,10)]
theorem code1312 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,1),(true,3),(false,1),(true,2)] ^ 5 = 1 :=
  verify hx hy l [(false,1),(true,3),(false,1),(true,2)] fs1312 (by decide +kernel)
#print axioms code1312

def fs2131 : List Factor :=
  [([(false,2),(true,1),(false,3),(true,1),(false,2),(true,1),(false,3),(true,1),(false,2)],true,10),
   ([(false,2),(true,1),(false,3),(true,1),(false,2)],true,3),
   ([(false,2)],true,3),
   ([(false,4),(true,4),(false,1),(true,1),(false,3)],false,16),
   ([(false,4),(true,4),(false,1),(true,1),(false,3),(true,1),(false,4),(true,1),(false,3)],true,1),
   ([(false,4),(true,4),(false,1),(true,1),(false,3)],true,1),
   ([(false,4),(true,4),(false,1),(true,1),(false,4),(true,4),(false,1),(true,4)],false,5),
   ([(true,4),(false,4)],false,10),
   ([(true,4),(false,4),(true,1),(false,1),(true,4),(false,4),(true,1),(false,1),(true,1)],true,4),
   ([(true,4),(false,4),(true,1),(false,1),(true,4),(false,3)],false,0),
   ([(true,4),(false,4),(true,1),(false,1),(true,4),(false,3),(true,4),(false,4),(true,4),(false,3)],false,0),
   ([(true,4),(false,4),(true,1),(false,2),(true,1)],true,11),
   ([(true,4),(false,2)],false,2),
   ([(true,4),(false,2),(true,4),(false,3),(true,4),(false,2)],false,2)]
theorem code2131 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,1),(false,3),(true,1)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,1),(false,3),(true,1)] fs2131 (by decide +kernel)
#print axioms code2131

def fs2223 : List Factor :=
  [([(false,2),(true,2),(false,2),(true,3),(false,2),(true,2),(false,2),(true,3)],false,6),
   ([(false,2),(true,2),(false,2),(true,3),(false,2),(true,2),(false,2),(true,1),(false,3),(true,4)],true,2),
   ([(false,2),(true,2),(false,2),(true,3),(false,2),(true,2),(false,2),(true,2)],true,2),
   ([(false,2),(true,2),(false,2),(true,3)],false,6),
   ([(false,2),(true,2),(false,2),(true,1),(false,3),(true,4)],true,2),
   ([(false,2),(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3)],false,13),
   ([(false,2),(true,2),(false,2),(true,2)],true,2),
   ([],false,6),
   ([(true,3),(false,3),(true,3),(false,3),(true,4),(false,3),(true,4),(false,3)],false,13),
   ([(true,3),(false,3),(true,4)],true,2),
   ([(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3),(true,4),(false,1),(true,4),(false,2)],false,1),
   ([(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3),(true,4),(false,1),(true,4),(false,2),(true,1),(false,4),(true,1),(false,1)],false,1),
   ([(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2)],false,1),
   ([(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3)],false,9),
   ([(true,2),(false,3)],false,26),
   ([(true,2),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],true,0),
   ([(true,2),(false,3),(true,1),(false,2),(true,3)],true,3),
   ([(true,2),(false,3),(true,1)],false,7),
   ([(true,2),(false,3),(true,3),(false,3),(true,2),(false,3),(true,3),(false,3),(true,4)],true,26)]
theorem code2223 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,2),(false,2),(true,3)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,2),(false,2),(true,3)] fs2223 (by decide +kernel)
#print axioms code2223

def fs2322 : List Factor :=
  [([(false,2),(true,3),(false,2),(true,2),(false,2),(true,3),(false,2),(true,2)],false,26),
   ([(false,2),(true,3),(false,2),(true,2)],false,7),
   ([(false,2),(true,3),(false,2),(true,4),(false,3),(true,1)],true,3),
   ([(false,2),(true,3),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,2)],true,0),
   ([(false,2),(true,2)],true,26),
   ([(false,2),(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,1)],false,9),
   ([(false,2),(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2)],false,1),
   ([(false,2),(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2),(true,1),(false,4),(true,1),(false,3),(true,4),(false,1),(true,4),(false,3)],false,1),
   ([(false,2),(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2),(true,1),(false,4),(true,1),(false,2)],false,1),
   ([(false,2),(true,2),(false,2),(true,2)],true,2),
   ([],false,6),
   ([(true,3),(false,3),(true,3),(false,3),(true,4),(false,3),(true,4),(false,3)],false,13),
   ([(true,3),(false,3),(true,4)],true,2),
   ([(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3),(true,4),(false,3)],false,13),
   ([(true,3),(false,3),(true,4),(false,2),(true,2)],true,2),
   ([(true,3),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],true,2),
   ([(true,3),(false,3),(true,4)],false,6),
   ([(true,3),(false,3),(true,2),(false,3),(true,3),(false,3),(true,4),(false,2),(true,2)],true,2),
   ([(true,3),(false,3),(true,2),(false,3),(true,3),(false,3),(true,4)],false,6)]
theorem code2322 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,3),(false,2),(true,2)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,3),(false,2),(true,2)] fs2322 (by decide +kernel)
#print axioms code2322

def fs2324 : List Factor :=
  [([(false,2),(true,3),(false,2),(true,4),(false,2),(true,3)],false,3),
   ([(false,2),(true,3)],false,3),
   ([(false,2),(true,3)],true,3),
   ([(false,2),(true,3),(false,2),(true,4),(false,2),(true,3)],true,3),
   ([(false,2),(true,3),(false,2),(true,4)],false,7),
   ([(false,2),(true,3),(false,2),(true,1),(false,3),(true,4)],true,6),
   ([(false,2),(true,3),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],false,2),
   ([(false,2),(true,3),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2)],false,2),
   ([(false,2),(true,3)],false,26),
   ([(false,2),(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],true,13),
   ([(false,2),(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3)],true,1),
   ([(false,2),(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,4),(true,4),(false,1),(true,4),(false,3)],true,1),
   ([],false,3),
   ([(true,1),(false,3),(true,1),(false,2)],false,0),
   ([(true,1),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1)],true,9),
   ([(true,1),(false,3),(true,1),(false,2),(true,4),(false,2)],false,0),
   ([(true,1),(false,3),(true,1),(false,2),(true,4),(false,2),(true,4),(false,4),(true,4),(false,2),(true,4)],true,26),
   ([(true,1),(false,3),(true,1)],false,3),
   ([(true,1),(false,3),(true,2),(false,3),(true,1),(false,3),(true,1)],false,3)]
theorem code2324 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,3),(false,2),(true,4)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,3),(false,2),(true,4)] fs2324 (by decide +kernel)
#print axioms code2324

def fs2423 : List Factor :=
  [([(false,2),(true,4),(false,2),(true,3),(false,2),(true,4),(false,2),(true,3)],false,3),
   ([(false,2),(true,4),(false,2),(true,3),(false,2),(true,3)],true,26),
   ([(false,2),(true,4),(false,2),(true,3)],false,3),
   ([(false,2),(true,4),(false,2),(true,3)],true,3),
   ([],false,3),
   ([],true,3),
   ([(false,2),(true,4)],false,7),
   ([(false,2),(true,1),(false,3),(true,4)],true,6),
   ([(false,2),(true,1),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],false,2),
   ([(false,2),(true,1),(false,3),(true,4),(false,2),(true,2)],false,2),
   ([(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1)],true,13),
   ([],false,26),
   ([(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3)],true,1),
   ([(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,4),(true,4),(false,1),(true,4),(false,3)],true,1),
   ([(true,1),(false,2),(true,4),(false,3),(true,1),(false,1),(true,1)],true,9),
   ([(true,1),(false,2),(true,4),(false,2)],false,0),
   ([(true,1),(false,2),(true,4),(false,2),(true,4),(false,4),(true,4),(false,2)],false,0),
   ([(true,1)],false,3),
   ([(true,2),(false,3),(true,1),(false,3),(true,1)],false,3)]
theorem code2423 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,4),(false,2),(true,3)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,4),(false,2),(true,3)] fs2423 (by decide +kernel)
#print axioms code2423

def fs2434 : List Factor :=
  [([(false,2),(true,4),(false,3),(true,4),(false,2),(true,4),(false,3),(true,4),(false,3),(true,4),(false,4)],false,10),
   ([(false,2),(true,4),(false,3),(true,4),(false,2)],true,2),
   ([(false,2)],true,2),
   ([(false,4),(true,1),(false,1),(true,4),(false,3)],false,11),
   ([(false,4),(true,1),(false,1),(true,4),(false,3),(true,4),(false,4),(true,4),(false,3)],true,0),
   ([(false,4),(true,1),(false,1),(true,4),(false,3)],true,0),
   ([(false,4),(true,1),(false,1),(true,4),(false,4),(true,1),(false,1),(true,1)],false,4),
   ([(true,1),(false,4),(true,4)],true,10),
   ([(true,1),(false,4),(true,4),(false,1),(true,1),(false,4),(true,4),(false,1),(true,4)],true,5),
   ([(true,1),(false,4),(true,4),(false,1),(true,1),(false,3)],false,1),
   ([(true,1),(false,4),(true,4),(false,1),(true,1),(false,3),(true,1),(false,4),(true,1),(false,3)],false,1),
   ([(true,1),(false,4),(true,4),(false,2),(true,4)],true,16),
   ([(true,1),(false,2)],false,3),
   ([(true,1),(false,2),(true,1),(false,3),(true,1),(false,2)],false,3)]
theorem code2434 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,4),(false,3),(true,4)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,4),(false,3),(true,4)] fs2434 (by decide +kernel)
#print axioms code2434

def fs2444 : List Factor :=
  [([(false,2),(true,4),(false,4),(true,4),(false,2),(true,4),(false,2)],false,3),
   ([(false,2),(true,4),(false,2)],false,3),
   ([(false,2),(true,4),(false,2),(true,1),(false,3),(true,4)],true,7),
   ([(false,2),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,3)],false,6),
   ([(false,2),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,3),(false,3),(true,4)],true,2),
   ([(false,4),(true,4),(false,3)],false,26),
   ([(false,4),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],true,2),
   ([(false,4),(true,4),(false,3),(true,1),(false,2),(true,4),(false,1)],false,13),
   ([(false,4),(true,4),(false,3),(true,1),(false,1)],false,1),
   ([(false,4),(true,4),(false,3),(true,1),(false,1),(true,1),(false,4),(true,1),(false,1)],false,1),
   ([(false,4),(true,4),(false,4),(true,4),(false,4)],false,9),
   ([(true,1)],true,0),
   ([(true,1),(false,1),(true,1),(false,2)],true,0),
   ([(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1),(false,1)],true,26)]
theorem code2444 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,2),(true,4),(false,4),(true,4)] ^ 5 = 1 :=
  verify hx hy l [(false,2),(true,4),(false,4),(true,4)] fs2444 (by decide +kernel)
#print axioms code2444

def fs3111 : List Factor :=
  [([(false,3),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1)],true,3),
   ([(false,3),(true,1),(false,1)],true,3),
   ([(false,3),(true,1),(false,3),(true,4),(false,2),(true,4)],false,7),
   ([(false,3),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4)],true,6),
   ([(false,3),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],false,2),
   ([(false,1)],false,26),
   ([(false,1),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,1)],false,2),
   ([(false,1),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],true,13),
   ([(false,1),(true,1),(false,2),(true,4),(false,3)],true,1),
   ([(false,1),(true,1),(false,2),(true,4),(false,4),(true,4),(false,1),(true,4),(false,3)],true,1),
   ([(false,1),(true,1),(false,1),(true,1)],true,9),
   ([],false,0),
   ([(true,4),(false,4),(true,4),(false,2)],false,0),
   ([(true,4),(false,4),(true,4),(false,2),(true,4),(false,4),(true,4),(false,2),(true,4)],true,26)]
theorem code3111 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,1),(false,1),(true,1)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,1),(false,1),(true,1)] fs3111 (by decide +kernel)
#print axioms code3111

def fs3121 : List Factor :=
  [([(false,3),(true,1),(false,2),(true,1),(false,3),(true,1),(false,2),(true,1),(false,2)],false,10),
   ([(false,3),(true,1),(false,2),(true,1),(false,1)],false,2),
   ([(false,1)],false,2),
   ([(false,1),(true,4),(false,4),(true,1)],true,11),
   ([(false,1),(true,4),(false,4),(true,1),(false,2),(true,1),(false,1),(true,1),(false,1)],false,0),
   ([(false,1),(true,4),(false,4),(true,1),(false,1)],false,0),
   ([(false,1),(true,4),(false,4),(true,1),(false,1),(true,4),(false,4),(true,1)],true,4),
   ([(true,4)],true,10),
   ([(true,4),(false,1),(true,1),(false,4),(true,4),(false,1),(true,1),(false,4),(true,4)],false,5),
   ([(true,4),(false,1),(true,1),(false,4),(true,4),(false,1)],true,1),
   ([(true,4),(false,1),(true,1),(false,4),(true,4),(false,2),(true,4),(false,1),(true,4),(false,1)],true,1),
   ([(true,4),(false,1),(true,1),(false,3),(true,1),(false,3)],false,16),
   ([(true,4),(false,1)],true,3),
   ([(true,4),(false,3),(true,4),(false,2),(true,4),(false,1)],true,3)]
theorem code3121 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,1),(false,2),(true,1)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,1),(false,2),(true,1)] fs3121 (by decide +kernel)
#print axioms code3121

def fs3132 : List Factor :=
  [([(false,3),(true,1),(false,3),(true,2),(false,3),(true,1),(false,3),(true,1)],true,3),
   ([(false,3),(true,1),(false,3),(true,1)],true,3),
   ([(false,3),(true,1),(false,3),(true,1),(false,2),(true,4),(false,2),(true,4),(false,4),(true,4),(false,4),(true,4),(false,3)],false,26),
   ([(false,3),(true,1),(false,3),(true,1),(false,2),(true,4),(false,2)],true,0),
   ([(true,4)],true,3),
   ([(true,4),(false,2),(true,4),(false,2)],true,0),
   ([(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,4)],false,9),
   ([(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,4),(true,4),(false,1),(true,4),(false,3)],false,1),
   ([(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3)],false,1),
   ([(true,4),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],false,13),
   ([(true,3)],true,26),
   ([(true,3),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2)],true,2),
   ([(true,3),(false,2),(true,1),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],true,2),
   ([(true,3),(false,2),(true,1),(false,3),(true,4)],false,6),
   ([(true,3),(false,2),(true,4)],true,7),
   ([(true,3),(false,2),(true,4),(false,2),(true,3)],false,3),
   ([(true,3)],false,3),
   ([(true,3)],true,3),
   ([(true,3),(false,2),(true,4),(false,2),(true,3)],true,3)]
theorem code3132 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,1),(false,3),(true,2)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,1),(false,3),(true,2)] fs3132 (by decide +kernel)
#print axioms code3132

def fs3231 : List Factor :=
  [([(false,3),(true,2),(false,3),(true,1),(false,3),(true,1)],true,3),
   ([(false,3),(true,1)],true,3),
   ([(false,3),(true,1),(false,2),(true,4),(false,2),(true,4),(false,4),(true,4),(false,2)],true,0),
   ([(false,3),(true,1),(false,2),(true,4),(false,2)],true,0),
   ([(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,4)],false,9),
   ([(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,4),(true,4),(false,1),(true,4),(false,3)],false,1),
   ([(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,3)],false,1),
   ([(true,1),(false,3),(true,4)],true,26),
   ([(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3),(true,4),(false,3)],false,13),
   ([(true,1),(false,3),(true,4),(false,2),(true,2)],true,2),
   ([(true,1),(false,3),(true,4),(false,2),(true,2),(false,2),(true,2)],true,2),
   ([(true,1),(false,3),(true,4)],false,6),
   ([(true,4)],true,7),
   ([(false,3)],false,3),
   ([(true,4)],true,3),
   ([(true,4),(false,2),(true,3)],false,3),
   ([(true,4),(false,2),(true,3)],true,3),
   ([(true,4),(false,2),(true,3),(false,2),(true,3)],false,26),
   ([(true,4),(false,2),(true,3),(false,2),(true,4),(false,2),(true,3)],true,3)]
theorem code3231 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,2),(false,3),(true,1)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,2),(false,3),(true,1)] fs3231 (by decide +kernel)
#print axioms code3231

def fs3233 : List Factor :=
  [([(false,3),(true,2),(false,3),(true,3),(false,3),(true,2),(false,3),(true,2),(false,3)],false,26),
   ([(false,3),(true,2),(false,3),(true,1)],true,7),
   ([(false,3),(true,2),(false,3),(true,1),(false,2),(true,3)],false,3),
   ([(false,3),(true,2),(false,3),(true,1),(false,2),(true,4),(false,3),(true,1),(false,2)],false,0),
   ([(false,3),(true,3),(false,3),(true,4)],true,26),
   ([(false,3),(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3)],true,9),
   ([(false,3),(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2)],true,1),
   ([(false,3),(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3),(true,4),(false,1),(true,4),(false,2),(true,1),(false,4),(true,1),(false,1)],true,1),
   ([(false,3),(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,3),(true,4),(false,1),(true,4),(false,2)],true,1),
   ([(false,3),(true,3),(false,3),(true,4)],false,2),
   ([(true,2)],true,6),
   ([(true,2),(false,2),(true,2),(false,2),(true,1),(false,2),(true,1)],true,13),
   ([(true,2),(false,2),(true,2)],false,2),
   ([(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2),(true,1)],true,13),
   ([(true,2),(false,2),(true,1),(false,3),(true,4)],false,2),
   ([(true,2),(false,2),(true,1),(false,3),(true,3),(false,3),(true,4)],false,2),
   ([(true,2),(false,2),(true,3)],true,6),
   ([(true,2),(false,2),(true,3),(false,2),(true,2),(false,2),(true,1),(false,3),(true,4)],false,2),
   ([(true,2),(false,2),(true,3),(false,2),(true,2),(false,2),(true,3)],true,6)]
theorem code3233 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,2),(false,3),(true,3)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,2),(false,3),(true,3)] fs3233 (by decide +kernel)
#print axioms code3233

def fs3332 : List Factor :=
  [([(false,3),(true,3),(false,3),(true,2),(false,3),(true,3),(false,3),(true,4)],true,6),
   ([(false,3),(true,3),(false,3),(true,2),(false,3),(true,3),(false,3),(true,4),(false,2),(true,2)],false,2),
   ([(false,3),(true,3),(false,3),(true,2),(false,3),(true,3),(false,3),(true,4)],false,2),
   ([(false,3),(true,3),(false,3),(true,4)],true,6),
   ([(false,3),(true,3),(false,3),(true,4),(false,2),(true,2)],false,2),
   ([(false,3),(true,3),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1)],true,13),
   ([(false,3),(true,3),(false,3),(true,4)],false,2),
   ([(true,2)],true,6),
   ([(true,2),(false,2),(true,2),(false,2),(true,1),(false,2),(true,1)],true,13),
   ([(true,2),(false,2),(true,2)],false,2),
   ([(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2),(true,1),(false,4),(true,1),(false,2)],true,1),
   ([(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2),(true,1),(false,4),(true,1),(false,3),(true,4),(false,1),(true,4),(false,3)],true,1),
   ([(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,2)],true,1),
   ([(true,2),(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4),(false,1)],true,9),
   ([(true,2)],false,26),
   ([(true,3),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,2)],false,0),
   ([(true,3),(false,2),(true,4),(false,3),(true,1)],false,3),
   ([(true,3),(false,2),(true,2)],true,7),
   ([(true,3),(false,2),(true,2),(false,2),(true,3),(false,2),(true,2)],true,26)]
theorem code3332 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,3),(false,3),(true,2)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,3),(false,3),(true,2)] fs3332 (by decide +kernel)
#print axioms code3332

def fs3424 : List Factor :=
  [([(false,3),(true,4),(false,2),(true,4),(false,3),(true,4),(false,2),(true,4),(false,2),(true,4)],true,10),
   ([(false,3),(true,4),(false,2),(true,4),(false,1)],false,3),
   ([(false,1)],false,3),
   ([(false,1),(true,1),(false,4),(true,4)],true,16),
   ([(false,1),(true,1),(false,4),(true,4),(false,2),(true,4),(false,1),(true,4),(false,1)],false,1),
   ([(false,1),(true,1),(false,4),(true,4),(false,1)],false,1),
   ([(false,1),(true,1),(false,4),(true,4),(false,1),(true,1),(false,4),(true,4)],true,5),
   ([],false,10),
   ([(true,1),(false,1),(true,4),(false,4),(true,1),(false,1),(true,4),(false,4),(true,1)],false,4),
   ([(true,1),(false,1),(true,4),(false,4),(true,1),(false,1)],true,0),
   ([(true,1),(false,1),(true,4),(false,4),(true,1),(false,2),(true,1),(false,1),(true,1),(false,1)],true,0),
   ([(true,1),(false,1),(true,4),(false,3),(true,4),(false,3)],false,11),
   ([(true,1),(false,1)],true,2),
   ([(true,1),(false,3),(true,1),(false,2),(true,1),(false,1)],true,2)]
theorem code3424 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,3),(true,4),(false,2),(true,4)] ^ 5 = 1 :=
  verify hx hy l [(false,3),(true,4),(false,2),(true,4)] fs3424 (by decide +kernel)
#print axioms code3424

def fs4243 : List Factor :=
  [([(false,4),(true,2),(false,4),(true,3),(false,4),(true,4)],true,4),
   ([(false,4),(true,2),(false,4),(true,3),(false,4),(true,4),(false,1),(true,2)],false,0),
   ([(false,4),(true,4)],true,4),
   ([(false,4),(true,4),(false,1),(true,2),(false,1),(true,2)],false,0),
   ([(false,4),(true,4),(false,1),(true,2)],false,0),
   ([(false,4),(true,4),(false,1),(true,1),(false,4),(true,4),(false,4)],true,11),
   ([(false,4),(true,4),(false,1),(true,1),(false,4),(true,4),(false,1),(true,1),(false,4)],false,2),
   ([(true,4),(false,4)],false,10),
   ([(true,4),(false,4),(true,1),(false,1),(true,4),(false,4),(true,1),(false,4)],false,3),
   ([(true,4),(false,4),(true,1),(false,1),(true,4),(false,4)],true,16),
   ([(true,4),(false,4),(true,1)],false,1),
   ([(true,4),(false,4),(true,2),(false,4),(true,1)],false,1),
   ([(true,2)],true,5),
   ([(true,2),(false,1),(true,3),(false,1),(true,4),(false,4),(true,1)],false,1),
   ([(true,2),(false,1),(true,3),(false,1),(true,2)],true,5),
   ([(true,2),(false,1),(true,3),(false,1),(true,2),(false,1),(true,3),(false,1),(true,2)],true,10)]
theorem code4243 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,4),(true,2),(false,4),(true,3)] ^ 5 = 1 :=
  verify hx hy l [(false,4),(true,2),(false,4),(true,3)] fs4243 (by decide +kernel)
#print axioms code4243

def fs4342 : List Factor :=
  [([(false,4),(true,3),(false,4),(true,2),(false,4),(true,1)],true,5),
   ([(false,4),(true,3),(false,4),(true,2),(false,4),(true,1),(false,1),(true,3)],false,1),
   ([(false,4),(true,1)],true,5),
   ([(false,4),(true,1),(false,1),(true,3),(false,1),(true,3)],false,1),
   ([(false,4),(true,1),(false,1),(true,3)],false,1),
   ([(false,4),(true,1),(false,1),(true,4),(false,4),(true,1),(false,4)],true,16),
   ([(false,4),(true,1),(false,1),(true,4),(false,4),(true,1),(false,1),(true,4),(false,4)],false,3),
   ([(true,1),(false,4),(true,4)],true,10),
   ([(true,1),(false,4),(true,4),(false,1),(true,1),(false,4),(true,4),(false,4)],false,2),
   ([(true,1),(false,4),(true,4),(false,1),(true,1),(false,4)],true,11),
   ([(true,1),(false,4),(true,4)],false,0),
   ([(true,1),(false,4),(true,3),(false,4),(true,4)],false,0),
   ([(true,3)],true,4),
   ([(true,3),(false,1),(true,2),(false,1),(true,1),(false,4),(true,4)],false,0),
   ([(true,3),(false,1),(true,2),(false,1),(true,3)],true,4),
   ([(true,3),(false,1),(true,2),(false,1),(true,3),(false,1),(true,2),(false,1),(true,2)],false,10)]
theorem code4342 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,4),(true,3),(false,4),(true,2)] ^ 5 = 1 :=
  verify hx hy l [(false,4),(true,3),(false,4),(true,2)] fs4342 (by decide +kernel)
#print axioms code4342

def fs4424 : List Factor :=
  [([(false,4),(true,4),(false,2),(true,4),(false,2)],false,3),
   ([(false,4),(true,4),(false,2),(true,4),(false,2),(true,1),(false,3),(true,2),(false,3),(true,4)],true,26),
   ([(false,2)],false,3),
   ([(false,2),(true,1),(false,3),(true,4)],true,7),
   ([(false,2),(true,1),(false,3),(true,4),(false,2),(true,3)],false,6),
   ([(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,3),(false,3),(true,4)],true,2),
   ([(false,2),(true,1),(false,3),(true,4),(false,2),(true,1),(false,3),(true,4)],true,2),
   ([],false,26),
   ([(true,1),(false,2),(true,4),(false,3),(true,1),(false,2),(true,4),(false,1)],false,13),
   ([(true,1),(false,2),(true,4),(false,3),(true,1),(false,1)],false,1),
   ([(true,1),(false,2),(true,4),(false,3),(true,1),(false,1),(true,1),(false,4),(true,1),(false,1)],false,1),
   ([(true,1),(false,2),(true,4),(false,4),(true,4),(false,4)],false,9),
   ([(true,1),(false,2)],true,0),
   ([(true,1),(false,3),(true,1),(false,1),(true,1),(false,2)],true,0)]
theorem code4424 (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :
    val x y [(false,4),(true,4),(false,2),(true,4)] ^ 5 = 1 :=
  verify hx hy l [(false,4),(true,4),(false,2),(true,4)] fs4424 (by decide +kernel)
#print axioms code4424

end Wheel125.Local
