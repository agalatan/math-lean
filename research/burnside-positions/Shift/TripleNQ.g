# research/burnside-positions/Shift/TripleNQ.g
# codex-2127, #734. Only for the sharp order and class, after finiteness.
if LoadPackage("nq") <> true then Error("nq is required"); fi;
F := FreeGroup("m","n","x");;
m := F.1;; n := F.2;;
G := F/[F.3^5, Comm(Comm(m,m^n),m^(n^2))];;
# x is an identical generator. Compute the quotient through class ten.
phi := NqEpimorphismNilpotentQuotient(G,[F.3],10);;
U := Image(phi);;
marks := MappingGeneratorsImages(phi)[2];;
a := marks[1];; t := marks[2];;
b := a^t;; c := b^t;; d := c^t;; e := d^t;;
D := Subgroup(U,[a,b,c,d,e]);;
H := Subgroup(D,[Comm(a,b),c,d*a*b]);;
sizes := K -> List(LowerCentralSeriesOfGroup(K),Size);;
if Size(Subgroup(U,[a,t]))<>Size(U) or Comm(Comm(a,b),c)<>One(U)
   or sizes(U)<>List([13,11,10,8,6,5,3,2,1,0],j->5^j)
   or sizes(D)<>List([12,8,4,0],j->5^j) or Index(D,H)<>15625
   or Index(D,Centralizer(D,Comm(a,b)))<>25 then Error("unexpected model"); fi;
Print("PASS group ",sizes(U),"\nrow subgroup ",sizes(D),"\n");
QUIT;
