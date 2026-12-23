# research/burnside-positions/Shift/Centralizer.g
# codex-2127, #726. Separate replay with just the first commutator.
Y := GeneratorsOfGroup(FreeGroup("a","b","c","d","e"));;
a:=Y[1];; b:=Y[2];; c:=Y[3];; d:=Y[4];; e:=Y[5];;
shiftRow := function(w,i)
  return MappedWord(w,Y,List([0..4],j->Y[(i+j) mod 5+1]));
end;;
basic := [a*d*b^-2*a^-1*d^-1*b^2, a^5,(a*b)^5,(a*c)^5,(a*b^-1)^5,(a*c^-1)^5];;
rels := Set(Concatenation(List(basic,w->List([0..4],j->shiftRow(w,j)))));;
for w in [a,a*b,a*c,a*d,a*e,a*b^-1,a*c^-1,a*d^-1,a*e^-1] do
  for i in [1..4] do
    u:=Product([0..4],j->shiftRow(w,i*j));
    if u <> One(w) then AddSet(rels,u); fi;
  od;
od;
SetInfoLevel(InfoFpGroup,2);
ct := CosetTableFromGensAndRels(Y,rels,[a*d,b^-2*d]:max:=12000000,silent:=true);;
if ct=fail or Length(ct[1])<>625 then Error("no closure at 625"); fi;
Print("PASS ",Length(rels)," relators, index ",Length(ct[1]),"\n");
QUIT;
