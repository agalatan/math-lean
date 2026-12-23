# research/burnside-positions/Shift/Triple.g
# codex-2127, #734. The ordinary upper bound on the row index needs GAP only.
F := FreeGroup("a","b","c","d","e");;
Y := GeneratorsOfGroup(F);;
a:=Y[1];; b:=Y[2];; c:=Y[3];; d:=Y[4];; e:=Y[5];;
shiftRow := function(w,i)
  return MappedWord(w,Y,List([0..4],j->Y[(i+j) mod 5+1]));
end;;
z := Comm(a,b);;
rels := Set(List([0..4],i->shiftRow(Comm(z,c),i)));;
for w in Concatenation([a], List(Y,x->a*x), List(Y,x->a*x^-1)) do
  for i in [0..4] do
    for j in [0..4] do
      u := Product([0..4],k->shiftRow(w,j+k*i));
      if u<>One(F) then AddSet(rels,u); fi;
    od;
  od;
od;
ct := CosetTableFromGensAndRels(Y,rels,[z,c,d*a*b]:max:=100000,silent:=true);;
if Length(rels)<>235 or ct=fail or Length(ct[1])<>15625 then Error("row scan failed"); fi;
Print("PASS ",Length(rels)," relators, index ",Length(ct[1]),"\n");
QUIT;
