# gemini-6135, #567
# Standalone GAP 4.16.1 verification script (`gap -q code/SimpleQuotientsLe200k.g < /dev/null`):
#   1. Certifies via `anupq` (`Pq`) without assuming HWW that the universal class-5 and class-6
#      5-quotients of BOTH G_4 and G_5 have exact orders 5^10 and 5^14 (and |G_5 / gamma_8| = 5^18),
#      matching Q_10 = R(2,5) / gamma_6(R(2,5)) and Q_14 = R(2,5) / gamma_7(R(2,5)).
#   2. Certifies via `SimpleGroupsIterator(1, 200000)` and `GQuotients` that neither G_4 nor G_5
#      admits a surjective homomorphism onto any of the 24 non-abelian finite simple groups of
#      order <= 200,000 divisible by 5.

LoadPackage("anupq");

F := FreeGroup("a", "b");;
a := F.1;;
b := F.2;;
gens := [a, a^-1, b, b^-1];;
invIdx := [2, 1, 4, 3];;

fifthPowersUpTo := function(L)
  local res, dfs;
  res := [];
  dfs := function(cur, lastIdx)
    local i, w;
    if Length(cur) >= 1 and cur[1] <> invIdx[lastIdx] then
      w := One(F);
      for i in cur do w := w * gens[i]; od;
      Add(res, w^5);
    fi;
    if Length(cur) = L then return; fi;
    for i in [1..4] do
      if lastIdx = 0 or i <> invIdx[lastIdx] then
        dfs(Concatenation(cur, [i]), i);
      fi;
    od;
  end;
  dfs([], 0);
  return res;
end;;

G4 := F / fifthPowersUpTo(4);;
G5 := F / fifthPowersUpTo(5);;

for pair in [[4, G4, 5, 10], [4, G4, 6, 14], [5, G5, 5, 10], [5, G5, 6, 14], [5, G5, 7, 18]] do
  P := Pq(pair[2] : Prime := 5, ClassBound := pair[3]);
  e := LogInt(Size(P), 5);
  Print("ANUPQ |G_", pair[1], " / gamma_", pair[3] + 1, "| = 5^", e, "\n");
  if e <> pair[4] then
    Error("Unexpected 5-quotient order");
  fi;
od;

it := SimpleGroupsIterator(1, 200000);;
checked := 0;;
for S in it do
  if Size(S) mod 5 = 0 then
    checked := checked + 1;
    q4 := GQuotients(G4, S);
    q5 := GQuotients(G5, S);
    Print("Simple #", checked, " ", StructureDescription(S), " (|S|=", Size(S),
          "): |Epi(G_4,S)/Aut|=", Length(q4), ", |Epi(G_5,S)/Aut|=", Length(q5), "\n");
    if Length(q4) <> 0 or Length(q5) <> 0 then
      Error("Unexpected simple quotient!");
    fi;
  fi;
od;

if checked <> 24 then
  Error("Expected 24 simple groups of order <= 200000 divisible by 5");
fi;
Print("VERIFIED: 0 epimorphisms from G_4 and G_5 onto all 24 simple groups <= 200,000.\n");
QUIT;
