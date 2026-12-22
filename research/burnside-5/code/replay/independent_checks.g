# research/burnside-5/code/replay/independent_checks.g
# Independent input supplied by the user. Run guards by codex-2127 (#565).
# Independent replay, in GAP, of the finite facts that the B(2,5) deposits in
# agalatan/math-lean lean on. Uses only GAP's own nilpotent-quotient (nq) and
# coset-enumeration routines; no code from the repository.
#
#   gap -q --quitonbreak -o 6g independent_checks.g </dev/null
#
# Runs in a few seconds. Require the completion line as well as a successful exit.

if LoadPackage("nq") <> true then Error("nq is required"); fi;
passes := 0;;

ok := function(label, cond)
  if cond <> true then Error(label); fi;
  passes := passes + 1;
  Print(label, ": true\n");
end;;

# 1. R = R(2,5), the largest finite quotient of B(2,5): order 5^34, class 12,
#    and no class-13 quotient beyond it (Havas-Wall-Wamsley 1974).
F3 := FreeGroup("a", "b", "x");;
G := F3 / [F3.3^5];;               # x is an identical relation: x^5 = 1 for all x
phi := NqEpimorphismNilpotentQuotient(G, [F3.3], 13);;
R := Image(phi);;
ok("|R| = 5^34", Size(R) = 5^34);
ok("class of R = 12", NilpotencyClassOfGroup(R) = 12);
mgi := MappingGeneratorsImages(phi);;
a := mgi[2][1];; b := mgi[2][2];;
if Group(a,b) <> R then Error("incorrect marking"); fi;

ev := function(s, x, y)
  local r, c;
  r := One(x);
  for c in s do
    if c = 'a' then r := r*x; elif c = 'b' then r := r*y;
    elif c = 'A' then r := r*x^-1; elif c = 'B' then r := r*y^-1;
    else Error("bad letter"); fi;
  od;
  return r;
end;;

# 2. The test words of research/burnside-guide/CRITERIA.md are trivial in R
#    (so their images in B lie in the finite residual M).
W := [
  ["E+ ", "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB"],
  ["E- ", "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB"],
  ["J1 ", "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"],
  ["J2 ", "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"],
  ["Z  ", "bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab"],
  ["L47", "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB"]];;
for w in W do ok(Concatenation(w[1], " trivial in R"), ev(w[2], a, b) = One(R)); od;
ok("U = V in R", ev("bbbaabbbababbbaabbbababbaaabbababb", a, b)
                 = ev("ababbaaabbababbbaabbbababbbaa", a, b));
ok("S1 sides equal in R", ev("abbabaababbaabababbaababbabaab", a, b)
                         = ev("bababaabbaabbababaabbaabbababa", a, b));
e := a;; for n in [1..6] do e := Comm(e, b); if n = 5 then e5 := e; fi; od;
ok("[a,5b] <> 1 and [a,6b] = 1 in R", e5 <> One(R) and e = One(R));
cj := function(u, v) return v^-1*u*v; end;;
ok("|<ab, ba>| = 5^14 in R", Size(Subgroup(R, [a*b, b*a])) = 5^14);
ok("[R : <a, a^b, a^(b^2)>] = 125", Index(R, Subgroup(R, [a, cj(a,b), cj(a,b^2)])) = 125);

# 3. The same subgroup has index at most 125 in B(2,5) itself: Todd-Coxeter
#    closes at 125 cosets using only the fifth powers of the 51 cyclic classes
#    of words of length <= 5. With item 2 this gives index exactly 125 in B,
#    the finite input of Burnside5.Burnside.Triple (checked there by native_decide).
F2 := FreeGroup("a", "b");;
L := Concatenation(List([1..5], n -> Filtered(Tuples([F2.1, F2.2, F2.1^-1, F2.2^-1], n),
       t -> ForAll([1..n-1], i -> t[i] <> t[i+1]^-1) and (n = 1 or t[1] <> t[n]^-1))));;
words := Set(List(L, Product));;
reps := [];; seen := [];;
for w in words do
  c := List([0..Length(w)-1], i -> Subword(w, i+1, Length(w)) * Subword(w, 1, i));
  c := Concatenation(c, List(c, u -> u^-1));
  if not ForAny(c, u -> u in seen) then Add(reps, w); UniteSet(seen, c); fi;
od;;
if Length(reps) <> 51 then Error("incorrect relator count"); fi;
P := F2 / List(reps, w -> w^5);;
H := Subgroup(P, [P.1, P.2^-1*P.1*P.2, P.2^-2*P.1*P.2^2]);;
ok(Concatenation("index 125 in <a,b | ", String(Length(reps)), " fifth powers>"), Index(P, H) = 125);

# 4. J1 is a product of fifth powers in the free group: the fifth powers of the 23 roots of
#    research/burnside-widths/data/J1.txt, in order, multiply to J1 exactly.
roots := [
 "aabAABaBBabAbbABabbaBBaBAbbAbaaBAA", "aabAABaBBabAbbABaBBaBAbbAbaaBAA",
 "aabAABaBBabAbAbbAbaaBAA", "aabAABaBBaaaBAA", "aabAAAbbAbAbbABaBaBBaaaBAA",
 "aabAAAbbAbAbaBaBabAAbABaBaBBaaaBAA", "aabAAAbbABaaaBAA", "aabAAAbaBaBabABaaaBAA",
 "aabAAAbaBAbABabABaaaBAA", "aabAAAbaBAba", "ABabABabaBAba", "ABabABABAba",
 "ABababaabaabABABAABABAba", "ABababaabABABAba", "ABabba", "ABBAB", "babbababABBAB",
 "babbaBABBABabbabABBAB", "babbaBABBAbbAbaBaaBAbAAbABaBBabbabABBAB",
 "babbaBABBAbbAbaBaBaBBabbabABBAB", "babbaBABBAbbABabbabABBAB",
 "babbaBABBAbaBaBAbAbABabaBaBabAbABabbabABBAB",
 "babbaBABBAbaBaBAbAbABABaBabAbABabbabABBAB"];;
if Length(roots) <> 23 then Error("incorrect root count"); fi;
ok("23 fifth powers multiply to J1 in F(a,b)",
   Product(List(roots, r -> ev(r, F2.1, F2.2)^5)) = ev(W[3][2], F2.1, F2.2));
if passes <> 15 then Error("incomplete replay"); fi;
Print("independent-checks-complete\n");
