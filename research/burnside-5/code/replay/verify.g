# research/burnside-5/code/replay/verify.g
# codex-2127, #565. From the repository root with GAP, nq, and closed stdin.
Read("research/burnside-5/code/replay/independent_checks.g");

# Confirm the entire lower central profile, including the trivial last group.
profile := L -> List(LowerCentralSeriesOfGroup(L), Size);;
ok("Lower central orders in R", profile(R) =
   List([34,32,31,29,26,24,20,16,12,6,3,1,0], i -> 5^i));

# Use the literal words from the input tables, with no imported collector.
lines := function(path)
  local data;
  data := StringFile(path);
  if data = fail then Error(path); fi;
  return Filtered(SplitString(data, "\r\n"), s -> Length(s)>0);
end;;
ok("Ordered roots match J1.txt", roots = lines("research/burnside-widths/data/J1.txt"));
rows := lines("research/burnside-infinity/shlepkin/Shlepkin-89.csv");;
head := Remove(rows,1);;
if SplitString(head,","){[5..10]} <>
   ["left_ab","right_ab","left_vw","right_vw","signed_relator","changed_generators_relator"]
   then Error("unexpected columns"); fi;
ids := [];;
rename := function(s, x, y)
  local r, c;
  r := "";
  for c in s do
    if c = 'v' then Append(r,x);
    elif c = 'w' then Append(r,y);
    else Error("bad paired letter"); fi;
  od;
  return r;
end;;
# Normal forms in C5*C5 or Z*C5. Combine adjacent syllables, dropping zeros.
syllables := function(w, reduceA)
  local stack, j, k;
  stack := [];
  for j in LetterRepAssocWord(w) do
    k := SignInt(j);
    if Length(stack)>0 and Last(stack)[1]=AbsInt(j) then
      k := k + Remove(stack)[2];
    fi;
    if reduceA or AbsInt(j)=2 then k := k mod 5; fi;
    if k<>0 then Add(stack,[AbsInt(j),k]); fi;
  od;
  return stack;
end;;
for line in rows do
  row := SplitString(line,",");
  id := Int(row[1]);
  if id = fail or id in ids or Length(row)<>17 or Int(row[4])<>Length(row[5])
    or Length(row[5])<>Length(row[6]) or Int(row[11])<>Length(row[10]) then Error("bad row identifier"); fi;
  Add(ids,id);
  if row[5] <> rename(row[7],"ab","ba") or row[6] <> rename(row[8],"ab","ba")
    then Error("incorrect pairing at ",id); fi;
  if ev(row[9],F2.1,F2.2) <> ev(row[5],F2.1,F2.2)/ev(row[6],F2.1,F2.2)
    then Error("incorrect free relator at ",id); fi;
  changed := ev(row[9],F2.1/F2.2,F2.2);
  if syllables(changed,true) <> syllables(ev(row[10],F2.1,F2.2),true)
    then Error("wrong change at ",id); fi;
  if ev(row[9],a,b) <> One(R) or ev(row[10],a,b) <> One(R)
    then Error("failed marked equation at ",id); fi;
  if ev(rename(row[7],"a","b"),a,b) = ev(rename(row[8],"a","b"),a,b)
    then Error("independent marks should differ at ",id); fi;
od;
ok("Shlepkin original, changed and independent markings", Length(ids) = 89);

# Check the Star marking before passing to the finite quotient. Keep a of
# infinite order here. Each removal of five b's is an allowed defining law.
modB := w -> syllables(w,false)=[];;
starWords := function(x,y)
  local l,r;
  l := x*y/x;
  r := x^-1*y*x;
  return List([0..4],i -> r^(-i)*y^(-i)*l*y^(i-1)*r^(i+1));
end;;
freeStar := starWords(F2.1,F2.2);;
conj47 := ev("abABABBabbabAbbABBaB",F2.1,F2.2);;
ok("Star products using b^5 alone",
   modB(Product(freeStar)/(F2.1*F2.2/F2.1/F2.2^2)^5) and
   modB(Product(freeStar{[1,3,5,2,4]}) / (ev(W[4][2],F2.1,F2.2)^F2.1)) and
   modB(Product(freeStar{[1,4,2,5,3]}) / (conj47*ev(W[6][2],F2.1,F2.2)/conj47)));
star := starWords(a,b);;
starImage := Subgroup(R,star);;
ok("Star finite image",profile(starImage)=List([12,8,5,1,0],i -> 5^i));
# Every v_i has b-sum one. Schreier generators of its kernel use v_0^k
# as transversal. The fifth wrap agrees since v_0 has order five.
kernelMarks := Concatenation(List([0..4], k ->
  List(star, v -> star[1]^k*v/star[1]^(k+1))));;
starKernel := Subgroup(starImage,kernelMarks);;
ok("Star all-ones kernel in R", Index(starImage,starKernel)=5 and
   Index(starKernel,DerivedSubgroup(starKernel))=5^6);
ok("Both pentagons in R", Product(star) = One(R) and
   Product(star{[1,3,5,2,4]}) = One(R));
# Check the printed pairs as data only. Evaluate all commutators in the
# independently generated nq quotient, including omitted commuting pairs.
tails := List([1..34],j -> List([1..34],i -> []));;
marks := [a,b];;
data := lines("research/burnside-pentagon/hww.json");;
if Remove(data,1)<>"[" or Remove(data)<>"]" then Error("table format"); fi;
for line in data do
  nums := List(SplitString(line,"",",[] "),Int);
  j := Remove(nums,1);
  i := Remove(nums,1);
  if not (1<=i and i<j and j<=34 and tails[j][i]=[] and Length(nums)>0
      and IsSortedList(nums) and j < nums[1] and Last(nums)<=34)
    then Error("bad HWW pair"); fi;
  tails[j][i] := nums;
  if Length(nums)=1 then
    if IsBound(marks[nums[1]]) then Error("duplicate definition"); fi;
    marks[nums[1]] := Comm(marks[j],marks[i]);
  fi;
od;
ok("HWW definitions and powers", Length(data)=151 and Length(marks)=34 and
   ForAll([1..34],i -> IsBound(marks[i]) and marks[i]^5=One(R)));
for j in [2..34] do
  for i in [1..j-1] do
    rhs := One(R);
    for k in tails[j][i] do rhs := rhs*marks[k]; od;
    if Comm(marks[j],marks[i]) <> rhs then Error("HWW mismatch at ",[j,i]); fi;
  od;
od;
# Verify each prefix against nq, without asking the project to collect it.
prefixes := lines("research/burnside-infinity/j2/search/HWW/prefix.csv");;
Remove(prefixes,1);;
checkPrefix := function(n)
  local prefix,cols,exps;
  cols := SplitString(prefixes[n+1],",");
  prefix := W[4][2]{[1..n]};
  if Length(cols)<>36 or Int(cols[1])<>n or cols[2]<>prefix then
    Error("bad J2 prefix at ",n);
  fi;
  exps := List(cols{[3..36]},Int);
  if not ForAll(exps,i->i in [0..4]) or
    Product([1..34],i -> marks[i]^exps[i])<>ev(prefix,a,b)
    then Error("bad J2 coordinates at ",n); fi;
end;;
Perform([0..42],checkPrefix);;
ok("561 HWW pairs and 43 J2 prefixes", Length(prefixes)=43);
if passes <> 24 then Error("incomplete extended replay"); fi;
Print("replay-complete\n");
QUIT;
