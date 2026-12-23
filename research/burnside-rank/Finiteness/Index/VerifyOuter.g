# codex-2f29. By the indexcount subagent. GAP 4, run with assertions.
it := SimpleGroupsIterator(1,75620);;
bad := [];;
while not IsDoneIterator(it) do
    S := NextIterator(it);
    if not IsAbelian(S) then
        outer := Size(AutomorphismGroup(S))/Size(S);
        if outer mod 5 = 0 then
            Print("Order ", Size(S), ", outer order ", outer, "\n");
            Add(bad, [Size(S),outer]);
            if outer mod 25 = 0 or Size(S) mod 5 = 0 then
                Error("Unexpected outer action");
            fi;
        fi;
    fi;
od;
if bad <> [[32736,5]] then Error("Unexpected simple list"); fi;
Print("Out5 test passed\n");
QUIT;
