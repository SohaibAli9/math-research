# Optional independent data from the GAP Small Groups library.
# Run with: gap -r -A -q -T crosscheck.g > groups.jsonl
# The Python proof does not read this file or need GAP.
if LoadPackage("smallgrp") <> true then Error("SmallGrp required"); fi;
SizeScreen([4096, 24]);;
Crosscheck := function()
    local n, i, g, k, p, normal, s, rows, a, b, subgroups, test9,
          kernels, checked, v, line, next;
    checked := 0;
    for n in [1,3..1999] do
        if not SmallGroupsAvailable(n) then continue; fi;
        for i in [1..NumberSmallGroups(n)] do
            g := SmallGroup(n,i);
            k := NrConjugacyClasses(g);
            normal := [];
            for p in Set(FactorsInt(n)) do
                if p = 1 then continue; fi;
                s := SylowSubgroup(g,p);
                if IsNormal(g,s) then Add(normal,p); fi;
            od;
            test9 := n = 729 and k < 729 and
                     Exponent(FactorGroup(g,DerivedSubgroup(g))) mod 9 = 0;
            rows := [];
            if (n <= 300 and k < n) or test9 then
                subgroups := NormalSubgroups(g);
                kernels := Filtered(subgroups, x ->
                    Index(g,x) > 1 and IsCyclic(FactorGroup(g,x)));
                for a in kernels do
                    AddSet(rows,[Index(g,a),NrConjugacyClasses(a)]);
                od;
                if test9 then
                    for a in Filtered(kernels, x -> Index(g,x)=3) do
                        for b in Filtered(kernels, x -> Index(g,x)=9) do
                            v := Intersection(a,b);
                            next := k + 6*NrConjugacyClasses(a) +
                                2*NrConjugacyClasses(b) +
                                324/Index(g,v)*NrConjugacyClasses(v);
                            if next = 1025 then Error("729 residual hit"); fi;
                            checked := checked+1;
                        od;
                    od;
                fi;
            fi;
            line := [n,i,k,normal,rows];
            Print(line,"\n");
        od;
    od;
    Print("[0,",checked,"]\n");
end;;
Crosscheck();;
QUIT;
