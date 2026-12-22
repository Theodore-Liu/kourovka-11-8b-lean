# Verification output (2026-12-22, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
    4 ./Kourovka118bLean.lean
   15 ./Solution.lean
   29 ./Kourovka118bLean/Defs.lean
   48 ./Challenge.lean
  268 ./Kourovka118bLean/Basic.lean
  364 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema
schema errors: 0
$ lake build
warning: Challenge.lean:35:8: declaration uses `sorry`
warning: Challenge.lean:43:8: declaration uses `sorry`
Build completed successfully (18262 jobs).
$ ./scripts/verify-comparator.sh
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Kourovka118bLean/Basic.lean: rc=0
  #print axioms Kourovka.«11.8b».Check.irr_equiv_blocks: [propext, Classical.choice, Quot.sound]
  #print axioms Kourovka.«11.8b».Check.sameDegrees_iff_algEquiv: [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Kourovka.«11.8b».irr_equiv_blocks := @Kourovka.«11.8b».Check.irr_equiv_blocks
  checked: example : type_of% @Kourovka.«11.8b».sameDegrees_iff_algEquiv := @Kourovka.«11.8b».Check.sameDegrees_iff_algEquiv
UPSTREAM CHECK PASS
```
