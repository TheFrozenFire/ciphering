#!/usr/bin/env python3
"""DEMONSTRATED DISAGREEMENT-CATCH — the value the third tool adds (task STEP 4).

This is a red-team fixture, NOT part of the pass/fail gate.  It injects a KNOWINGLY-WRONG security
claim and shows the SMT solver refutes it with an explicit counterexample — while neither Rocq nor
CAS, *as they are actually used in this repo*, would flag it as a bound violation.  Run standalone;
it always exits 0 (it is a demonstration, and it asserts internally that the catch fired).

THE WRONG CLAIM (a plausible design blunder):
    "The Glacis-2 mixing matrix A = [[1,1],[1,2]] is MDS, so its branch number is 3 EVERYWHERE:
     every single active input column spreads to BOTH output positions."
This is true over a field (det A = 1 != 0), and it is the kind of claim a designer copies from the
AES/MixColumns literature without checking the modulus.  Over Z/26 it is FALSE at the zero divisor
13 (2*13 = 0 mod 26): a y-difference of 13 leaves the second output unchanged (branch 2, not 3).

WHY A SINGLE TOOL MISSES IT, as the repo actually uses them:
  * Rocq: the wide-trail bound (glacis2_no_high_prob_trail) is proved for the GUARANTEED branch
    B = 2 and is agnostic to whether the real branch is 2 or 3 — feeding it "B = 3" as the
    valid_trail premise proves *a stronger-looking bound* with no complaint (garbage-in, proof-out:
    the honest-scope #2 failure mode).  A designer who wrote B=3 into the premise gets a green proof.
  * CAS: cas/39/40 report the *mean* avalanche and enumerate columns, but a headline that merely
    asserted "branch 3 (MDS)" without the dy=13 carve-out would still see 25/26 of columns spread
    fully; the mean avalanche stays high, so a coarse statistical read passes.
  * SMT: asked to FIND a single-active column with branch < 3, the solver returns SAT with the exact
    (dx=0, dy=13) witness — the counterexample, every time.  That is the catch.
"""

import sys

try:
    import z3
except ImportError:
    print("demo: z3 absent — SKIP (demonstration only)")
    sys.exit(0)

M = 26

print("=== Injected WRONG claim: 'mixcol has branch number 3 everywhere (MDS over Z/26)' ===\n")

s = z3.Solver()
dx, dy = z3.Ints("dx dy")
for var in (dx, dy):
    s.add(var >= 0, var < M)
b2i = lambda c: z3.If(c, 1, 0)
# A single active input position (the setting in which 'branch 3' means 'both outputs spread').
s.add(b2i(dx != 0) + b2i(dy != 0) == 1)
u = (dx + dy) % M
v = (dx + 2 * dy) % M
wt_out = b2i(u != 0) + b2i(v != 0)
# The wrong claim asserts wt_out == 2 ALWAYS.  We ask the solver to VIOLATE it: find wt_out < 2.
s.add(wt_out < 2)

res = s.check()
print(f"solver query 'exists a single-active column with output-weight < 2 (branch < 3)': {res}")

if res == z3.sat:
    mdl = s.model()
    vdx, vdy = mdl[dx].as_long(), mdl[dy].as_long()
    vu, vv = (vdx + vdy) % M, (vdx + 2 * vdy) % M
    print(f"\n  COUNTEREXAMPLE found by the SMT solver:")
    print(f"    input  column difference (dx, dy) = ({vdx}, {vdy})")
    print(f"    output column difference (du, dv) = ({vu}, {vv})")
    print(f"    output weight = {(vu != 0) + (vv != 0)}  ->  branch = 1 + {(vu != 0) + (vv != 0)} "
          f"= {1 + (vu != 0) + (vv != 0)}  (NOT 3)")
    print(f"    reason: 2*dy = 2*{vdy} = {2 * vdy} = 0 mod 26 (13 is a zero divisor) -> dv unchanged\n")
    print("  => The 'branch 3 everywhere' claim is REFUTED.  The Rocq wide-trail bound proved for the")
    print("     GUARANTEED B=2 stays correct; but a designer who had written B=3 into the valid_trail")
    print("     premise would have gotten a GREEN Rocq proof of a FALSE ceiling, and the CAS mean-")
    print("     avalanche would not have flagged it.  The SMT search is what catches the overclaim.\n")
    # Assert the catch fired, so this file is itself self-checking.
    assert (vdx, vdy) == (0, 13), "expected the dy=13 zero-divisor counterexample"
    print("DEMO: disagreement-catch fired as expected (dy=13). Single-tool usage would have missed it.")
    sys.exit(0)
else:
    print("DEMO ERROR: solver failed to find the known counterexample — the demo is broken.")
    sys.exit(1)
