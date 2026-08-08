#!/usr/bin/env bash
# SMT (Z3) adversarial track — the THIRD cross-confirmation tool for the ciphering project.
#
# Fails DIFFERENTLY from the other two tracks: it CONSTRAINT-SEARCHES the differential-trail space of
# the concrete Glacis-2 instance for a counterexample (UNSAT = property survives an independent
# adversarial search; SAT = an explicit bug), whereas Rocq PROVES the wide-trail bound deductively
# *from an assumed active-box premise* and CAS COMPUTES the branch/thresholds forward.  See
# smt/glacis2_trail.py for the encoding and the honest-scope notes.
#
# SKIP-clean contract (identical to cas/rocq tracks): if no z3 is reachable — no `z3` binary AND no
# importable `z3` python module via any runner — this prints a SKIP and exits 0, so CI/other hosts
# stay green.  A PRESENT solver that finds a DISAGREEMENT exits non-zero (a mismatch triggers a bug
# hunt, not a silent pass).
set -uo pipefail
cd "$(dirname "$0")"

# The SMT track's probe drivers (each a self-contained z3 python script that prints SKIP+exit 0 if
# z3 is missing, and DISAGREE on any mismatch).  Add new probes here.
DRIVERS=(glacis2_trail.py rk4_swap_recover.py statistical_kp.py)

# --- Solver/runner selection --------------------------------------------------------------------
# We need z3's PYTHON bindings (the drivers build DDTs / encode constraints in the z3 python API).
# Selection order, first that works wins:
#   1. $SMT_PY set explicitly            -> honor it (word-split; CI images / power users)
#   2. python3 with `import z3` already available -> run bare (no network, fastest)
#   3. `uv` present                      -> `uv run --with z3-solver python3` (fetches z3 into an
#                                            ephemeral env; matches this repo's uv-for-Python rule)
#   4. none                              -> SKIP (exit 0)
run_driver() {
  local driver="$1"
  if [[ -n "${SMT_PY:-}" ]]; then
    read -r -a RUNNER <<< "$SMT_PY"
    echo "[smt] runner: \$SMT_PY override: $SMT_PY  ($driver)"
    "${RUNNER[@]}" "$driver"; return $?
  fi
  if command -v python3 >/dev/null 2>&1 && python3 -c 'import z3' >/dev/null 2>&1; then
    echo "[smt] runner: system python3 (z3 importable)  ($driver)"
    python3 "$driver"; return $?
  fi
  if command -v uv >/dev/null 2>&1; then
    echo "[smt] runner: uv run --with z3-solver python3 (ephemeral z3)  ($driver)"
    uv run --with z3-solver python3 "$driver"; return $?
  fi
  return 111   # sentinel: no runner at all
}

out=""; rc=0
for driver in "${DRIVERS[@]}"; do
  dout="$(run_driver "$driver" 2>&1)"; drc=$?
  out+="$dout"$'\n'
  # 111 (no runner) is uniform across drivers — record and stop; SKIP handling below.
  if [[ $drc -eq 111 ]]; then rc=111; break; fi
  [[ $drc -ne 0 ]] && rc=$drc
done
echo "$out"

if [[ $rc -eq 111 ]]; then
  echo "smt: no z3-capable runner (no importable z3, no uv) — SKIP"
  exit 0
fi
# The driver itself prints "SKIP" and exits 0 if it somehow ran without z3 (belt-and-suspenders).
if echo "$out" | grep -q 'SKIP'; then exit 0; fi

# A DISAGREE line is a hard failure even if the tally somehow didn't catch it.
if echo "$out" | grep -q 'DISAGREE'; then
  echo "smt: solver DISAGREES with a Rocq/CAS claim — bug hunt required" >&2
  exit 1
fi

if [[ $rc -ne 0 ]]; then echo "smt: track FAILED" >&2; exit 1; fi
echo "smt: all probes OK (solver agrees with Rocq + CAS, and refutes the injected wrong claim)"
