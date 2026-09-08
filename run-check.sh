#!/usr/bin/env bash
# Top-level cross-confirmation gate for the ciphering project.
# THREE tracks that FAIL DIFFERENTLY (AGENTS.md #1): CAS (PARI/GP forward computation), Rocq
# (deductive proof), and SMT (z3 constraint/counterexample search over the differential-trail space).
# Each track SKIPs cleanly (exit 0) when its tool is absent, so CI stays green on hosts that only have
# some of them; a present tool that FAILS — or, for SMT, DISAGREES with the other two — exits non-zero.
set -uo pipefail
cd "$(dirname "$0")"

fail=0
echo "===================== CAS (PARI/GP) ====================="
bash cas/run-check.sh || fail=1
echo
echo "===================== Rocq (coqc) ======================="
bash rocq/run-check.sh || fail=1

echo
echo "===================== SMT (z3) =========================="
bash smt/run-check.sh || fail=1
echo
echo "===================== Lamport route STATUS =============="
if [[ -x ../formal-verification/tooling/lamport-gate ]]; then
  bash ../formal-verification/tooling/lamport-gate --root . || fail=1
else
  echo "lamport-gate: harness tooling not found — SKIP"
fi

echo
if [[ $fail -eq 0 ]]; then echo "ciphering: all present tracks OK"; else echo "ciphering: a track FAILED" >&2; exit 1; fi
