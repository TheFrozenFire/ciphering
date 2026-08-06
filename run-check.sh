#!/usr/bin/env bash
# Top-level cross-confirmation gate for the ciphering project.
# Each track SKIPs cleanly (exit 0) when its tool is absent, so CI stays green on hosts that
# only have one of them; a present tool that FAILS exit-codes non-zero.
set -uo pipefail
cd "$(dirname "$0")"

fail=0
echo "===================== CAS (PARI/GP) ====================="
bash cas/run-check.sh || fail=1
echo
echo "===================== Rocq (coqc) ======================="
bash rocq/run-check.sh || fail=1

echo
if [[ $fail -eq 0 ]]; then echo "ciphering: all present tracks OK"; else echo "ciphering: a track FAILED" >&2; exit 1; fi
