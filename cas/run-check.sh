#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")"
# Shared robust gating: gp -q exits 0 even on error() on this build, so gate on the OUTPUT tally.
# (cas-gate.sh is vendored under ../tooling from the formal-verification harness.)
source "$(cd .. && pwd)/tooling/cas-gate.sh"
cas_gate 01_correctness.gp 02_group_structure.gp 03_perfect_secrecy.gp
