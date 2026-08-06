#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")"
COQC="${COQC:-coqc}"
if ! command -v "$COQC" >/dev/null 2>&1; then echo "rocq: coqc not found — SKIP"; exit 0; fi

# The proofs depend on the RocqProofs library (sibling repo ../../rocq-proofs). Build its .vo
# artifacts first so `Require Import RocqProofs.CipherTheory` resolves, then compile ours.
DEP="../../rocq-proofs"
if [[ ! -d "$DEP" ]]; then
  echo "rocq: dependency $DEP not found — clone TheFrozenFire/rocq-proofs beside this repo — SKIP"
  exit 0
fi

fail=0
echo "[rocq] building RocqProofs dependency"
while IFS= read -r f; do
  if ! "$COQC" -R "$DEP" RocqProofs -native-compiler no "$DEP/$f" >/tmp/cip_dep.log 2>&1; then
    echo "  FAIL (dep): $f" >&2; cat /tmp/cip_dep.log >&2; fail=1; break
  fi
done < <(grep -E '\.v$' "$DEP/_CoqProject")

if [[ $fail -eq 0 ]]; then
  while IFS= read -r f; do
    printf '[rocq] %s\n' "$f"
    if ! "$COQC" -R . Ciphering -R "$DEP" RocqProofs -native-compiler no "$f" >/tmp/cip.log 2>&1; then
      echo "  FAIL: $f" >&2; cat /tmp/cip.log >&2; fail=1; break
    fi
  done < <(grep -E '\.v$' _CoqProject)
fi

if [[ $fail -eq 0 ]]; then echo "rocq: compiled"; else exit 1; fi
