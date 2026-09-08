# ciphering — operating rules

This project formalizes the **theory of ciphering**. It applies the `formal-verification` harness's
disciplines to a pure-mathematics domain instead of smart contracts. Read these before adding a
cipher, a proof, or a witness.

## Where work goes (three layers)

- **Reusable, cipher-agnostic theory → `../rocq-proofs/CipherTheory.v`.** Anything that is not
  specific to one cipher (a group/permutation fact, a schedule lemma, an abstract-cipher property)
  belongs in the shared library, where the next cipher inherits it. You have ownership of that repo.
- **Cipher-specific model + proofs → `rocq/<Cipher>.v`.** Instantiate the library; don't re-derive.
- **Numerical witnesses → `cas/NN_<topic>.gp`.** One concern per file, numbered.
- Keep this repo target-free of anything reusable: if you prove the same lemma for the second
  cipher, that is the signal to lift it into `CipherTheory.v`.

## Core disciplines

1. **Cross-confirm (≥2 tools that fail differently).** Every headline property is proven in Rocq
   (holds for all inputs of the modeled object) **and** witnessed in PARI/GP (holds on concrete
   inputs an independent tool computed). Rocq can be vacuously green about the wrong object; CAS
   catches that. Name both in the crosswalk (README) for each property.

2. **A green result is not a proof until you know what it constrained.** Run `Print Assumptions` on
   every headline theorem; it must be *Closed under the global context* (0 axioms) unless an axiom
   is deliberately disclosed in the statement. A theorem that closed suspiciously fast is the prime
   suspect for vacuity — e.g. a `vm_compute; reflexivity` that would pass no matter what the
   definition said. Pin the same concrete case in CAS so the two must agree.

3. **Model the real object.** Integer/modular reality, not a convenient real-number stand-in.
   Truncation, the exact residue convention, the schedule's index arithmetic — model them as they
   are. (This is the lesson the muldiv corpus example teaches: over ℚ a truncation bug is invisible.)
   The CAS witness reproduces the low-level operation (`m26`, floor division) exactly, not the
   idealized math.

4. **State intent-derived properties, not only definitional ones.** "Decrypt inverts encrypt" is
   definitional; "for a short key the cipher reaches only 26^L of 26^n ciphertexts, so it cannot be
   perfectly secret" is intent-derived and is where the *cryptanalytic* content lives. Prove the
   weaknesses, not just the mechanics.

5. **Honest closure (never let a headline outrun its theorem).** Say exactly what a proof
   establishes: symbol-level vs message-level, per-key vs over-all-keys, sampled vs exhaustive. The
   OTP perfect-secrecy story is proven at the symbol level in Rocq and exhaustively at n=2 in CAS —
   state it that way, not as an unqualified "perfect secrecy proven."
   A **new** paper/plan/cut runs harness `lamport-audit` as a review.
   Do not check those writeups into `notes/`. Land the split in Rocq:
   unused `*_open_named`, weaker theorem, `Not [that_open_named]` on
   the subsection comment (`named-skips`). Lamport is not a confirming
   tool.

## Toolchain

- **Rocq 9.1** (`coqc`), stdlib namespace `From Stdlib Require Import`. Build flag
  `-native-compiler no`. The proofs depend on `../rocq-proofs` (`-R ../../rocq-proofs RocqProofs`);
  `rocq/run-check.sh` builds it first.
- **PARI/GP** (`gp`). Gate witnesses through `tooling/cas-gate.sh` — `gp -q` exits 0 even on
  `error()`, so the gate inspects output, not the exit code. Multi-line `for(...)` loops need
  trailing `\` continuations (this build parses a bare newline inside the loop as end-of-input).
- `bash run-check.sh` runs CAS, Rocq, and SMT; each track SKIPs cleanly if its tool is absent.
  `lamport-gate` SKIPs unless a STATUS.yaml still exists (do not add
  one under `notes/`).

## Rocq style (matches rocq-proofs/PROOF_STYLE.md)

- `From Stdlib Require Import`; open `Z_scope`; `(** * *)` / `(** ** *)` section headers.
- Descriptive hypothesis names (`Htext`, `Hlen`, `Hr`), never `H0`/`H1`.
- `Set Default Proof Using "Type"` is the library default — but omit it (with a note) in files whose
  sections carry *hypotheses used selectively*, or a blanket setting attaches unused premises (e.g.
  `0 < p`) to every lemma and spawns spurious side goals downstream. See `CipherTheory.v`'s header.
