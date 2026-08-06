# ciphering

What is the actual mathematical structure that makes a cipher a cipher — and can we formalize
it well enough to *build a new one on purpose*?

This repo is a laboratory for the **theory of ciphering**, developed the way you'd verify a
smart contract: every claim that matters is machine-checked, and checked by **two tools that fail
differently** so that agreement between them is evidence rather than an artifact of one setup. We
start with the Vigenère cipher — old, breakable, completely understood — because it is the
smallest example that already contains the whole algebraic skeleton: a keyed family of
permutations of a message space, closed under composition, with a group of keys acting by
translation. Once that skeleton is formal, we add more ciphers, factor out what they share, and
use the shared structure as the design surface for a novel scheme.

## The method: cross-confirmation across independent tools

| Tool | Proves | Fails differently because |
|------|--------|---------------------------|
| **Rocq** (Coq 9.1) | Theorems about a Gallina model — for *all* inputs | deductive; a wrong model still proves cleanly |
| **CAS** (PARI/GP) | Concrete numerical witnesses on sampled/exhaustive inputs | third-party arithmetic; catches a wrong model, proves nothing universal |

A property is only "understood" here when Rocq proves it in general **and** a PARI/GP witness pins
it on concrete numbers. The Rocq side proves *the property holds for the modeled object*; the CAS
side is insurance that *the modeled object is the right object* (the failure mode a single tool
cannot catch). See [`THEORY.md`](THEORY.md) for the mathematics and [`CLAUDE.md`](CLAUDE.md) for
the working discipline.

## Layered across three repos

The reusable mathematics lives in a shared library; this repo holds only the Vigenère-specific
instantiation and its witnesses.

- **[`rocq-proofs`](https://github.com/TheFrozenFire/rocq-proofs)** — `CipherTheory.v`: the
  reusable, cipher-agnostic algebra (abstract cipher, abelian-group translation, modular/stream
  shift). This is where the *generalizable* theory accumulates.
- **`ciphering`** (this repo) — `rocq/Vigenere.v` instantiates the library's schedule-stream
  cipher; `cas/*.gp` are the numerical witnesses.
- **[`formal-verification`](https://github.com/TheFrozenFire/formal-verification)** — the harness
  whose methodology (cross-confirm, no-vacuity, honest closure) this project applies and extends.

## What's proven so far (Vigenère)

The key insight is that **Caesar, Vigenère, and the one-time pad are one definition** — a
`StreamShiftCipher` over `Z/26Z` driven by a per-position *key schedule* `nat -> Z`. Caesar is the
constant schedule, Vigenère the periodic schedule `i ↦ key[i mod L]`, the OTP the full-length
used-once schedule. Instantiating the schedule inherits every theorem below.

| Property | Rocq (`rocq/Vigenere.v`) | CAS (`cas/`) |
|----------|--------------------------|--------------|
| **Correctness** — decrypt ∘ encrypt = id | `vig_roundtrip` | `01_correctness.gp` (test vector + 500 random) |
| **Textbook vector** — ATTACKATDAWN/LEMON → LXFOPVEFRNHR | `vig_test_vector` (by `vm_compute`) | `01_correctness.gp` |
| **Caesar = period-1** | `vig_caesar` | `02_group_structure.gp` |
| **Key composition is a homomorphism** — `E_{k2}∘E_{k1} = E_{k1+k2}` | `vig_key_hom` | `02_group_structure.gp` |
| **Identity / inverse keys** — `E_0 = id`, `D_k = E_{-k}` | `CipherTheory.translation_id / _dec_is_enc_neg` | `02_group_structure.gp` |
| **Cyclic group `Z_26`** — shift order 26, 26 distinct shifts | (via `translation_hom`) | `02_group_structure.gp` |
| **OTP key uniqueness / perfect secrecy** | `otp_symbol_key` (+ `translation_key_unique`) | `03_perfect_secrecy.gp` (exhaustive at n=2) |

All Rocq theorems close under the global context — **0 axioms** (`Print Assumptions`).

## Run it

```sh
bash run-check.sh          # CAS (gp) + Rocq (coqc) — each SKIPs cleanly if its tool is absent
```

Requires PARI/GP (`gp`) for the CAS track and Rocq 9.1 (`coqc`) for the proofs. The Rocq track
builds the sibling `../rocq-proofs` library automatically; clone it beside this repo:

```sh
git clone https://github.com/TheFrozenFire/rocq-proofs   # beside ciphering/
```

## Where this is going

1. **More ciphers, same skeleton.** Add other classical schemes (affine, Hill, autokey,
   substitution) and prove each against the library — each one either instantiates the existing
   abstraction or forces us to generalize it.
2. **Factor the shared theory.** Push whatever recurs up into `rocq-proofs/CipherTheory.v`. The
   goal is a small, sharp axiomatization of "cipher" with the classical schemes as instances and
   the cryptanalytic weaknesses (frequency structure, key-period recovery) stated as theorems.
3. **Design a novel scheme on the formal surface.** Once the mechanics are understood formally,
   build a new cipher whose security properties are *stated and proven in the same framework*
   from the start — the payoff of having the theory before the construction.
