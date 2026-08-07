# Prover-in-the-loop generative cipher design (task #46 / ciphering vision #5)

This note documents the project's first **generative** use of the verified theory: instead of
proving a *given* cipher broken or strong, we turn the THEORY.md §8 design **checklist** into
machine-checkable predicates and run a **search loop** that proposes candidate constructions and lets
Rocq + PARI/GP **accept or refute** them. The prover is in the loop — the loop cannot accept a
construction the prover refutes.

Backing:
- Decidable predicates + corpus score theorems (0-axiom): `rocq/theory/DesignConstraints.v`
  (namespace `Ciphering.theory.DesignConstraints`).
- Generator + search driver (Python via `uv`): `scripts/generate_search.py`.
- Independent numeric cross-confirmation (20/20 checks): `cas/45_generative.gp`.
- Reused theory: `rocq-proofs/DifferentialCryptanalysis.v` (`du`, `lin_best`, `affine_du_max`,
  `sq_du_26`), `rocq/theory/Glacis2.v` (`mixcol_branch_two`, the branch≥2 mixing layer),
  `rocq/theory/DiffCryptDemo.v` (the corpus S-box DU/lin_best numbers), `rocq/Glacis.v` (`sbox8`,
  the branch-1 permutation `diff8`).

---

## 1. The §8 checklist as decidable predicates

THEORY.md §8 states "a checklist for a new cipher, every item a theorem it must escape." Each item is
turned into a **boolean score** — computable by `vm_compute` in Rocq, recomputable in PARI/GP and
Python — over a candidate cipher's components.

| §8 item | Predicate (in `DesignConstraints.v`) | Meaning | Backing theorem |
|---|---|---|---|
| (1) confusion nonlinear | `sbox_nonlinear m f := du m f <? m` | DU below the affine ceiling `m` | `affine_du_max`, `sq_even_du_max` |
| (1) confusion linear-resistant | `sbox_lin_resistant m f := lin_best m f <? m` | no perfect affine approximation | `affine_lin_best_max` |
| (1) composite | `confusion_ok m f := sbox_nonlinear && sbox_lin_resistant` | both faces | — |
| (2) diffusion branch ≥ 2 | `mixing_spreads layer base := 2 <=? spread_count layer base` | one active input reaches ≥ 2 outputs | `mixcol_branch_two` |
| (4) keystream not public-linear | `keystream_ok k` (`KeyedFeedback`→true) | keyed feedback, not a public LFG/LFSR | `lfg_raw_linear` (Keystream.v) |
| (5) Shannon position | `perfectly_secret_possible key msg := key >=? msg` | honest `|K| ≥ |M|` declaration | `shannon_short_key_not_secret` |
| composite verdict | `candidate_accept m sbox layer probe ks` | (1) ∧ (2) ∧ (4) | — |

`spread_count layer base` flips input position 0 (`+1 mod 26`) and counts how many **output**
positions of the layer change — the one-symbol avalanche. A branch-1 permutation moves the single
active symbol to exactly one output (`spread = 1`); the branch≥2 MixColumns layer reaches two
(`spread = 2`, the decidable shadow of `mixcol_branch_two`). Constraint (3) — compose + iterate — is
the SPN round structure already discharged by `glacis2_roundtrip` plus the wide-trail bound (§18), so
it is inherited, not re-gated here.

The link to the theorems is not coincidental: `sbox_nonlinear_iff_du_below` proves
`sbox_nonlinear m f = true ↔ has_du_below m f`, so a `= true` score **is** a `has_du_below`
certificate.

## 2. The corpus score theorems (each a machine-checked `= true`/`= false`, 0-axiom)

Every headline below is proven by `vm_compute; reflexivity` and confirmed *Closed under the global
context* (0 axioms):

```
sbox8_nonlinear_true          : sbox_nonlinear 26 sbox8_fn        = true    (DU = 5  < 26)
kwperm_nonlinear_true         : sbox_nonlinear 26 kwperm_fn       = true    (DU = 10 < 26)
sq26_nonlinear_false          : sbox_nonlinear 26 (sq_sbox 26)    = false   (DU = 26, even-modulus collapse)
affine_nonlinear_false        : sbox_nonlinear 26 (affine_sbox 26 5 3) = false  (DU = 26, affine ceiling)
sbox8_lin_resistant_true      : sbox_lin_resistant 26 sbox8_fn    = true    (lin_best = 16 < 26)
affine_lin_resistant_false    : sbox_lin_resistant 26 (affine_sbox 26 5 3) = false  (lin_best = 26)
mix_layer_spreads_true        : mixing_spreads mix_layer  probe8  = true    (spread = 2)
perm_layer_spreads_false      : mixing_spreads perm_layer probe8  = false   (spread = 1)
glacis2_candidate_accepted    : candidate_accept 26 sbox8_fn  mix_layer  probe8 KeyedFeedback = true
kwperm_candidate_accepted     : candidate_accept 26 kwperm_fn mix_layer  probe8 KeyedFeedback = true
perm_diffusion_candidate_refuted   : candidate_accept 26 sbox8_fn perm_layer probe8 KeyedFeedback = false
public_keystream_candidate_refuted : candidate_accept 26 sbox8_fn mix_layer probe8 PublicLinear  = false
sq26_candidate_refuted        : candidate_accept 26 (sq_sbox 26)        mix_layer probe8 KeyedFeedback = false
affine_candidate_refuted      : candidate_accept 26 (affine_sbox 26 5 3) mix_layer probe8 KeyedFeedback = false
```

The `mixing_branch_ge2_guarantee` theorem re-exports `mixcol_branch_two` at the constraint level, so
the one-round `spread = 2` probe is explicitly tied to a proved-for-*all*-differences branch fact.

## 3. The candidate space (bounds and caps)

The generator (`scripts/generate_search.py`) enumerates the Cartesian product:

| Axis | Values | Rocq mirror |
|---|---|---|
| S-box | `sbox8`, `kwperm`, `affine 5x+3`, `x²`, `identity` | `sbox8_fn`, `kwperm_fn`, `affine_sbox`, `sq_sbox` |
| mixing | `mixcol` (MixColumns), `permute` (position permutation `diff8`) | `mix_layer`, `perm_layer` |
| keystream | `KeyedFeedback`, `PublicLinear` | `keystream_kind` |
| round count | 4, 28 | full-diffusion R=4 / 2⁻⁶⁴-trail R=28 |

**Space size: 5 × 2 × 2 × 2 = 40 candidates.** This is deliberately small — a proof-of-concept of the
*methodology*, not an exhaustive S-box search. **Coverage cap: 200** (logged explicitly); the full
40-candidate space is under the cap, so **no truncation occurs** (the driver prints
`NOT capped — full space searched`). Any future enlargement past 200 is truncated *and logged*, never
silently.

## 4. The accept / refute log

Running `uv run scripts/generate_search.py` (log at the job tmp dir `search_log.txt`):

- **40 candidates considered, 4 accepted, 36 refuted.**

**Validation — the loop rediscovers the corpus's KNOWN failures:**

- **Branch-1 permutation** (no avalanche): every `permute`-mixing candidate is refuted — `spread = 1`,
  one active input reaches exactly one output. Rediscovers Glacis's diffusion failure (THEORY §7/§17);
  Rocq `perm_layer_spreads_false`.
- **Even-modulus x² collapse**: every `x²` candidate is refuted — `DU(x² mod 26) = 26 = m` (at `dx=13`,
  `2·13 = 0 mod 26`). Rediscovers THEORY §11's honest surprise; Rocq `sq26_nonlinear_false` (backed by
  `sq_even_du_max`).
- **Affine ceiling**: every `affine 5x+3` / `identity` candidate is refuted — `DU = 26 = m`. Rocq
  `affine_nonlinear_false` (backed by `affine_du_max`).
- Every `PublicLinear`-keystream candidate is refuted (linear state, solvable from output).

**Accepted non-trivial constructions (each with a real certificate):**

- `sbox8 + mixcol + KeyedFeedback` (at R ∈ {4, 28}): nonlinear S-box (DU = 5 < 26) **+** branch≥2
  MixColumns (spread = 2) **+** keyed feedback. Certificate: Rocq `glacis2_candidate_accepted = true`.
  This is exactly **Glacis-2** — the §8 "computer track" construction, whose round-trip
  (`glacis2_roundtrip`) and single-trail wide-trail bound (`glacis2_28_rounds_trail_bound`, R=28) are
  already proven.
- `kwperm + mixcol + KeyedFeedback` (at R ∈ {4, 28}): a *second* accepted design (keyed-lookup
  alphabet, DU = 10 < 26), showing the loop accepts a **family**, not one hard-coded point.
  Certificate: Rocq `kwperm_candidate_accepted = true`.

The driver asserts its own invariants and aborts loudly if any breaks: ≥1 acceptance, and all three
known failures (branch-1 perm, x²/even-m, affine) rejected.

## 5. Cross-confirmation (CLAUDE.md #1)

Three independent implementations of the same scores agree value-for-value:

| Score | Rocq (`vm_compute`) | Python (`generate_search.py`) | PARI/GP (`cas/45`) |
|---|---|---|---|
| DU(sbox8) | 5 | 5 | 5 |
| DU(kwperm) | 10 | 10 | 10 |
| DU(x² mod 26) | 26 | 26 | 26 |
| DU(affine 5x+3) | 26 | 26 | 26 |
| lin_best(sbox8) | 16 | 16 | 16 |
| spread(mixcol) | 2 | 2 | 2 |
| spread(permute) | 1 | 1 | 1 |

`cas/45_generative.gp` ends with a validation tally (`3/3 known failures rediscovered, 2 accepted`)
and `if(fail>0, error(...))`; it reports **20 ok, 0 fail**.

## 6. Honest scope / limits

- **Bounded space.** 40 candidates over 5 S-boxes × 2 mixing layers × 2 keystream kinds × 2 round
  counts. This demonstrates the *methodology* (prover as accept/refute oracle in a generative loop);
  it is not an exhaustive S-box or matrix search.
- **Single-number proxy metrics.** `sbox_nonlinear` is a first-order **DU threshold** (the
  differential surface); `mixing_spreads` is a **one-round single-position** avalanche probe (the
  branch-number surface); the keystream and Shannon checks are declared flags, not dynamic
  seed-recovery / secrecy tests. A `candidate_accept = true` is a **necessary** condition — it
  rediscovers *every* known failure and admits Glacis-2 — **not a security proof**. The differential
  *effect* (sum over trails), the linear *hull*, related-key / structural / algebraic attacks, and the
  exact Fourier linearity are all out of model (see the wide-trail bound's honest scope, THEORY §18).
- **The accepted design's strength is the strength already proven for it**, no more: Glacis-2's
  single-characteristic wide-trail ceiling (§18), not an unconditional security claim.
