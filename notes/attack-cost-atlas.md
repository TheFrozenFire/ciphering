# The Formally-Verified Attack-Cost Atlas

A verified map of the classical cipher-space this project has modeled, ordered by *proven* attack
cost. Every cipher is placed as a point in a four-dimensional coordinate system — one axis per
attack class — and the ciphers are related by a machine-checked **dominance partial order**. Each
coordinate cites the theorem (or CAS witness) that pins it, and carries an honest **bound flag**
(`Exact` / `LowerBound` / `UpperBound`) recording whether the number is the true cost, a floor, or
a ceiling.

- Rocq schema + partial order + dominance chains: `rocq/theory/AttackCostAtlas.v`
  (namespace `Ciphering.theory.AttackCostAtlas`), 0-axiom.
- CAS cross-confirmation of the numeric coordinates: `cas/43_atlas.gp` (22/22 ok).
- Underlying theorems live in the sibling theory files cited per row below.

## The four axes (attack classes)

| Axis | Meaning | Cost measure | Bigger = |
|---|---|---|---|
| **co** (ciphertext-only) | Cribs still needed after ciphertext alone | # known-plaintext cribs; **0 = broken ciphertext-only** | harder ciphertext-only |
| **kp** (known-plaintext) | Cribs to recover the key | # plaintext-ciphertext cribs | key resists KP longer |
| **ks** (brute-force keyspace) | Exhaustive-search cost | `log2(|K|)` in **bits** | bigger key space |
| **trail** (differential-trail) | Wide-trail single-characteristic exponent | `B · floor(R/2)` active S-boxes | lower single-trail ceiling |

The scale is **ordinal** (it ranks the ciphers); the axes are not claimed to be in the same
physical unit. Dominance compares axis-by-axis, so the ordinal reading is what matters.

## The atlas table

Coordinates are `(value, flag)`. `E` = `Exact`, `L` = `LowerBound`, `U` = `UpperBound`.

| Cipher | co | kp | ks (bits) | trail | Pinned by (file · theorem) |
|---|---|---|---|---|---|
| **Caesar** | 0 `E` | 1 `U` | 4 `E` | 0 `E` | `Secrecy.caesar_not_perfectly_secret`; ks = log2 26 (Confusion, shift group Z/26) |
| **Substitution** (mono) | 0 `E` | 1 `U` | 88 `L` | 0 `E` | `Confusion.subst_histogram_multiset_preserved` (freq. leak); ks = log2(26!) |
| **Affine** | 0 `E` | 2 `E` | 8 `E` | 0 `E` | `Cryptanalysis.affine_kpa_instance` / lib `affine_key_determined`; `Confusion.affine_group_order` = 312 |
| **Rimekey v1** | 0 `E` | 0 `E` | 9 `E` | 0 `E` | `HandCipher.rimekey_v1_broken`, `StreamSecurity.public_keystream_broken`; ks = log2(26²) primer |
| **Rimekey2** | 1 `L` | 26 `L` | 88 `L` | 0 `E` | `Rimekey2.rimekey2_defeats_keyless_attack`, `rimekey2_key_distinguishes_at_zero`; kp ~26 from cas/36 |
| **Rimekey non-affine** | 1 `L` | 26 `L` | 88 `L` | 0 `E` | `RimekeyNL.pi_quad_not_affine`, `quad_not_two_crib_determined` (affine 2-crib shortcut closed) |
| **Rimekey bigram** | 1 `L` | 676 `L` | 88 `L` | 0 `E` | `RimekeyNL.rimekey3_feedback_not_through_sum`; kp ~676 pairs from cas/36 |
| **Rimekey4 additive** | 0 `E` | 0 `E` | 9 `E` | 0 `E` | `Rimekey4Cryptanalysis.rimekey4_additive_unwinds` (keyless recovery); coincides with v1 (`rimekey4_add_coincides_v1`) |
| **Rimekey4 nonlinear** | 1 `L` | 677 `L` | 88 `L` | 0 `E` | `Rimekey4Cryptanalysis.rimekey4_nonlinear_resists_additive_attack`; kp > 676 (`rimekey4_nl_dominates_bigram`); cas/48 |
| **Rimekey L-gram (L=3)** | 1 `L` | 17576 `L` | 88 `L` | 0 `E` | `RimekeyLgram.lgram_kp_ceiling`, `lgram_code_injective` (26³ distinct-trigram ceiling); `rimekey_lgram_dominates_bigram` / `_rimekey4_nl`; cas/51 |
| **Glacis-2 (R=10)** | 1 `L` | 1 `L` | 88 `L` | 10 `L` | `Glacis2Bound.glacis2_no_high_prob_trail`; trail = 2·floor(10/2) |
| **Glacis-2 (R=28)** | 1 `L` | 1 `L` | 88 `L` | 28 `L` | `Glacis2Bound.glacis2_trail_below_2pow64` → (5/26)²⁸ < 2⁻⁶⁴; trail = 2·floor(28/2) |

Keyspace bits are `round(log2|K|)`: 26 → 4.70 (coord 4, floor), 312 → 8.29 (coord 8), 676 → 9.40
(coord 9), 26! → 88.38 (coord 88). All cross-confirmed in `cas/43_atlas.gp`.

## The dominance partial order (Hasse-diagram summary)

`A ▷ B` (A **dominates** B) means A's cost is ≥ B's on **every** axis and strictly greater on at
least one. Proven as a strict partial order (irreflexive, transitive, asymmetric) in
`AttackCostAtlas.v` (`dominates_irrefl` / `dominates_trans` / `dominates_asym`), all 0-axiom.

**Chain 1 — the Rimekey crib-cost ladder** (matches `cas/36_rimekey_attackcost.gp`):

```
                    Rimekey bigram          (kp 676)
                          ▲
                          │ bigram_dominates_rimekey2  (kp 26→676)
                          │
                     Rimekey2               (kp 26, co 0→1, ks 9→88)
                          ▲
                          │ rimekey2_dominates_v1
                          │
                     Rimekey v1             (co 0, kp 0, ks 9)

   Affine (kp 2) ──▶ Rimekey non-affine (kp 26)   [rimekey_nonaff_dominates_affine]
                              ▲
                              │ bigram_dominates_nonaff  (kp 26→676)
                              │
                       Rimekey bigram
```

- `rimekey2_dominates_v1`, `bigram_dominates_rimekey2`, and the transitive `bigram_dominates_v1`.
- `rimekey_nonaff_dominates_affine` (the non-affine rung raises the affine special case's 2-crib
  bar to the full ~26 monoalphabetic bar — the "affine shortcut closed" link), and
  `bigram_dominates_nonaff`.

**Chain 1b — the Rimekey4 self-modifying-alphabet verdict** (task #11):

```
   Rimekey4 nonlinear   (kp 677 — top of the KP ladder)
        ▲
        │ rimekey4_nl_dominates_bigram   (kp 676→677; cribs stop pooling into ANY fixed table)
        │
   Rimekey bigram        (kp 676)
        ⋮
   Rimekey v1  ≡  Rimekey4 additive   (co 0, kp 0 — IDENTICAL: rimekey4_add_coincides_v1)
```

- **Additive Rimekey4 UNWINDS.** The strip-slide accumulates a *public*, ciphertext-computable
  offset `acc = Σ past feedbacks`, so the effective shift `k_i = (s_i + acc_i) mod 26` is a public
  function of the ciphertext — a keyless recovery (`rimekey4_additive_unwinds`) inverts it past the
  primer with **zero cribs**. Its coordinates *coincide* with Rimekey v1
  (`rimekey4_add_coincides_v1`); neither dominates the other (`rimekey4_add_not_dominates_v1` /
  `v1_not_dominates_rimekey4_add`). The additive self-modification adds **no** attack resistance —
  it does not even reach Rimekey2's wall. cas/48 confirms 0 mismatches / 3000 keyless trials, and
  that subtracting the public accumulator removes all crib-pool conflicts (→ 0).
- **Nonlinear (swap) Rimekey4 DOMINATES the bigram** on the KP axis (`rimekey4_nl_dominates_bigram`,
  kp 676→677 `LowerBound`): the swap table is a message-history-dependent permutation with no public
  accumulator, so the linear strip-off *fails* (`rimekey4_nonlinear_resists_additive_attack`) and
  cribs no longer pool into any fixed 26- or 676-entry table (cas/48: ~60 irreducible same-feedback
  conflicts / length-100, vs 0 removable for additive). By transitivity it dominates the whole lower
  ladder (`rimekey4_nl_dominates_rimekey2`). It is **incomparable to Glacis-2**
  (`glacis2_rimekey4_nl_incomparable`), just as the bigram was — the widest KP bar of any hand
  cipher here, but no differential guarantee. **Honest ceiling:** kp = 677 is a `LowerBound` meaning
  "> 676, shortcuts closed," *not* an exact super-676 crib count — a wider KP gap, not
  computer-strength; and it is paid for with a lost error window (carried on the frontier).

**Chain 1c — the L-gram bounded-window family** (task #14): the L-gram keys the shift on the last
`L` ciphertext letters via `L` nested strip lookups (`RimekeyLgram.v`). **L=2 IS the bigram**
(`rimekey_lgram_L2_is_bigram`); L>2 widens the *bounded* feedback window, raising the
known-plaintext bar to the distinct-`L`-gram ceiling `26^L` (`lgram_kp_ceiling`,
`lgram_code_injective` — the `L`-tuple generalization of `pair_code_injective`). We place L=3:
kp = `26³ = 17576`, and prove `rimekey_lgram_dominates_bigram` (kp 676→17576) and, transitively,
`rimekey_lgram_dominates_rimekey2`. Crucially it also **dominates Rimekey4-nonlinear** on this map
(`rimekey_lgram_dominates_rimekey4_nl`, kp 677→17576) — *and* it does so while keeping a **bounded**
error window `L+1`, unlike Rimekey4 (that clean-frontier fact lives on `EffortSecurityFrontier.v`,
§10). **Honest ceiling:** `26^L` is the *distinct-L-gram* count; the *full* `26^L` needs a
*spreading* `pi` (`lgram_spread_condition`). A weak `pi` pools grams below the ceiling — proven
concretely by `lgram_weak_pi_collides` (swap01 folds two distinct trigrams to one shift), so kp is
flagged `LowerBound`, never `Exact`. cas/51 measures the distinct-`L`-gram counts and the bounded
window.

**Chain 2 — the Glacis-2 differential progression** (on the `trail` axis, other axes tied):

```
   Glacis-2 R=28   (trail 28)
        ▲
        │ glacis2_r28_dominates_r10   (trail 10→28, monotone in R)
        │
   Glacis-2 R=10   (trail 10)
```

- `glacis2_r28_dominates_r10`; the exponent monotonicity is
  `Glacis2Bound.ceiling_exponent_monotone`.

**Cross-family placements (proven):**

- `glacis2_r28_dominates_caesar` — Glacis-2 beats Caesar (ks 4→88, trail 0→28 strictly up).
- `glacis2_r28_dominates_substitution` — beats monoalphabetic substitution (co 0→1, trail 0→28 up;
  ks tied at 88).

**Proven INCOMPARABILITY (the honest ceiling):**

- `glacis2_bigram_incomparable` — Glacis-2 (R=28) and the **bigram hand cipher** do **not**
  dominate each other. Glacis-2 wins the differential axis (trail 28 vs 0); the bigram hand cipher
  wins the *modeled* known-plaintext-crib axis (kp 676 vs 1). They are genuinely incomparable in
  the partial order. This is proven deliberately so the atlas cannot silently over-rank Glacis-2 as
  "the strongest everywhere" — it is the strongest on *differential resistance*, which is a
  different guarantee than a large hand-cipher crib bar.

## Honest gaps — what is proven vs empirical vs one-sided

The atlas is a bookkeeping layer; its guarantees are exactly those of the cited theorems. Per axis:

| Coordinate | Status | Why |
|---|---|---|
| co = 0 (Caesar, subst, affine, v1) | **Proven `Exact`** | Broken ciphertext-only by a closed theorem (freq. leak, public keystream). |
| kp = 2 (affine) | **Proven `Exact`** | `affine_key_determined` / `affine_kpa_instance` — exactly two cribs. |
| kp = 0 (v1) | **Proven `Exact`** | `rimekey_v1_broken` — ciphertext already suffices. |
| ks = 4, 8, 9 (Caesar, affine, v1) | **Proven `Exact`** | Group orders 26, 312, 26² are Rocq theorems; log2 in cas/43. |
| kp = 1 / co = 1 (Caesar/subst KP, Rimekey/Glacis co) | **`Upper`/`Lower`, one-sided** | "at most one crib" / "at least one crib now" — direction is known, exact value is not. |
| kp = 26 (Rimekey2, non-affine) | **CAS-empirical `LowerBound`** | ~26 is the coupon-collector mean from `cas/36`; Rocq proves the monoalphabetic *structure* (`rimekey2_defeats_keyless_attack`), not the exact 26. |
| kp = 676 (bigram) | **CAS-empirical `LowerBound`** | Rocq proves the feedback does not factor through the sum (`rimekey3_feedback_not_through_sum`); the ~676 pair count is measured in `cas/36`. |
| co = 0 / kp = 0 (Rimekey4 additive) | **Proven `Exact`** | `rimekey4_additive_unwinds` — a keyless recovery inverts the additive family past the primer (the accumulator is public); it coincides with v1. |
| kp = 677 (Rimekey4 nonlinear) | **`LowerBound`, "> 676, shortcuts closed"** | Rocq proves the linear strip-off *fails* (`rimekey4_nonlinear_resists_additive_attack`); the "cribs do not pool into any fixed table" claim is measured in `cas/48` (irreducible same-feedback conflicts). The 677 encodes "strictly past the bigram ceiling," **not** an exact crib count. |
| kp = 17576 (L-gram, L=3) | **`LowerBound`, distinct-`L`-gram ceiling** | Rocq proves the `L`-gram code is **injective** on residue `L`-tuples (`lgram_code_injective`, `lgram_kp_ceiling`), so cribs must cover distinct ciphertext `L`-grams — ceiling `26^L`. The *full* `26^L` needs a **spreading** `pi` (`lgram_spread_condition`); a weak `pi` collides grams (`lgram_weak_pi_collides`), so 17576 is the *ceiling*, not a guaranteed exact count. cas/51 measures the distinct-gram count. |
| ks = 88 (26! alphabets) | **`LowerBound`, log-approx** | log2(26!) ≈ 88.38; the *keyspace-distinguishes* structure is proven (`key_distinguishes`), the bit count is arithmetic (cas/43). |
| trail = 10, 28 (Glacis-2) | **Proven `LowerBound`, single-characteristic** | `glacis2_no_high_prob_trail` bounds each **trail** individually — **not** the differential (which sums trails, the "differential effect"), and the R=28 → 2⁻⁶⁴ point is pinned by `vm_compute`. See `Glacis2Bound.v`'s HONEST SCOPE header. |
| trail = 0 (all classical) | **Honest "unmodeled"** | Absence of a *proven* differential guarantee — **not** a proof of weakness. |

Two structural caveats that apply across the atlas:

1. **The `trail` axis exists only for Glacis-2.** Every classical/hand cipher sits at `trail = 0`,
   which correctly reads as "no differential-trail resistance is *proven* here," not "differentially
   broken." This is why Glacis-2 dominates several classical ciphers but is *incomparable* to the
   strongest hand cipher rather than dominating it.

2. **The kp coordinates for the Rimekey family above v1 are CAS-derived counts.** The Rocq layer
   proves the *qualitative* jumps (ciphertext-only defeated; affine shortcut closed; feedback is
   2-D not 1-D); the *quantitative* crib bars (~26, ~676) are the empirical numbers from
   `cas/36_rimekey_attackcost.gp`, carried as `LowerBound` flags, never `Exact`.
