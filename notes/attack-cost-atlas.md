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
| **Rimekey4 nonlinear** | 1 `L` | 26 `E` | 88 `L` | 0 `E` | **UNWINDS (task #16):** swap schedule is PUBLIC (keyed on feedback, not read-off), so cribs recover the STARTING alphabet entrywise — kp = 26, same as Rimekey2, NOT 677. `Rimekey4Attack.rk4_swap_state_recovery`, `rk4_swap_crib_reads_alph0_entry`; `bigram_dominates_rimekey4_nl`; cas/53; smt/rk4_swap_recover.py |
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

**Chain 1b — the Rimekey4 self-modifying-alphabet verdict** (task #11, CORRECTED by task #16):

```
   Rimekey bigram        (kp 676)
        ▲
        │ bigram_dominates_rimekey4_nl   (kp 676 > 26; swap schedule is PUBLIC — cribs POOL entrywise)
        │
   Rimekey4 nonlinear  ≡  Rimekey2   (kp 26 — UNWOUND: rimekey4_nl_coincides_rimekey2)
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
- **Nonlinear (swap) Rimekey4 UNWINDS too** (task #16, the honest correction to the former
  `kp = 677` placeholder). The linear strip-off that unwinds *additive* does fail on swap
  (`rimekey4_nonlinear_resists_additive_attack`) — but that never proved a super-676 lower bound; it
  was only "no *fixed* table closes." The decisive structural fact: `adv_swap` transposes strip cells
  at indices `(s, s+1)` where **`s` is the PUBLIC feedback**, not the secret read-off `k`. So the
  entire transposition schedule is ciphertext-derived — the attacker replays it keyless
  (`Rimekey4Attack.rk4_swap_state_recovery`, `swap_tables_track_dec`) — and each crib reads one entry
  of the fixed STARTING alphabet at a public index (`rk4_swap_crib_reads_alph0_entry`). Cribs
  therefore **pool entrywise into the 26-entry starting table**, exactly as the fixed monoalphabetic
  family (`KnownPlaintext.kp_full_recovery_at_26`): **kp = 26 `Exact`**, the SAME as Rimekey2, NOT
  677. So the swap rung does **not** dominate the bigram — the **bigram dominates it**
  (`bigram_dominates_rimekey4_nl`), and it is coordinate-identical to Rimekey2
  (`rimekey4_nl_coincides_rimekey2`). It stays incomparable to Glacis-2
  (`glacis2_rimekey4_nl_incomparable`, now kp 26 vs 1). cas/53 measures the entrywise recovery
  (coupon-collector mean ~101 letters, worst 293, ceiling 26); smt/rk4_swap_recover.py confirms the
  starting alphabet is UNIQUELY determined at full coverage on scaled instances. **Honest verdict:**
  the swap self-modification adds **no** KP resistance over the fixed alphabet and **loses** the
  bounded error window — on the frontier the bigram now strictly Pareto-dominates it
  (`EffortSecurityFrontier.rimekey4_frontier_verdict`). State alone does not buy KP resistance when
  the state transition is public.

**Chain 1c — the L-gram bounded-window family** (task #14): the L-gram keys the shift on the last
`L` ciphertext letters via `L` nested strip lookups (`RimekeyLgram.v`). **L=2 IS the bigram**
(`rimekey_lgram_L2_is_bigram`); L>2 widens the *bounded* feedback window, raising the
known-plaintext bar to the distinct-`L`-gram ceiling `26^L` (`lgram_kp_ceiling`,
`lgram_code_injective` — the `L`-tuple generalization of `pair_code_injective`). We place L=3:
kp = `26³ = 17576`, and prove `rimekey_lgram_dominates_bigram` (kp 676→17576) and, transitively,
`rimekey_lgram_dominates_rimekey2`. Crucially it also **dominates Rimekey4-nonlinear** on this map
(`rimekey_lgram_dominates_rimekey4_nl`, kp 26→17576 after the task-#16 unwind — the gap widened from
17576-vs-677 to 17576-vs-26) — *and* it does so while keeping a **bounded**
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

## The operational known-plaintext cost — ~U, below the entrywise ceiling (task #17)

The `kp` coordinates above are the **entrywise** ceiling: the number of *distinct feedback values*
(26) or *pairs* (676) an attacker must observe to read the key off cell by cell (a coupon-collector
wall of ~101 letters for the 26-entry keyed alphabet, `cas/46`). That is the cost for an attacker
who wants a crib for *every* key entry. A **real attacker exploits plaintext redundancy** and needs
*fewer* cribs: once the crib is long enough that only *one* key decrypts the whole ciphertext to
source-valid plaintext, the key is unique — Shannon's **unicity distance** `U = H(K)/D`.

- **Proven** (`rocq/theory/StatisticalKP.v`, 0-axiom): the spurious-key **counting crossover**.
  Under a stated source-redundancy bound (`#(valid length-n plaintexts) ≤ 2^(n·A − red)`, `A = log2 26`,
  `red = n·D`), the expected number of *spurious* keys consistent with a length-`n` ciphertext is
  `≤ 2^(H − n·D)` (`spurious_bound`); once `n·D > H` — i.e. `n > U = H/D` — this is `< 1`, so the
  integer spurious count is `0` (`spurious_count_zero`) and the key is **uniquely determined**
  (`unique_beyond_unicity`). The rational equivalence `n > U ⟺ n·D > H` is `crib_exceeds_unicity_iff`;
  `operational_keyed_below_28` pins `U(keyed) hi = 445/16 < 28`.
- **Measured** (`smt/statistical_kp.py`, cross-checked by `cas/54_statistical_kp.gp`): a
  redundancy-exploiting recovery reaches a unique key at **~U cribs**, below the ceiling.
  - *Scaled exact count* (M = 5, 6, keyspace `M!` enumerable, order-1 Markov redundant source): the
    measured cribs-to-unique-key tracks `U = log2(M!)/D` tightly (e.g. M=5: measured 7.7 vs U=9.7;
    M=6: 11.7 vs 11.9; bigram M=5: 7.0 vs 8.8) and lies **below** the coupon-collector wall.
  - *Full 26-letter ML recovery* (order-1 redundant source, entrywise where cribbed +
    bigram-frequency-matched where not): the **whole plaintext** is recovered at ~48 letters (100% of
    trials) vs the entrywise ~101 letters (26 coupons).
- **Model-conditional**: `U` depends on the source redundancy `D` (a *source* assumption, not a
  cipher property — same honest flag as `UnicityDistance.v`). What is proven is the counting
  crossover; what is measured is the recovery hitting ~U. We do **not** claim the language-model
  recovery as a Rocq theorem.

**Atlas tightening.** The entrywise `kp` coordinates (26/676, `Exact`) and the dominance order are
**unchanged** (they are the two-sided proven ceilings of `KnownPlaintext.v`). The operational cost is
added as a distinct annotation in `AttackCostAtlas.v` §6:

| Cipher | entrywise kp (ceiling) | operational kp (~U, letters) | proven | measured |
|---|---|---|---|---|
| Rimekey2 (keyed alphabet) | 26 distinct feedbacks (~101 letters) | **~28 letters** (`U(keyed) ∈ [27.5, 27.8]`) | `operational_kp_below_entrywise_wall` (28 < 101) | cas/54, statistical_kp.py |
| Rimekey primer | — | ~3 letters (`U(primer) ∈ [2.8, 3.1]`) | `operational_kp_rises_with_keyspace` (3 < 28) | cas/54 (U arithmetic) |

**Design implication (proven):** `operational_kp_rises_with_keyspace` — the operational cost RISES
with the keyspace (keyed ~28 > primer ~3), because a bigger key needs more crib to pin. So against a
redundancy-exploiting attacker the operative KP metric is the **unicity distance**, and the lever
that raises it is **raising the keyspace** (e.g. the L-gram's `26^L`), *not* chasing the entrywise
ceiling. This is the same rank the entrywise ladder gives, now grounded in the operational metric.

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
| kp = 26 (Rimekey4 nonlinear) | **Proven `Exact` (task #16, was a `677` placeholder)** | The former `677 LowerBound` was only "past 676, no *fixed* table closes" — never a proven super-676 crib count. Task #16 resolved it: the swap schedule is PUBLIC (transposes cells `(s, s+1)` keyed on the feedback `s`, not the read-off `k`), so the attacker replays it keyless (`Rimekey4Attack.rk4_swap_state_recovery`) and each crib pins one entry of the fixed STARTING alphabet (`rk4_swap_crib_reads_alph0_entry`). Cribs pool entrywise into the 26-entry starting table (`KnownPlaintext.kp_full_recovery_at_26`) — kp = 26, same as Rimekey2, `Exact`. Measured in cas/53 (mean ~101 letters), UNIQUE-recovery confirmed by smt/rk4_swap_recover.py. |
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
