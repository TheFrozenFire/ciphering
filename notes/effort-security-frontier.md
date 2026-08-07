# The (Effort, Security) Pareto Frontier — a machine-checked usability/security trade-off

This project is (as far as we know) unique in having **both** axes of the classic
usability-vs-security tension formalized in the *same* corpus, so the trade-off between them can
be turned into machine-checked statements rather than a hand-wave:

- the **security axis** — `AttackCostAtlas.v`'s four-axis attack-cost coordinate `CipherCost`
  with its proven strict partial order `dominates` (the "how hard to break" map), and
- a **hand-effort axis** — the per-symbol human work of executing the cipher on paper, grounded in
  the worked examples (`notes/rimekey-worked-examples.md`), the human-factors protocol
  (`notes/rimekey-usability.md`), and the **proven** error-locality theorems
  (`HandCipher.rimekey_error_prefix_unaffected` / `_resynchronizes`).

Having both lets us *plot* each cipher as an `(effort, security)` point and *prove* which ones are
**Pareto-optimal** — no cipher is strictly cheaper to run by hand **and** strictly harder to break —
and prove the **impossibility / frontier theorems** that make it a genuine trade-off (a proven wall)
rather than a scatter plot.

- Rocq: `rocq/theory/EffortSecurityFrontier.v` (namespace `Ciphering.theory.EffortSecurityFrontier`),
  **0-axiom** (all 17 headline theorems *Closed under the global context*).
- Security coordinates imported directly from `rocq/theory/AttackCostAtlas.v` (same `dominates`
  order); the frontier notes there are the map, this is the trade-off surface over it.
- CAS cross-confirmation of the plane's coordinates and Pareto tests: `cas/44_frontier.gp`.

## The hand-effort cost model (a STATED ABSTRACTION)

Per-symbol human work of a hand cipher is modeled as a small tuple of concrete `nat`s
(`EffortCost`):

| Coordinate | Meaning | Unit | Better = |
|---|---|---|---|
| **lookups** | table lookups per enciphered symbol | # tabula-recta / keyed-strip cell reads | **fewer** |
| **memload** | memorization load = key-material size | ~bits (same scale as atlas `ks`) | **less** |
| **err_window** | ciphertext-slip corruption window before resync | # positions | **narrower** |

Why *lookups*, not arithmetic operations: the tabula recta **is the Cayley table of `Z/26`**
(`HandCipher.tabula_is_mshift`), so one cell read replaces a mental modular addition — the lookup is
the actual unit of hand effort (`notes/rimekey-usability.md` Part A measures it in seconds/letter).

### The effort axis is now SIMULATED, not just modeled (task #12)

The `lookups` count above is an integer *abstraction* of the per-symbol procedure. That axis has
now been turned into **SIMULATED seconds-per-symbol and error-per-symbol** by a Monte-Carlo model of
each variant's actual per-symbol op sequence (`usability/sim_usability.py`, cross-confirmed by the
closed-form CAS witness `cas/49_usability.gp`, 19/19). **These are estimates from stated inputs, not
live human trials** — but they replace the pure guess with a defensible, reproducible number:

| Cipher | lookups (abstraction) | SIMULATED enc s/sym | SIMULATED dec s/sym | SIMULATED enc err/sym | SIMULATED dec err/sym |
|---|---|---|---|---|---|
| Rimekey v1 | 2 | 5.30 | 6.84 | 0.026 | 0.032 |
| Rimekey2 / non-affine | 3 | 6.90 | 8.44 | 0.038 | 0.043 |
| Rimekey bigram | 4 | 8.50 | 10.04 | 0.049 | 0.054 |
| Rimekey4 | 3 lookups **+1 strip-advance** | 8.10 | 9.64 | 0.056 | 0.061 |

Seconds/symbol and error/symbol **rise monotonically with lookups** (v1 < Rimekey2 < bigram) — so the
integer `lookups` coordinate is a *faithful* proxy for the SIMULATED effort, which is exactly why the
Pareto **order** over it survives the measurement (see caveats table). Rimekey4 is the slowest and
most error-prone despite only 3 lookups, because its strip-advance is a costly STATE op.

**The L-gram sweep and its practical hand-computability ceiling (task #15).** The L-gram
(`RimekeyLgram.v`) parametrizes the ladder by lookback `L`: `L` nested strip look-ups per symbol for
a `26^L` distinct-`L`-gram KP requirement, keeping a **proven** bounded self-correcting window `L+1`.
`usability/sim_lgram.py` (cross-confirmed by `cas/52_lgram_usability.gp`, 22/22) sweeps it, reusing
the same inputs plus one stated new assumption (a *nested* strip read costs ×1.15 time / ×1.25 error
over an independent one):

| L-gram | lookups | err_window (proven `L+1`) | SIMULATED dec s/sym | SIMULATED dec err/sym | KP ceiling `26^L` |
|---|---|---|---|---|---|
| L=1 (monogram) | 2 | 2 | 5.47 | 0.031 | 26 |
| L=2 (= bigram) | 4 | 3 | 9.51 | 0.055 | 676 |
| **L=3** | 5 | 4 | **13.55** | **0.078** | 17576 |
| L=4 | 6 | 5 | 17.59 | 0.101 | 456976 |
| L=5 | 7 | 6 | 21.63 | 0.122 | 11881376 |

Per-symbol time grows **linearly** in `L` (each rung ≈ +4.0 s/symbol: one square-sum + one nested
strip read). Under stated usability thresholds (dec ≤ 15 s/sym **and** dec err ≤ 0.10/sym) the
**practical ceiling is `L = 3`** — the last usable rung; `L = 4` crosses both walls. Catastrophic
message-failure is flat 0 at every L and length (self-syncing, unlike Rimekey4). So on the effort
axis the L-gram is hand-usable through `L = 3` (`err_window = 4`, KP `17576`) and no further; `L ≥ 4`
is a computer's job. **Honest KP refinement** (`notes/rimekey-lgram-usability.md`): the fold's depth-2
structure caps *algebraic* shift diversity at `676` for any `L ≥ 2`, so the `L>2` gain is raw-crib
coverage (`26^L`), not new key degrees of freedom — a further reason `L = 3` is the L-axis sweet spot.

**The `err_window` coordinate, made a message-level number.** The modeled tuple carries `err_window`
as a single integer (3 for the self-syncing family, `1000`-sentinel for Rimekey4). The sim turns that
into the **message-level catastrophic-failure rate vs length** — the observable a human cares about:

| Cipher | L=10 | L=40 | L=100 | L=250 | L=500 |
|---|---|---|---|---|---|
| v1 / Rimekey2 / bigram (bounded window) | **0** | **0** | **0** | **0** | **0** |
| Rimekey4 (unbounded forward) | 0.18 | 0.55 | 0.87 | 0.99 | ~1.00 |

The self-syncing variants' catastrophic-failure rate is **flat at 0 for all lengths** (a lone slip is
confined to `{j,j+1,j+2}` and resyncs — **proven**); Rimekey4's **compounds toward 1** as
`1 - (1-p_advance)^L` (one bad strip-advance loses the whole tail — the **proven** unbounded forward
window). This is the SIMULATED confirmation that Rimekey4's `1000`-sentinel `err_window` is not a
modeling artifact but a genuine, length-amplified robustness collapse.

## The `(effort, security)` plane

Effort coordinates are the modeling counts from the worked examples; security coordinates are the
atlas tuple `(co, kp, ks, trail)` (ciphertext-only cribs, known-plaintext cribs, keyspace bits,
differential-trail exponent — bigger is better on every one).

| Cipher | lookups | memload | err_window | co | kp | ks | trail | Frontier status |
|---|---|---|---|---|---|---|---|---|
| **Vigenere** (ref) | 1 | 10 | 1 | 0 | 1 | 4 | 0 | **Pareto-optimal** (cheapest effort corner) |
| **OTP** (ref) | 1 | 1000\* | 1 | 1000\* | 1000\* | 1000\* | 0 | **Pareto-optimal** (top-security corner) |
| **Rimekey v1** | 2 | 9 | 3 | 0 | 0 | 9 | 0 | **Pareto-optimal** (cheapest *feedback* cipher) |
| **Rimekey2** | 3 | 88 | 3 | 1 | 26 | 88 | 0 | **Pareto-optimal** — the **sweet spot** |
| **Rimekey non-affine** | 3 | 88 | 3 | 1 | 26 | 88 | 0 | *coincides* with Rimekey2 on this grid (not a distinct point) |
| **Rimekey bigram** | 4 | 88 | 3 | 1 | 676 | 88 | 0 | **Pareto-optimal** (buys the KP bar for +1 lookup) |
| **Rimekey4 additive** | 4 | 9 | 1000\* | 0 | 0 | 9 | 0 | **DOMINATED by v1** (keyless-broken, yet costs +2 lookups and a blown-open window) |
| **Rimekey4 nonlinear** | 4 | 88 | 1000\* | 1 | 26 | 88 | 0 | **BROKEN (#16 / §28) → DOMINATED by the bigram** (the swap schedule is keyed on the *public* feedback, so it unwinds to kp=26 = Rimekey2; it lost self-sync for ZERO KP gain — *not* the "widest KP bar" this row was first written to claim) |
| **Rimekey L-gram (L=3)** | 5 | 88 | 4 | 1 | 17576 | 88 | 0 | **Pareto-optimal — the CLEAN KP climb** (highest KP, `err_window` stays a *proven* bounded `L+1 = 4`; +1 lookup over the bigram) |

\* sentinel values for the OTP: a message-length key is unbounded memory and perfect secrecy is
un-broken ciphertext-only / known-plaintext; capped to a large `nat` (1000) to keep the record
computable. The Rimekey4 rows reuse the same `1000` sentinel for their `err_window` — the
self-modifying alphabet **lost bounded self-sync** (`Rimekey4.rk4_*_error_unbounded_forward`: a
single ciphertext slip corrupts the tail forever), a *proven* robustness collapse modeled as an
unbounded window. **These are modeling placements**, flagged in the Rocq file and below.

Smaller `err_window` is better; the Rimekey family's **3** is a *proven* window
(`{j, j+1, j+2}` then resync — `HandCipher.rimekey_error_prefix_unaffected` +
`rimekey_error_resynchronizes`), the only effort coordinate that is a theorem rather than a model.
Memoryless references (Vigenere/OTP, no feedback) have window **1**. The **L-gram** generalizes the
proven window to **`L+1`** (`RimekeyLgram.rimekey_lgram_error_prefix_unaffected` +
`rimekey_lgram_error_resynchronizes`: a slip is confined to `{j,…,j+L}` and resyncs at `j+L+1`) — so
its `err_window = 4` at L=3 is *proven*, not a sentinel, which is the whole point of the family.

## The Rimekey ladder CLIMBS the frontier — each rung is +1 lookup for a named attack closed

```
  security (harder to break) ▲
                             │                          ● bigram      (kp 676)
                             │                        ╱  +1 lookup: KP bar 26→676
                             │              ● Rimekey2 / non-affine  (kp 26, co 0→1)
                             │            ╱  +1 lookup: ciphertext-only security (the decisive rung)
                             │  ● v1     (broken, co 0)
                             │  (2 lookups, feedback but public keystream)
                             └────────────────────────────────────────▶ effort (lookups/symbol)
                                1        2        3        4
```

Each rung costs **+1 table lookup per symbol** and buys a **named attack closed**:

- **v1 → Rimekey2** (+1 keyed-strip lookup, 2→3): buys ciphertext-only security. The single
  highest-value step — it crosses the line from "no confidentiality" (public keystream, broken) to
  "ciphertext-only secure" (`Rimekey2.rimekey2_defeats_keyless_attack`; CAS corrupted-fraction
  0.000 → 0.963). Proven incomparable: `v1_rimekey2_pareto_incomparable` — Rimekey2 costs a lookup
  (so it does not Pareto-dominate v1), v1 is broken (so it does not Pareto-dominate Rimekey2). **Both
  stay on the frontier.**
- **Rimekey2 → non-affine** (**free** in hand-effort — a mixed-permutation strip is non-affine
  anyway): closes the affine 2-crib shortcut (`RimekeyNL.pi_quad_not_affine`). Its advantage is over
  the *affine special case*, not over generic Rimekey2, so on the coarse grid it **coincides** with
  Rimekey2 (`nonaff_coincides_rimekey2`) rather than adding a distinct frontier point; against an
  affine-alphabet variant it Pareto-**dominates** (`nonaff_pareto_dominates_affine_alpha`).
- **non-affine → bigram** (+1 more strip lookup, 3→4): raises the known-plaintext bar from ~26
  values to ~676 pairs (`RimekeyNL.rimekey3_feedback_not_through_sum`). Proven incomparable
  (`rimekey2_bigram_pareto_incomparable`): the bigram costs a lookup, Rimekey2 is cheaper — **both on
  the frontier.** This is the ladder's one genuine speed/error cost.

The crux: the ladder is **not a domination chain** on the plane — each higher rung *costs* effort, so
each rung is a **distinct Pareto-optimal point**. The frontier is the *set* of these points; you pick
your rung by threat model, not by "the highest is best."

## Which ciphers are Pareto-optimal (proven)

`pareto_dominates P Q` := `P` is no harder to run by hand on every effort coordinate **and** at least
as hard to break on every security coordinate, **and** strictly better on one. Proven a strict
partial order (`pareto_dominates_irrefl` / `_trans` / `_asym`). Within the six-point corpus
(`frontier_corpus`), each of these is proven Pareto-optimal (nothing in the corpus beats it on both
axes):

- `vigenere_pareto_optimal` — cheapest effort corner (1 lookup, 1-wide window).
- `otp_pareto_optimal` — top-security corner.
- `v1_pareto_optimal` — cheapest cipher *with feedback* (2 lookups, smallest key) — even though it is
  broken, nothing dominates it because everything harder-to-break costs strictly more effort.
- `rimekey2_pareto_optimal`, `bigram_pareto_optimal` — the two working hand-cipher rungs.

The non-affine rung is the only corpus point that is **not** a distinct optimum — it coincides with
Rimekey2 on this grid.

## The FRONTIER / IMPOSSIBILITY theorems — effort cannot buy back security

These are the deep content: they make the trade-off a **proven wall**, generalizing existing results
to "no amount of hand-effort changes this."

1. **A public-keystream streaming hand cipher is broken ciphertext-only at ANY effort**
   (`public_keystream_broken_at_any_effort`, `effort_cannot_lift_public_keystream`). The v1 attack
   recovers all plaintext past the primer from ciphertext alone using only the *public* feedback — its
   cost is *independent* of how many lookups the operator spent enciphering. For **every** effort
   tuple `E`, the v1 point stays pinned at `co = 0` (broken); the only thing that lifts it is a
   **secret** feedback (Rimekey2), not more effort — witnessed by
   `StreamSecurity.secret_feedback_defeats_break`. Generalizes `rimekey_v1_broken` /
   `public_keystream_broken`.

2. **Monoalphabetic feedback caps known-plaintext resistance regardless of lookups or nonlinearity**
   (`monoalphabetic_feedback_caps_kp`, `kp_ceiling_flat_in_effort_within_mono`). Across the
   monoalphabetic-feedback family (v1, Rimekey2, non-affine — all with a 1-D keyed alphabet), the
   `kp` axis is **flat in effort**: spending more lookups or more nonlinearity never pushes `kp` past
   ~26 (the alphabet size). The *only* way up is a structural change to **bigram** (2-D) feedback,
   which is itself +1 lookup and lifts `kp` to ~676. This is the ceiling that **motivated the
   bigram** — the KP bar is a property of the feedback *structure*, not the operator's effort.

## The design recommendation — the sweet spot as a proven Pareto point

`sweet_spot_is_pareto`: **Rimekey2 with a non-affine (keyword-mixed) keyed alphabet** is the
usability sweet spot. On the plane it is `P_rimekey2` (whose generic keyed alphabet *is* non-affine):
it is Pareto-optimal (`rimekey2_pareto_optimal`), it is not beaten by the broken v1
(`v1` does not Pareto-dominate it — it has strictly more security), and it Pareto-dominates the
affine-alphabet variant (`nonaff_pareto_dominates_affine_alpha`). For just **+1 lookup over the broken
v1** it crosses the decisive ciphertext-only line, and (free) closes the affine shortcut. Reach for
the **bigram** only when the threat model includes known-plaintext and the operator can absorb the
second strip lookup (2→4 lookups) to buy the 26→676 KP bar. **v1 is teaching-only.**

## The Rimekey4 frontier verdict — BOTH families broken (tasks #11, #16)

> **CORRECTION (task #16 / §28).** This section originally read Rimekey4-nonlinear as a "stronger-KP but
> error-fragile" *new Pareto point* (kp 676 → 677). That was wrong — it rested on the kp=677 *placeholder*,
> which the attack hunt refuted. Nonlinear Rimekey4 was **broken**: its swap is keyed on the *public*
> feedback, so it unwinds to **kp = 26 = Rimekey2**, NOT above the bigram. Corrected reading below.

The self-modifying keyed alphabet (`AttackCostAtlas` / `Rimekey4Cryptanalysis` / `Rimekey4Attack`) places two
new points on the plane, and BOTH are dominated — the state bought no known-plaintext resistance at all:

- **Additive Rimekey4 is DOMINATED by v1 — off the frontier** (`v1_pareto_dominates_rimekey4_add`).
  It has the *same broken security* as v1 (keyless, `rimekey4_additive_unwinds`) but costs strictly
  more on every effort coordinate: +2 lookups (the extra strip advance) and a window that blew open
  (3 → unbounded). v1 is no harder to run, at least as secure, and strictly cheaper — so the additive
  self-modification is a **strict loss**: it adds nothing and costs both effort and robustness.
- **Nonlinear Rimekey4 is DOMINATED by the bigram** (`bigram_pareto_dominates_rimekey4_nl`). The swap
  transposes strip cells keyed on the *public* feedback `s` (not the secret read-off), so the whole
  schedule is ciphertext-derived: the attacker replays it keyless and cribs pool into the 26-entry
  starting alphabet exactly as Rimekey2 — kp = **26**, not 677 (`Rimekey4Attack.rimekey4_swap_unwinds`;
  `rimekey4_nl_coincides_rimekey2`). So it has the *same* KP bar as Rimekey2 (26) and the *worse* error
  window (unbounded vs 3), and it costs more lookups — the bigram beats it on kp (676 > 26) AND on the
  window (3 < unbounded). Nonlinear self-modification, like additive, bought **zero** known-plaintext
  resistance and cost bounded self-sync: **the lesson is that state buys nothing when the state
  transition is public — the transition must depend on a secret, which the swap schedule does not.** The
  clean way to get KP resistance with a bounded window is the L-gram (§27), not self-modification.

The verdict this exposes is exactly what the frontier is built to show: **a stronger-KP cipher can be
worse on robustness, so "more secure on one axis" does not imply "Pareto-better."** Reach for nonlinear
Rimekey4 only when the threat model prioritizes known-plaintext resistance *and* the channel is clean
enough that an unbounded error window is acceptable (no garbled-symbol resync). For hand use on a noisy
channel, the bigram's bounded 3-wide window is the more robust choice at a slightly lower KP bar.

## The L-gram frontier verdict — the CLEAN Pareto point Rimekey4 was not (task #14)

The **L-gram** (`RimekeyLgram.v`) answers the Rimekey4 verdict directly: it reaches the KP resistance
Rimekey4 chased **without** paying with self-synchronization. It keys the shift on the last `L`
ciphertext letters through `L` nested strip lookups — a *bounded but wider* window — so a slip is
confined to `{j,…,j+L}` (width `L+1`) and the cipher **resyncs** (`rimekey_lgram_error_resynchronizes`).

At L=3 it sits at `(lookups 5, memload 88, err_window 4)` on the effort axis and kp `26³ = 17576` on
security. The plane reads:

- **L-gram out-secures AND out-robusts Rimekey4-nonlinear.** kp `677 → 17576`
  (`rimekey_lgram_dominates_rimekey4_nl` on the attack map), AND `err_window 4 < 1000`
  (`lgram_beats_rimekey4_nl_on_security_and_robustness`) — strictly better on the two axes Rimekey4
  was supposed to win, tying on memory, at the honest cost of **+1 lookup** (5 vs 4). So Rimekey4 does
  **not** Pareto-dominate the L-gram (`rimekey4_nl_not_pareto_dominates_lgram`): the bounded-window
  family out-classes the self-modifying one.
- **L-gram vs bigram — a distinct, tunable frontier point.** Widening `L` from 2 (bigram) to 3 buys
  kp `676 → 17576` at +1 lookup (4→5) and +1 window (3→4). Neither dominates the other
  (`lgram_bigram_pareto_incomparable`): the bigram is cheaper/more robust, the L-gram more secure. The
  `L` parameter thus traces a **tunable curve**, each rung Pareto-incomparable to its neighbor — the
  same shape as v1 → Rimekey2 → bigram, now extended.
- **The decisive contrast** (`lgram_frontier_verdict`): the L-gram's KP climb comes with a **proven
  bounded** window (`4`), whereas Rimekey4's came with an **unbounded** one (`1000`). This is a *clean*
  Pareto climb — the KP resistance without the self-sync sacrifice. The residual honest cost is
  hand-effort (`L` nested lookups; the ceiling on `L` a human can sustain is task #15) and the honest
  KP caveat (the full `26^L` needs a spreading `pi`, `lgram_spread_condition`).

## Honest caveats — what is proven vs modeled (CLAUDE.md #5)

The effort tuple is a **stated abstraction**, not a measured quantity. Per coordinate:

| Coordinate | Status | Note |
|---|---|---|
| `err_window = 3` (Rimekey family) | **Proven** | The `{j,j+1,j+2}`-then-resync window is a Rocq theorem (`rimekey_error_prefix_unaffected` / `_resynchronizes`). The one effort coordinate that is a theorem. |
| `err_window = 4` (L-gram, L=3) | **Proven** | The `{j,…,j+L}`-then-resync-at-`j+L+1` window is a Rocq theorem (`rimekey_lgram_error_prefix_unaffected` / `_resynchronizes`), the `L`-generalization of the above — `L+1 = 4` at L=3. Also *proven*, not a model. |
| `lookups` (2 / 3 / 3 / 4 / 1 / 1) | **Modeled integer, now with a SIMULATED timing/error backing** | The integer is a count of cell reads in the *written-out procedure* (worked-examples §§1,4,6). It is no longer *only* modeled: `usability/sim_usability.py` (+ `cas/49_usability.gp`) attaches **SIMULATED seconds/symbol and error/symbol** (table above) from stated inputs — a defensible estimate, still not a live human trial. `notes/rimekey-usability.md` Part A is the protocol to run for a true measurement; Part A′ holds the simulated numbers. |
| `memload` (9 / 88 / …) | **Modeled** (reuses atlas `ks`) | Same part-empirical bit counts as the atlas keyspace axis (log2 26²≈9, log2 26!≈88). |
| OTP `memload = 1000`, security `= 1000` | **Modeling cap / placement** | A message-length key is unbounded and perfect secrecy is un-broken; capped to a large `nat` sentinel to anchor the top-security / unbounded-memory corner. Not a claim that OTP effort/security "= 1000". |
| Vigenere security = Caesar coords | **Modeling placement** | A repeating-key polyalphabetic still falls to Kasiski/ciphertext-only; placed at the Caesar co/kp floor to anchor the cheap-effort corner, not a fresh cryptanalysis. |

**What is proven vs plotted:** the **order structure** — who Pareto-dominates whom, which points are
Pareto-optimal, the two impossibility theorems — follows by `lia` from the placed coordinates and is
0-axiom machine-checked. The **coordinates' status** (proven vs modeled) is carried explicitly so no
headline outruns its theorem: the frontier is real *as an ordering of the placed points*; the
placement of a point is only as strong as its flag. The security coordinates inherit exactly the
honest scope of `AttackCostAtlas.v` (the `kp = 26 / 676` bars are CAS-empirical `LowerBound`s, etc.).

### Does the SIMULATED effort axis FLIP any Pareto verdict? (task #12 flag)

**No — every Rocq Pareto verdict in `EffortSecurityFrontier.v` survives the measurement; only the
point PLACEMENT becomes SIMULATED-backed, not the order theorems.** Checked coordinate by coordinate:

- **`lookups` order is preserved.** The sim shows seconds/symbol and error/symbol are **monotone in
  the lookups count** (v1 < Rimekey2 < bigram on both), so the integer `lookups` coordinate is a
  faithful proxy: any `effort_leq` that held on the integers still holds on the SIMULATED times.
  `v1_rimekey2_pareto_incomparable`, `rimekey2_bigram_pareto_incomparable`, and the ladder points
  keep their placements.
- **Rimekey4's `err_window` collapse is CONFIRMED, not weakened.** The sim's compounding
  catastrophic-failure curve (0.18 → ~1.00 with length) is a *stronger* statement of the same
  robustness loss the `1000` sentinel encodes. So `v1_pareto_dominates_rimekey4_add` and
  `rimekey4_nl_not_pareto_dominates_bigram` (nonlinear does not dominate the bigram *because* its
  window regressed) are reinforced by measurement — the SIMULATED number says the window loss is real
  and grows with length. No flip; if anything the case against Rimekey4 for hand use is sharper.
- **One nuance to keep honest:** the SIMULATED effort *magnitudes* are not linearly spaced (each rung
  is ~+1.6 s/symbol, not a unit step), and Rimekey4's per-symbol cost (8.10 s) lands *between* Rimekey2
  and bigram in seconds even though its `lookups` integer is 3 — because the strip-advance is not a
  lookup. This does **not** change any order verdict (the advance is charged in time and in the blown
  `err_window`, both of which already place Rimekey4 correctly), but it is why the Rocq model counts the
  advance as a distinct op, not a fourth lookup. **The Rocq order theorems stay untouched; only the
  frontier's coordinate placements are now SIMULATED/annotated rather than purely modeled.**
```
