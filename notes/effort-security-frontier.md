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
| **Rimekey4 nonlinear** | 4 | 88 | 1000\* | 1 | 677 | 88 | 0 | **Pareto-optimal but at a robustness cost** (widest KP bar; error window collapsed) |

\* sentinel values for the OTP: a message-length key is unbounded memory and perfect secrecy is
un-broken ciphertext-only / known-plaintext; capped to a large `nat` (1000) to keep the record
computable. The Rimekey4 rows reuse the same `1000` sentinel for their `err_window` — the
self-modifying alphabet **lost bounded self-sync** (`Rimekey4.rk4_*_error_unbounded_forward`: a
single ciphertext slip corrupts the tail forever), a *proven* robustness collapse modeled as an
unbounded window. **These are modeling placements**, flagged in the Rocq file and below.

Smaller `err_window` is better; the Rimekey family's **3** is a *proven* window
(`{j, j+1, j+2}` then resync — `HandCipher.rimekey_error_prefix_unaffected` +
`rimekey_error_resynchronizes`), the only effort coordinate that is a theorem rather than a model.
Memoryless references (Vigenere/OTP, no feedback) have window **1**.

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

## The Rimekey4 frontier verdict — a stronger-KP but error-fragile cipher (task #11)

The self-modifying keyed alphabet (`AttackCostAtlas` / `Rimekey4Cryptanalysis`) places two new points
on the plane, and the frontier reads off the honest trade — accounting for the **error-window cost**
the state incurs (`rimekey4_frontier_verdict`):

- **Additive Rimekey4 is DOMINATED by v1 — off the frontier** (`v1_pareto_dominates_rimekey4_add`).
  It has the *same broken security* as v1 (keyless, `rimekey4_additive_unwinds`) but costs strictly
  more on every effort coordinate: +2 lookups (the extra strip advance) and a window that blew open
  (3 → unbounded). v1 is no harder to run, at least as secure, and strictly cheaper — so the additive
  self-modification is a **strict loss**: it adds nothing and costs both effort and robustness. This is
  the sharpest form of "additive adds nothing."
- **Nonlinear Rimekey4 does NOT Pareto-dominate the bigram** despite being *strictly more secure*
  (kp 676 → 677, `rimekey4_nl_dominates_bigram`) — because its error window **regressed** from a
  proven 3 to unbounded. `effort_leq` fails (1000 > 3), so the security gain does not translate into a
  Pareto win (`rimekey4_nl_not_pareto_dominates_bigram`); nor does the bigram dominate it
  (`bigram_not_pareto_dominates_rimekey4_nl`). They are **incomparable**: nonlinear buys the widest KP
  bar at the price of self-synchronization. It is a **new, distinct Pareto point** (nothing dominates
  it), but *purchased with error-fragility*, not a free upgrade over the bigram.

The verdict this exposes is exactly what the frontier is built to show: **a stronger-KP cipher can be
worse on robustness, so "more secure on one axis" does not imply "Pareto-better."** Reach for nonlinear
Rimekey4 only when the threat model prioritizes known-plaintext resistance *and* the channel is clean
enough that an unbounded error window is acceptable (no garbled-symbol resync). For hand use on a noisy
channel, the bigram's bounded 3-wide window is the more robust choice at a slightly lower KP bar.

## Honest caveats — what is proven vs modeled (CLAUDE.md #5)

The effort tuple is a **stated abstraction**, not a measured quantity. Per coordinate:

| Coordinate | Status | Note |
|---|---|---|
| `err_window = 3` (Rimekey family) | **Proven** | The `{j,j+1,j+2}`-then-resync window is a Rocq theorem (`rimekey_error_prefix_unaffected` / `_resynchronizes`). The one effort coordinate that is a theorem. |
| `lookups` (2 / 3 / 3 / 4 / 1 / 1) | **Modeled** | A count of cell reads in the *written-out procedure* (worked-examples §§1,4,6), **not a timing datum**. `notes/rimekey-usability.md` Part A gives the seconds/letter protocol that would ground it empirically. |
| `memload` (9 / 88 / …) | **Modeled** (reuses atlas `ks`) | Same part-empirical bit counts as the atlas keyspace axis (log2 26²≈9, log2 26!≈88). |
| OTP `memload = 1000`, security `= 1000` | **Modeling cap / placement** | A message-length key is unbounded and perfect secrecy is un-broken; capped to a large `nat` sentinel to anchor the top-security / unbounded-memory corner. Not a claim that OTP effort/security "= 1000". |
| Vigenere security = Caesar coords | **Modeling placement** | A repeating-key polyalphabetic still falls to Kasiski/ciphertext-only; placed at the Caesar co/kp floor to anchor the cheap-effort corner, not a fresh cryptanalysis. |

**What is proven vs plotted:** the **order structure** — who Pareto-dominates whom, which points are
Pareto-optimal, the two impossibility theorems — follows by `lia` from the placed coordinates and is
0-axiom machine-checked. The **coordinates' status** (proven vs modeled) is carried explicitly so no
headline outruns its theorem: the frontier is real *as an ordering of the placed points*; the
placement of a point is only as strong as its flag. The security coordinates inherit exactly the
honest scope of `AttackCostAtlas.v` (the `kp = 26 / 676` bars are CAS-empirical `LowerBound`s, etc.).
```
