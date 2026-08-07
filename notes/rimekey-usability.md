# Rimekey human-factors validation (hand usability)

This note operationalizes criterion 5 of `hand-cipher-design.md` (speed/rhythm) and its
trade-off against the security ladder (THEORY §§9-11). It gives (a) a repeatable
time-and-error protocol you can run on paper, and (b) a frontier summary tying hand-effort
to the security each variant provably buys.

None of these variants is computer-strength; the goal is the **best cipher a person can use
unaided**, formally understood. The frontier table makes the memorability<->strength
trade explicit per variant.

---

## Part A — Time-and-error protocol (seconds/letter and error rate)

Goal: measure, for enciphering and deciphering **each variant by hand**, the mean
seconds/letter and the per-letter error rate, so the frontier table's "expected error rate"
column is grounded rather than guessed.

### Materials
- One printed **tabula recta** (26x26), large enough that a cell is unambiguous.
- For Rimekey2 / Rimekey3: one printed **keyed-alphabet strip** (two rows: input index
  0..25 / letter, and `pi` output), taped above the square. Build `pi` from a memorized
  key phrase per the field card (Card B).
- A stopwatch, and a pen that cannot be erased (so errors are visible, not silently fixed).

### Sample texts (fixed, so runs are comparable)
Use three tiers; run each variant on all three.
- **T1 (calibration, 10 letters):** `HELLOWORLD`. This is the pinned Rocq vector — a run
  that does not reproduce `K S N Q R D I C V A` (v1, primer DO) is a *procedure* error, not
  a timing datum; discard and re-run. Use it to confirm the operator is executing the rule
  before timing longer texts.
- **T2 (40 letters):** a fixed pangrammatic sentence with spaces/punctuation stripped and
  uppercased, e.g. `THEQUICKBROWNFOXJUMPSOVERTHELAZYDOGXY` padded to 40.
- **T3 (100 letters):** a fixed paragraph, same normalization. 100 letters makes the
  per-letter rate stable and exercises rhythm/fatigue.

### Key choices (fixed per variant, so effort is attributable to the variant, not the key)
- v1: primer `DO` (`[3;14]`).
- Rimekey2: primer `DO` + keyed alphabet from phrase `RIMEKEY CIPHER` (Card B layout).
- Rimekey3: same primer + same keyed alphabet, applied twice (bigram table).

### Procedure (per operator, per variant, per text)
1. **Setup timing (excluded from the letter rate):** separately time laying out the
   keyed-alphabet strip from the memorized phrase. This is the *memorization/setup load*
   and is reported separately from seconds/letter.
2. **Encipher pass:** start the stopwatch at the first plaintext letter, stop after writing
   the last ciphertext letter. Record total seconds. Do **not** pause to check.
3. **Decipher pass:** hand the ciphertext (and key) to a *second* operator (or the same
   operator after a break) and time recovering the plaintext.
4. Repeat each pass **3 times** per operator; report the median to blunt outliers.

### Scoring
- **seconds/letter** = total pass seconds / text length, per pass, per variant. Report
  encipher and decipher separately (decipher is usually slower: the subtract-on-square
  look-up — scan the shift-letter's row for the ciphertext letter — is harder than the
  add-look-up).
- **error rate** = (# positions where the output differs from the ground truth) / length.
  Ground truth for T1 is the Rocq vector; for T2/T3, compute the reference with the model
  in `cas/25_rimekey.gp` / the Rocq definitions (or a throwaway script) **before** the
  human run.
- **Error class tally** (diagnostic, not scored into the rate): mark each error as
  (i) *look-up slip* (wrong cell), (ii) *feedback slip* (used the wrong two ciphertext
  letters / forgot the `pi` look-up), or (iii) *transcription slip* (right cell, mis-copied
  letter). Feedback slips are the ones the bounded-error window contains — see below.
- **Error propagation observation:** for any single ciphertext error the operator made,
  confirm on decipher that the damage is confined to `{j, j+1, j+2}` and resynchronizes
  (the worked miskey in `rimekey-worked-examples.md` §3 is the reference pattern). This is
  the *usability payoff* of self-synchronization: a slip does not destroy the rest of the
  message, so the operator does not have to restart.

### Reporting form (fill per variant)
```
variant: ____   operator: ____   date: ____
setup (strip layout) seconds: ____        memorized elements: ____
                 T1(10)   T2(40)   T3(100)
encipher s/letter  ____     ____     ____
decipher s/letter  ____     ____     ____
error rate         ____     ____     ____
error classes (lookup/feedback/transcription): ____ / ____ / ____
error window confirmed {j,j+1,j+2} + resync? (Y/N): ____
```

Expected qualitative outcome (to be confirmed by the runs, not assumed): seconds/letter and
error rate **rise monotonically** v1 < Rimekey2 < Rimekey3, tracking look-ups/letter
(2 -> 3 -> 4). The bigger driver of *error* is the number of `pi`-strip look-ups (each is a
second place to mis-read), which is why the frontier column below scales error with strip
look-ups, not just total look-ups.

---

## Part A′ — SIMULATED time-and-error numbers (task #12: making the effort axis real)

> **SIMULATED, NOT live human trials.** Part A above is the *protocol* to run on real
> operators; it has not yet been run. To turn the frontier's **modeled** effort axis into
> defensible numbers *now*, `usability/sim_usability.py` is a Monte-Carlo model of each
> variant's per-symbol procedure with **stated inputs** (per-op look-up times ~1.2–2.2 s,
> per-op slip probabilities ~0.6–2.0 %, a decipher subtract-look-up penalty, and the
> confusable-glyph contribution taken from the alphabet study). Cross-confirmed by a
> closed-form CAS witness `cas/49_usability.gp` (19/19, seconds/symbol matching the sim
> exactly, error/symbol matching to Monte-Carlo noise). **These are estimates from those
> inputs; only the error-*window* shape they consume is proven** (see below).

**Per-symbol effort (SIMULATED, A26 alphabet, default inputs):**

| Variant | look-ups/sym | enc s/sym | dec s/sym | enc err/sym | dec err/sym |
|---|---|---|---|---|---|
| **v1** | 2 (2 sq, 0 strip) | 5.30 | 6.84 | 0.026 | 0.032 |
| **Rimekey2** | 3 (2 sq, 1 strip) | 6.90 | 8.44 | 0.038 | 0.043 |
| **bigram** (Rimekey3) | 4 (2 sq, 2 strip) | 8.50 | 10.04 | 0.049 | 0.054 |
| **Rimekey4** | 3 look-ups **+ 1 strip-advance** | 8.10 | 9.64 | 0.056 | 0.061 |

Confirmed by the sim's self-checks: seconds/symbol and error/symbol **rise monotonically
v1 < Rimekey2 < bigram**, exactly the trend Part A predicted; decipher is slower and more
error-prone than encipher for every variant (the subtract-on-square scan). **Rimekey4 is the
slowest and most error-prone** despite only 3 look-ups, because its per-symbol **strip-advance
(a STATE op)** adds both time and a slip channel.

**The message-level failure-vs-length curve (the key usability finding, SIMULATED):**
The per-symbol garble *fraction* is essentially **flat in length** for every variant (~3–6 %,
matching the per-symbol error column). But *catastrophic* (tail-destroying) message failure —
the recipient cannot recover the message at all — splits the family in two:

| Variant | L=10 | L=40 | L=100 | L=250 | L=500 |
|---|---|---|---|---|---|
| v1 / Rimekey2 / bigram | **0** | **0** | **0** | **0** | **0** |
| **Rimekey4** | 0.18 | 0.55 | 0.87 | 0.99 | ~1.00 |

The self-syncing variants stay at **0 catastrophic failure at every length**: their slip is
confined to `{j,j+1,j+2}` and the cipher resyncs (**proven**:
`HandCipher.rimekey_error_prefix_unaffected` / `_resynchronizes`), so no lone slip can destroy
the tail — a long message is no more likely to be *lost* than a short one, only to accumulate
more *local, context-repairable* garbles. **Rimekey4's catastrophic-failure rate compounds
toward 1** as `1 - (1 - p_advance)^L`: a single bad strip-advance desyncs the strip and the
**proven unbounded forward window** (`Rimekey4.rk4_add_error_unbounded_forward` /
`rk4_swap_error_unbounded_forward`) corrupts everything after it. This is the crux: **Rimekey4's
known-plaintext gain is bought with message-level fragility that grows with message length.**

> Honest scope: the *placement* of the seconds/error numbers is SIMULATED (as good as the
> stated inputs). The *shape* of the failure-vs-length curves is **proven** — the flat-0 for
> self-sync and the compounding-to-1 for Rimekey4 follow from the Rocq error-window theorems,
> not from the sim's constants. Re-running with different (still-plausible) inputs moves the
> absolute seconds/error but not the ordering or the two curve shapes.

---

## Part A″ — The L-gram sweep and the practical ceiling on L (task #15)

The L-gram (`RimekeyLgram.v`, THEORY §27) generalizes the v1/bigram progression to a tunable
lookback `L`: the shift is keyed on the last `L` ciphertext letters through `L` nested `pi`
look-ups, buying a `26^L` distinct-`L`-gram known-plaintext requirement while keeping a **proven
bounded, self-correcting** error window `L+1`. `usability/sim_lgram.py` sweeps `L = 1..5` reusing
this file's model inputs (plus one stated new assumption — a *nested* strip read costs slightly more
than an independent one: `NEST_TIME_FACTOR = 1.15`, `NEST_ERR_FACTOR = 1.25`). Cross-confirmed by the
closed-form CAS witness `cas/52_lgram_usability.gp` (22/22). **SIMULATED, not live.**

**SIMULATED per-symbol effort, swept L (default inputs):**

| L | look-ups | err-window (proven `L+1`) | enc s/sym | dec s/sym | enc err/sym | dec err/sym |
|---|---|---|---|---|---|---|
| 1 (monogram) | 2 | 2 | 4.70 | 5.47 | 0.028 | 0.031 |
| **2 (bigram)** | 4 | 3 | 8.74 | 9.51 | 0.052 | 0.055 |
| **3** | 5 | 4 | 12.78 | **13.55** | 0.076 | **0.078** |
| 4 | 6 | 5 | 16.82 | **17.59** | 0.098 | **0.101** |
| 5 | 7 | 6 | 20.86 | 21.63 | 0.121 | 0.122 |

Catastrophic message-failure is **flat 0 at every L and length** (the L-gram self-syncs at every
`L` — the bounded window `L+1` is proven), the same flat-0 the self-syncing family enjoys, now
generalized. There is **no** compounding-with-length collapse — that is Rimekey4's failure mode, not
the L-gram's.

**The practical hand-computability ceiling is `L = 3` (SIMULATED).** Under stated usability
thresholds — dec ≤ 15 s/symbol **and** dec err ≤ 0.10/symbol — `L = 3` is the last usable rung
(13.55 s/sym, 0.078 err/sym) and `L = 4` crosses the wall (17.6 s/sym, ~0.10 err/sym). Per-symbol
time grows linearly in `L` (each step = one square-sum + one nested strip read ≈ +4.0 s/sym), so
`L ≥ 4` puts each deciphered symbol at ~18 s and ~10 % slip — the rhythm collapses; that is a
computer's job. `L = 2` (bigram) and `L = 3` are the paper-usable rungs.

A cheaper memorizable rule does **not** exist on the KP-per-read axis (see
`notes/rimekey-lgram-usability.md` Part 2): every rule that funnels the `L`-letter window through a
single `mod 26` value before one `pi` read (running sum, keyed slide, position-weighted sum) collapses
the KP bar to **26** regardless of `L`. The `L` nested reads are exactly what makes the shift depend
on the whole `L`-gram; there is no free lunch. (Honest refinement: the fold's own depth-2 structure
caps *algebraic* shift diversity at `676` for any `L ≥ 2`, so most of the `L>2` benefit is
raw-crib-coverage `26^L`, not new key degrees of freedom.)

### Live-trial protocol for the L-gram (NOT simulated — the way to measure the ceiling for real)

The Part A protocol above extends directly to the L-gram; run it to turn the SIMULATED ceiling into
a measured one. Additions specific to the L-gram:

- **Materials:** the same tabula recta and the single keyed-alphabet strip `pi` (the L-gram uses one
  strip applied `L` times, nested — no second strip, no state strip). Optionally an `L`-slot **window
  mask** card slid along the ciphertext to expose exactly `c_{i-1}..c_{i-L}`.
- **Fixed key:** primer `DO`; `pi` from `RIMEKEY CIPHER` (Card B). Run each operator at `L = 2` and
  `L = 3` (the hand-doable rungs) and, to *measure* the wall, `L = 4`.
- **Calibration vector:** the L=3 ciphertext for `HELLOWORLD` under `pi_swap01`, primer `DO`, is the
  pinned Rocq vector `K S N A T C K W T C` = `[10;18;13;0;19;2;10;22;19;2]`
  (`RimekeyLgram.lgram_ct3`). A run that does not reproduce it is a *procedure* error — discard and
  re-run before timing. (`usability/rimekey_tool.py` checks any hand run against this.)
- **Measure:** seconds/symbol and error rate at each `L`, plus the **error-window observation**: a
  single ciphertext slip should corrupt exactly `{j..j+L}` (width `L+1`) and resync at `j+L+1`
  (proven; the tool demonstrates it). Confirm the operator sees the bounded, self-correcting window —
  this is the L-gram's whole robustness payoff over Rimekey4.
- **Report** the measured dec s/sym and err/sym per `L` against the SIMULATED table above; the ceiling
  is the largest `L` a real operator sustains under the same thresholds. The sim predicts `L = 3`.

> Honest separation: the table and ceiling above are **SIMULATED** (Monte-Carlo from stated inputs +
> the nested surcharge). This live protocol has **not** been run; it is the instrument to measure the
> real ceiling. The error-window `L+1` it observes is **proven**, not simulated.

---

## Part B — Frontier summary (hand-effort vs security gained)

Hand-effort from Part A's look-up counts and memorization load; security from THEORY §§9-11
and the CAS numbers. "KP" = known-plaintext; "CO" = ciphertext-only. The "Expected error rate"
column below is now the **SIMULATED** dec-err/symbol from Part A′ (labeled), not a guess:
v1 ≈ 0.032, Rimekey2 ≈ 0.043, Rimekey3/bigram ≈ 0.054 per symbol.

| Variant | Rule (1 sentence) | Look-ups / letter (square + strip) | Memorization load | Expected error rate — **SIMULATED dec err/sym** (Part A′) | Security gained | Honest ceiling |
|---|---|---|---|---|---|---|
| **v1** | shift by sum of two previous ciphertext letters | **2** (2 square, 0 strip) | 2-letter primer only (`26^2` = 676) | **0.032** (lowest) | none — **broken**: keystream is public, CO recovers all but 2 letters (`rimekey_v1_broken`; CAS corrupted-fraction 0.000) | no confidentiality; teaching only |
| **Rimekey2** | ...but look the sum up in your secret alphabet first | **3** (2 square, 1 strip) | 1 keyed alphabet, `26!` keyspace | **0.043** (one strip look-up) | defeats the CO break (`rimekey2_defeats_keyless_attack`; CAS corrupted-fraction 0.000 -> **0.963**) | **monoalphabetic feedback**: ~**26** KP letters sweep the range and recover `pi` entrywise |
| **RimekeyNL rung 1** (non-affine `pi`) | Rimekey2 with a *non-affine* keyed alphabet | **3** (same as Rimekey2 if `pi` is a lookup strip) | 1 keyed (non-affine) alphabet | **~0.043** (≈ Rimekey2) | additionally defeats the **linear/affine 2-crib shortcut** (`pi_quad_not_affine`, `quad_not_two_crib_determined`) — an affine `pi` fell to just 2 cribs; non-affine forces the full sweep | still monoalphabetic: ~26 KP recover it entrywise (rung 1 closes the *linear* shortcut, not KP). Use a **lookup** alphabet, not `x^2` (the `Delta=13` collapse makes the quadratic differentially degenerate, DU=26 vs ~10 for a keyed lookup) |
| **Rimekey3** (bigram) | ...key the feedback on **both** previous letters, two secret-alphabet look-ups | **4** (2 square, 2 strip) | 1 keyed alphabet (used twice) | **0.054** (two strip look-ups) | raises the **KP bar from ~26 values toward ~676 pairs** (`rimekey3_feedback_not_through_sum`; CAS: all 26 sum-classes split) | still classical-strength, still one keyed alphabet; not computer-strong |
| **Rimekey4** (self-modifying strip) | Rimekey2 + **advance the strip each letter** by a keyed rule | **3** look-ups **+ 1 strip-advance** | 1 keyed alphabet + live strip state | **0.061** (highest) — *and* a **catastrophic message-failure rate that COMPOUNDS with length** (Part A′) | raises KP bar (676 → 677) via the moving strip | **error-fragile**: proven **unbounded forward** window — one slip loses the whole tail; not self-synchronizing |

### The criterion-5 trade-off, per variant
- **v1 -> Rimekey2:** +1 strip look-up/letter and one memorized alphabet buys the *entire*
  jump from "no confidentiality" to "CO-secure." This is the single highest-value step on
  the frontier — you cannot skip it, and everything after it is incremental.
- **Rimekey2 -> rung 1:** *free* in hand-effort if `pi` is already a lookup strip (a
  keyword-mixed row is non-affine anyway), and it closes the cheap linear 2-crib attack.
  There is essentially no reason not to take it — just build `pi` as a mixed permutation,
  not an arithmetic `(a x + b)`.
- **rung 1 -> Rimekey3:** +1 more strip look-up/letter (2 -> 4 total look-ups) buys the KP
  bar rising `26 -> 676`. This is the one real speed/error cost on the ladder, and whether
  it is worth it depends on the threat: against an adversary who can gather cribs, yes;
  for casual privacy, Rimekey2/rung-1 is already the sweet spot.

### Alphabet-size interaction (THEORY §11, task #41 — see `notes/alphabet-expansion.md`)
Every row above assumes the 26-letter square. The full study (`alphabet-expansion.md`, backed by
`rocq/theory/Modulus.v` 0-axiom + `cas/37_alphabet_expansion.gp` 24/24) quantifies the trade for
`m ∈ {26, 32, 52, 62}`; the ergonomic conclusions that feed this frontier:
- **Bigger square = slower + more error, quadratically.** The tabula recta is `m²` cells:
  676 (A26) → 1024 (P32) → **2704** (`a-zA-Z`, exactly **4×** A26) → 3844 (`a-zA-Z0-9`, 5.7×).
  Case *doubles each axis* → **quadruples** the square and roughly doubles column-scan time;
  this hits the *strip* look-ups hardest, so it penalizes Rimekey2/Rimekey3 more than v1, and
  breaks the "reconstruct from `m` shifted alphabets" memorizability that is Rimekey's premise.
- **Case is +1.000 bit/symbol, digits only +0.254** (CAS §4) — and the case bit is real *only if
  used semantically*: cosmetic (sentence-initial) case barely moves the unigram IoC (0.0653 →
  0.0591) and is itself predictable structure, whereas semantic 50/50 case ~halves it (→ 0.0326)
  but still never reaches the `1/52` floor (the `Confusion.v` frequency weakness survives at every
  `m`). Digits add the *least* entropy.
- **Glyph confusion — digits are the worst.** `0/O`, `1/I/l`, `2/Z`, `5/S`, `8/B` cause
  transcription slips at exactly the feedback positions, which then spread across the `{j,j+1,j+2}`
  window on decrypt. A26 has essentially none; adding case adds `I/l`; adding **digits** adds all
  the dangerous pairs. So digits cost **more confusion, less entropy, and more square** — a net
  loss on every axis.
- **Two ways to grow without paying the case tax:** a **confusable-pruned `m ≈ 32`** (Crockford
  base32 drops `I L O U`, only a 1.5× square, "any odd multiplier", *fewer* confusables than
  A26-with-case) for alphanumeric data; or a **figure-shift** (Baudot-style `ESC`/mode toggle) that
  encodes the occasional capital/digit *inside* the `m = 26` square — keeping the small square, the
  `26!` keyed alphabet, and the bounded-error window intact (at ~2 symbols per digit, and with a
  mode-error that is *not* bounded, so use it only when case/digits are rare).
- **Recommendation for hand use:** keep `m = 26`; figure-shift rare case/digits; reach for a pruned
  base32 only when the plaintext is naturally alphanumeric; never add digits to the cipher alphabet.
  Any expansion should still be evaluated **on this same Part A protocol** — seconds/letter and
  error-rate deltas are the deciding numbers.

### Frontier conclusion — RE-VALIDATED against the SIMULATED error rates (task #12)

**The sweet spot survives.** Against the Part A′ SIMULATED numbers, **Rimekey2 with a
keyword-mixed (non-affine) keyed alphabet remains the usability sweet spot.** It costs one
memorized alphabet and one extra strip look-up over the broken v1 — the sim prices that at
**+1.6 s/symbol and +0.011 err/symbol** (v1 0.032 → Rimekey2 0.043 dec err/sym) — yet it
crosses the decisive ciphertext-only line (CAS corrupted-fraction 0.963) *and*, for free,
defeats the linear 2-crib shortcut. Crucially, Rimekey2 keeps the **proven bounded error
window**, so its message-level catastrophic-failure rate is **0 at every length** (Part A′):
its per-symbol error is a *local, self-correcting* garble, not a message-killer. The modest
per-symbol error increase does **not** flip the verdict — a ~4 % per-symbol slip that the
cipher resyncs is an acceptable price for CO security.

**Rimekey3/bigram** stays the right choice only under a known-plaintext threat where the
operator can absorb the second strip look-up (the sim prices the rung at another +1.6 s/symbol
and +0.011 err/symbol to buy the `26 → 676` KP bar) — and, importantly, the bigram **keeps the
bounded window** (catastrophic failure 0 at every length), so it is a *safe* upgrade.

**Rimekey4 is NOT worth it for a human, and the SIMULATED failure-vs-length curve makes this
sharper than the modeled frontier could.** Its nonlinear variant buys the widest KP bar
(676 → 677), but the sim shows the price is not just +0.6 s/symbol and the highest per-symbol
error (0.061) — it is a **catastrophic message-failure rate that compounds with length**: ~18 %
at 10 letters, ~87 % at 100, ≈100 % at 500 (Part A′), because the proven **unbounded forward
window** turns any single strip-advance slip into total loss of the tail. A human on paper *will*
slip; on a self-syncing variant the slip costs three garbled letters, on Rimekey4 it costs the
message. **Verdict: the nonlinear KP gain is NOT worth the self-sync loss for hand use.** The
bigram's bounded 3-wide window at a marginally lower KP bar is the correct choice whenever the
channel is noisy or the message is long — which, for a hand cipher, is the normal case. Reach
for Rimekey4 only on a *clean* channel with *short* messages where KP resistance is paramount.
v1 is teaching-only.
