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

## Part B — Frontier summary (hand-effort vs security gained)

Hand-effort from Part A's look-up counts and memorization load; security from THEORY §§9-11
and the CAS numbers. "KP" = known-plaintext; "CO" = ciphertext-only.

| Variant | Rule (1 sentence) | Look-ups / letter (square + strip) | Memorization load | Expected error rate (relative) | Security gained | Honest ceiling |
|---|---|---|---|---|---|---|
| **v1** | shift by sum of two previous ciphertext letters | **2** (2 square, 0 strip) | 2-letter primer only (`26^2` = 676) | lowest | none — **broken**: keystream is public, CO recovers all but 2 letters (`rimekey_v1_broken`; CAS corrupted-fraction 0.000) | no confidentiality; teaching only |
| **Rimekey2** | ...but look the sum up in your secret alphabet first | **3** (2 square, 1 strip) | 1 keyed alphabet, `26!` keyspace | low-moderate (one strip look-up) | defeats the CO break (`rimekey2_defeats_keyless_attack`; CAS corrupted-fraction 0.000 -> **0.963**) | **monoalphabetic feedback**: ~**26** KP letters sweep the range and recover `pi` entrywise |
| **RimekeyNL rung 1** (non-affine `pi`) | Rimekey2 with a *non-affine* keyed alphabet | **3** (same as Rimekey2 if `pi` is a lookup strip) | 1 keyed (non-affine) alphabet | ~ Rimekey2 | additionally defeats the **linear/affine 2-crib shortcut** (`pi_quad_not_affine`, `quad_not_two_crib_determined`) — an affine `pi` fell to just 2 cribs; non-affine forces the full sweep | still monoalphabetic: ~26 KP recover it entrywise (rung 1 closes the *linear* shortcut, not KP). Use a **lookup** alphabet, not `x^2` (the `Delta=13` collapse makes the quadratic differentially degenerate, DU=26 vs ~10 for a keyed lookup) |
| **Rimekey3** (bigram) | ...key the feedback on **both** previous letters, two secret-alphabet look-ups | **4** (2 square, 2 strip) | 1 keyed alphabet (used twice) | moderate-highest (two strip look-ups) | raises the **KP bar from ~26 values toward ~676 pairs** (`rimekey3_feedback_not_through_sum`; CAS: all 26 sum-classes split) | still classical-strength, still one keyed alphabet; not computer-strong |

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

### Frontier conclusion
**Rimekey2 with a keyword-mixed (non-affine) keyed alphabet — i.e. Rimekey2 = RimekeyNL rung
1 in practice — is the usability sweet spot.** It costs only one memorized alphabet and one
extra strip look-up per letter over the broken v1, yet it crosses the decisive line
(ciphertext-only security, CAS corrupted-fraction 0.963) *and*, for free, defeats the linear
2-crib shortcut when `pi` is a mixed permutation. **Rimekey3** is the right choice only when
the threat model includes known-plaintext and the operator can absorb the second strip
look-up (2 -> 4 look-ups/letter, the ladder's one genuine speed/error cost) to buy the
`26 -> 676` KP bar. v1 is teaching-only.
