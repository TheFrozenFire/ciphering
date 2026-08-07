# L-gram hand-usability: the practical ceiling on L, and whether a cheaper rule exists

This note answers two questions for the L-gram feedback family
(`rocq/theory/RimekeyLgram.v`, THEORY §27):

1. **How large an `L` can a human sustain by hand** before the per-symbol time/error makes the
   cipher unusable? (The *practical ceiling*, a SIMULATED finding.)
2. **Is there a memorizable keyed L-gram RULE cheaper than `L` literal nested `pi`-lookups**
   (a running sum, a keyed slide, a position-weighted sum)? (A design exploration, prototyped.)

Everything here labeled SIMULATED is a Monte-Carlo estimate from stated inputs, not a live human
trial. The error-*window* it consumes (`L+1`, self-correcting) is **proven**
(`RimekeyLgram.rimekey_lgram_error_prefix_unaffected` / `_resynchronizes`), not simulated.

---

## Part 1 — The practical ceiling on L (SIMULATED)

`usability/sim_lgram.py` reuses `usability/sim_usability.py`'s model-input block verbatim
(per-op look-up times ~1.2–2.2 s, per-op slip ~0.6–2.0 %, a decipher subtract-look-up penalty,
A26 confusables = 0) and adds **one new, explicitly-stated assumption**: a *nested* strip read
(you must hold the running fold value and sum it on the square before reading `pi`) costs a little
more than an independent one — modeled as `NEST_TIME_FACTOR = 1.15`, `NEST_ERR_FACTOR = 1.25`. The
ceiling is robust to the exact surcharge because it follows from the **linear-in-`L`** growth of
look-ups, not the precise constant.

Per-symbol procedure for lookback `L`: one innermost strip read, then `(L-1)` folds each costing a
square-sum + a nested strip read, then the (en/de)cipher square, then the write. The headline
"lookups" integer follows the frontier note's coarse convention (`L+2` at `L≥2`: bigram `L=2`→4,
L-gram `L=3`→5); the **timing** model charges every intermediate square-sum honestly.

### SIMULATED per-symbol effort, swept L = 1..5 (default inputs, 200k trials/symbol)

| L | lookups | err-window (proven `L+1`) | enc s/sym | **dec s/sym** | enc err/sym | **dec err/sym** | local-garble footprint `e·(L+1)` |
|---|---|---|---|---|---|---|---|
| 1 | 2 | 2 | 4.70 | **5.47** | 0.0276 | **0.0310** | 0.062 |
| 2 (bigram) | 4 | 3 | 8.74 | **9.51** | 0.0517 | **0.0548** | 0.164 |
| **3** | 5 | 4 | 12.78 | **13.55** | 0.0755 | **0.0783** | 0.313 |
| 4 | 6 | 5 | 16.82 | **17.59** | 0.0985 | **0.1001** | 0.500 |
| 5 | 7 | 6 | 20.86 | **21.63** | 0.1207 | **0.1216** | 0.730 |

Catastrophic (tail-destroying) message-failure vs length is **flat 0 at every L and every length**
(10…500) — the L-gram self-syncs at every `L` (the bounded window `L+1` is proven), exactly the
flat-0 the base sim proves for the self-syncing family, now generalized. This is the crux contrast
with Rimekey4, whose unbounded window compounds to ~1 with length. The L-gram climbs the KP axis
**without** that fragility.

### The practical ceiling: **L = 3** (SIMULATED)

Using stated usability thresholds — **dec ≤ 15 s/symbol AND dec err ≤ 0.10/symbol** (defensible,
not measured: above ~15 s/sym a 100-letter decipher is ~25 min of unbroken table work and the rhythm
collapses; above ~10 % per-symbol error the operator is re-reading so much that throughput and
confidence collapse) — the sweep finds:

- **L = 3 is the last usable rung** (dec 13.55 s/sym, dec err 0.078/sym — both under the wall).
- **L = 4 crosses the wall** (dec 17.6 s/sym > 15 s **and** dec err 0.100/sym ≥ 0.10).

So the **practical hand-computability ceiling is L = 3** (window 4, KP ceiling `26³ = 17576`). This
matches the a-priori expectation (~L=3). `L = 2` (the bigram) and `L = 3` are the hand-doable rungs;
`L ≥ 4` is off the paper-usable frontier — the nested look-ups per symbol (and the running-value
hold tax) make each symbol take ~18 s and slip ~10 %, at which point the cipher is a computer's job.

> Honest scope: the **placement** of the seconds/error numbers is SIMULATED (as good as the stated
> inputs and the nested surcharge). The **shape** — linear growth in `L`, flat-0 catastrophic failure
> — is structural: it follows from the look-up count and the *proven* bounded window, not the
> constants. Re-running with a different (still-plausible) surcharge moves the absolute seconds but
> not the ceiling's location by more than ±1 in `L`. A live trial (`notes/rimekey-usability.md`
> Part A, extended to the L-gram) is the way to turn this into a measured ceiling.

---

## Part 2 — Is there a memorizable L-gram RULE cheaper than L nested lookups?

The nested fold costs `L` strip reads per symbol — the dominant hand cost and the thing driving the
ceiling. Could a cleverer *memorizable* rule key the shift on the last `L` ciphertext letters for
**fewer** reads at the **same** KP bar? Three candidates were prototyped
(`/tmp` exploration, reproduced in `usability/rimekey_tool.py`'s rule set is the NESTED baseline;
the candidates are here):

| Rule | Definition (shift `k`) | strip reads/sym | Self-syncs? (bounded `L+1`) | **Realized KP bar** |
|---|---|---|---|---|
| **NESTED** (baseline) | `pi(c₁ + pi(c₂ + pi(… + pi(c_L))))` | **L** | yes (proven) | `26^L` distinct raw grams |
| RUNSUM | `pi((c₁+c₂+…+c_L) mod 26)` | 1 | yes | **26** (monoalphabetic wall) |
| KSLIDE | `(pi(c₁) + c₂ + … + c_L) mod 26` | 1 | yes | **26** |
| POLYPI | `pi((1·c₁ + 2·c₂ + … + L·c_L) mod 26)` | 1 | yes | **26** |

**Result: no single-read rule reaches the L-gram's KP bar.** Every candidate that funnels the
`L`-letter window through **one** `mod 26` value *before* the (single) `pi` read collapses the
known-plaintext bar to **26** — the same monoalphabetic wall Rimekey2 hit (THEORY §10) — *regardless
of `L`*. The attacker sweeps that single funnel value in `[0,26)` and recovers the shift-map with ~26
cribs; widening `L` adds no unknowns because the window is summed away before the key touches it. So
RUNSUM/KSLIDE/POLYPI are **cheaper per symbol but strictly worse per KP bar**: they buy nothing on
the axis the L-gram exists to climb. (POLYPI's position weights do not help: a linear form over the
window is still a single funnel value into one `pi`.)

**Verdict: the nested `L`-lookup rule is the cheapest memorizable rule that actually climbs the KP
axis.** The `L` reads are not wasteful; they are *what makes the shift depend on the whole `L`-gram
rather than a lossy summary of it*. There is no free lunch: the KP bar you can buy is bounded by the
number of times the secret alphabet touches the window, and each touch is one strip read.

### An honest refinement of the `26^L` claim (the fold's own structural cap)

While probing spread I found a subtlety worth stating (it does **not** contradict the Rocq
`lgram_kp_ceiling`, which correctly bounds the number of *distinct residue `L`-grams* at `26^L` and
proves the `L`-gram code injective — both true). The nested fold `k = pi(c₁ + pi(inner))` makes the
shift a function of the pair `(c₁, innerfold)` where `innerfold ∈ [0,26)`. So the shift takes at most
**`26·26 = 676` distinct behaviors for ANY `L ≥ 2`** — the fold collapses the inner `L−1` letters
into a single residue before the outermost `pi`. Two honest KP numbers therefore bracket the truth:

- **Naive entrywise bar = `26^L`** (the Rocq ceiling): an attacker that records `(raw L-gram → k)`
  and can only predict `L`-grams it has *seen* must observe up to `26^L` distinct raw grams — because
  it cannot compute `innerfold` without already knowing `pi`. This is the bar a coupon-collecting
  cribber actually pays.
- **Structural bar = `676`**: an attacker that has reverse-engineered the fold form *and* recovered
  `pi`'s inner action could predict every shift from the `676` distinct `(c₁, innerfold)` fibers.

The real attacker sits **between** these, closer to the structural cap the more it exploits the known
fold shape. So the practical KP gain of `L = 3` over the bigram is best stated as **"forces the
cribber to cover `17576` distinct raw ciphertext trigrams rather than `676` raw bigrams"** (a real,
larger data requirement), *not* as "676 → 17576 independent key unknowns." The honest headline: the
L-gram raises the *raw-crib coverage* requirement to `26^L`, but its *algebraic* shift diversity is
capped at `676` by the two-deep fold — so most of the `L>2` benefit is data-coverage, not new key
degrees of freedom. This is the same spirit as `RimekeyLgram.lgram_spread_condition`'s honest flag,
sharpened: a spreading `pi` is necessary but the fold's depth-2 collapse is a further cap.

This refinement strengthens, not weakens, the ceiling verdict: since the *algebraic* KP diversity
saturates at `676` for `L ≥ 2`, and the *hand cost* grows linearly in `L`, the **cost/benefit of
climbing past `L = 3` is poor even before the usability wall** — you pay one more strip read per
symbol for raw-coverage that a determined cribber erodes toward the `676` structural floor. `L = 3`
is the sweet spot on the L-axis for both reasons: it is the last hand-usable rung, and it is roughly
where the marginal algebraic KP gain flattens.

---

## Reproduce

```
uv run usability/sim_lgram.py            # the sweep + ceiling + self-checks (12/12)
uv run usability/rimekey_tool.py --demo  # reference tool: validates the Rocq vectors (10/10)
gp -q cas/52_lgram_usability.gp          # closed-form cross-check of the sim (CAS)
```
