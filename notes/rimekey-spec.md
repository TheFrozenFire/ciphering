# Rimekey — canonical specification (the one you would actually adopt)

This is the self-contained, adopt-it-today specification of **Rimekey**, a pen-and-paper cipher
computed entirely on a 26×26 Vigenère square. It distills the whole Rimekey study
(`THEORY.md` §§9–11, 15, 24–25; `HandCipher.v`, `Rimekey2.v`, `RimekeyNL.v`,
`RimekeyFigShift.v`) down to the **one recommended variant**, its exact algorithm, a field card, a
worked example that matches a machine-checked test vector, the figure-shift option for case/digits,
and an honest security summary.

If you read nothing else: **use Rimekey2 with a keyword-mixed keyed alphabet. Keep the alphabet at
26 letters. Handle the occasional capital or digit with figure-shift.**

---

## 0. The recommended variant (and why this one)

**Rimekey2 with a keyword-mixed, non-affine keyed alphabet.** This is the proven Pareto sweet spot
of the family (`THEORY.md` §§10–11, 25; the effort/security frontier):

- **Rimekey v1** (unkeyed feedback) is *broken* — its keystream is a function of the ciphertext
  alone, so an eavesdropper recovers all but the first two letters with no key
  (`HandCipher.rimekey_v1_broken`). Teaching only.
- **Rimekey2** puts a **secret keyed alphabet** in the feedback path and thereby defeats that
  ciphertext-only break (`Rimekey2.rimekey2_defeats_keyless_attack`) for one extra strip look-up per
  letter. This is the usable baseline.
- **Rimekey3** (bigram feedback) and **Rimekey4** (self-modifying alphabet) each raise the
  *known-plaintext* bar further — but at a real cost. Rimekey4's known-plaintext gain in particular
  **destroys bounded self-synchronization** (a single garbled letter no longer heals; the error
  window goes from `{j,j+1,j+2}` to unbounded — `THEORY.md` §25, `Rimekey4Cryptanalysis.v`), and the
  usability study penalizes the extra look-ups. So Rimekey4 is *not* recommended for general use.
- **The L-gram** (`RimekeyLgram.v`, §27) generalizes the bigram to a lookback `L`: key the shift on
  the last `L` ciphertext letters through `L` nested `pi` look-ups. It reaches the known-plaintext
  resistance Rimekey4 chased (`26^L` distinct-`L`-gram raw-crib requirement) **without** the
  self-sync loss — its window stays a **proven bounded** `L+1` and it self-corrects
  (`rimekey_lgram_error_resynchronizes`). It is the *clean* KP climb.

Rimekey2 is the point where you get the ciphertext-only defeat and full **bounded error
self-synchronization** for the least hand effort. Choose your keyed alphabet **non-affine** (a
keyword-mixed row is naturally non-affine) so the affine two-crib shortcut is closed
(`RimekeyNL.pi_quad_not_affine`, `Cryptanalysis.affine_key_determined`).

### Does the L=3 L-gram REPLACE Rimekey2 as the sweet spot? (task #15 verdict, with numbers)

**No for the default; yes as the recommended known-plaintext-threat variant** (replacing both the
bigram and Rimekey4 in that role). The L=3 L-gram is a *clean Pareto improvement over the bigram and
Rimekey4* — higher KP, proven-bounded window — **and** the usability sweep confirms it is hand-doable
(`usability/sim_lgram.py`, cross-confirmed `cas/52_lgram_usability.gp` 22/22). But it does **not**
unseat Rimekey2 as the minimum-effort baseline, because the decisive security jump (the
ciphertext-only defeat) is already bought by Rimekey2 for the *least* hand effort; the L-gram spends
more to buy a KP margin most threat models do not need. The numbers (SIMULATED dec, A26):

| Variant | look-ups | err-window | dec s/sym | dec err/sym | KP requirement | Role |
|---|---|---|---|---|---|---|
| **Rimekey2** | 3 | 3 (proven) | **8.44** | 0.043 | ~26 crib letters | **default baseline** — cheapest ciphertext-only-secure rung |
| bigram (L=2) | 4 | 3 (proven) | 10.04 | 0.054 | 676 raw bigrams | superseded by L=3 for KP |
| **L-gram L=3** | 5 | 4 (proven) | **13.55** | 0.078 | `26³ = 17576` raw trigrams (algebraic cap 676) | **recommended KP-threat variant** |
| Rimekey4 | 3 +advance | **unbounded** | 9.64 | 0.061 | **26** (BROKEN, #16) | **not recommended** (broken to Rimekey2's bar AND self-sync lost) |

Verdict rationale: L=3 costs ~**+5.1 s/symbol over Rimekey2** (8.44 → 13.55 dec) and ~+0.035
err/symbol for its KP climb — real but sustainable (it is under the ~15 s/sym hand-usability wall;
`L = 4` is not, so **L=3 is also the ceiling of the L-axis**). Against a known-plaintext adversary it
Pareto-dominates the bigram (out-secures at +1 look-up) and both out-secures **and** out-robusts
Rimekey4 (`EffortSecurityFrontier.lgram_beats_rimekey4_nl_on_security_and_robustness`). So the
recommendation is a **two-tier** one: *Rimekey2 non-affine as the default; escalate to the L=3 L-gram
(not the bigram, not Rimekey4) when the threat model includes known-plaintext and the operator can
absorb the extra ~5 s/symbol.* Honest KP caveat: the `26³` figure is the raw-trigram coverage a
naive cribber needs; the fold's depth-2 structure caps *algebraic* shift diversity at `676` for any
`L ≥ 2` (`notes/rimekey-lgram-usability.md` Part 2), so a structure-exploiting attacker faces closer
to 676 than 17576 — still well above the bigram's raw-676 and Rimekey2's ~26.

---

## 1. Conventions

- Letters are residues `A=0, B=1, …, Z=25`. All arithmetic is **done on the tabula recta**, never
  in your head.
- The **tabula recta** is the 26×26 Vigenère square: the cell at row `p`, column `k` reads
  `(p + k) mod 26`. This is *exactly* the group operation `mshift 26 k p`
  (`HandCipher.tabula_is_mshift`), and every row is a full permutation of A..Z, so the square is
  reconstructable from memory as 26 cyclically-shifted alphabets.
- **Encipher** = add on the square: `c = (p + k) mod 26` (row = plaintext `p`, column = shift `k`,
  read the cell).
- **Decipher** = subtract on the square: `p = (c − k) mod 26` (in the shift letter's row, find the
  ciphertext letter along the row; its column heading is `p`).

---

## 2. The algorithm (exact)

**Secret material:** a two-letter **primer** (the first two keystream symbols) and a **keyed
alphabet** `π` — a permutation of A..Z you carry as a keyword-mixed strip. Keyspace: up to `26!`
(≈ 88 bits) for the alphabet, plus `26²` for the primer.

**Alphabet modulus:** `m = 26`. The library feedback core (`RocqProofs.FeedbackCipher`) is
parametric over the alphabet modulus `p`; Rimekey instantiates it at **`p = 26`**. Keep it there —
do **not** enlarge the square (see §4).

**Per-letter rule** (one sentence): *sum the two previous ciphertext letters, look that sum up in
your secret keyed alphabet, and shift by what you read.*

Formally, with primer `π₀, π₁`:

```
k_i = primer_i                              for i < 2        (the two primer letters)
k_i = π( (c_{i-1} + c_{i-2}) mod 26 )        for i ≥ 2        (keyed feedback)
c_i = (p_i + k_i) mod 26                                      (encipher: add on the square)
```

**Decipher** is the *same* generator with subtraction, because the shift `k_i` depends only on
ciphertext — which the receiver holds verbatim:

```
k_i as above (regenerated from the received ciphertext)
p_i = (c_i − k_i) mod 26                                      (decipher: subtract on the square)
```

**Per-letter hand cost:** three look-ups — (1) the ciphertext-sum on the square, (2) `π` of that sum
on your strip, (3) the encipher/decipher cell on the square.

### Why it round-trips (and why the key is irrelevant to correctness)

The shift is applied to a value **both parties hold** (the public ciphertext sum), so both realize
the identical shift and `add`/`subtract` cancel on the square. Round-trip therefore holds for **any**
`π` whatsoever: `Rimekey2.rimekey2_roundtrip` (machine-checked, 0 axioms). It is also derived from
the **one** reusable library feedback core — `Rimekey2.rimekey2_roundtrip_via_core` shows Rimekey2
is an *instance* of `RocqProofs.FeedbackCipher.feedback_roundtrip`, so its correctness is not a
one-off induction but a specialization of the general feedback-cipher round-trip.

### Bounded error self-synchronization

A single garbled ciphertext letter at position `j` corrupts **exactly** the decrypt window
`{j, j+1, j+2}` and then **resynchronizes** — positions `≥ j+3` decrypt correctly again, and nothing
before `j` is touched (`Rimekey2.rimekey2_error_prefix_unaffected`; resync mirrors
`HandCipher.rimekey_error_resynchronizes`). This is the hand-error robustness a pen cipher needs, and
it is exactly what Rimekey4 would sacrifice.

---

## 3. Field card (one screen)

```
TOOL:  a tabula recta (26 rows, each the alphabet shifted one more than the row above)
       + a keyed-alphabet strip π (top row = index 0..25, bottom row = shift letter).

KEY:   primer = two letters (e.g. DO);  π = keyword-mixed row (e.g. from "RIMEKEY CIPHER").

BUILD π:  write the key phrase dropping repeats  ->  R I M E K Y C P H
          append the unused letters in order     ->  ... A B D F G J L N O Q S T U V W X Z
          the full 26-letter row IS π (index A..Z on top, this row underneath).

ENCIPHER letter i:
  i = 0,1 : shift by primer letter i         (row=plain, col=primer letter, read cell) -> c_i
  i >= 2  : (a) s = c_{i-1} + c_{i-2}         (row=c_{i-1}, col=c_{i-2}, read cell = the sum)
            (b) k = π(s)                       (read s on the strip)
            (c) c_i = plain + k                (row=plain, col=k, read cell)

DECIPHER letter i:  same k; SUBTRACT at step (c) (in k's row, find c_i, read its column head = plain).

RECOVERY:  one wrong ciphertext letter corrupts only {j, j+1, j+2}, then self-syncs.
```

Full field cards for all three rungs (v1 / Rimekey2 / Rimekey3) are in `rimekey-fieldcard.md`.

---

## 4. Alphabet: keep m = 26, use figure-shift for case/digits

The alphabet-size study (`THEORY.md` §15, `notes/alphabet-expansion.md`, `Modulus.v`) concludes:
**do not enlarge the square.** Case adds +1 bit/symbol only if used *semantically*; digits add only
+0.25 bit and the *most* glyph confusion (`0/O 1/I/l 2/Z 5/S 8/B`); and a 52×52 square is 4× the
area — no longer memorizable, which is Rimekey's whole ergonomic premise.

Instead, carry case/digits with a **Baudot / telegraph figure-shift** layer (`RimekeyFigShift.v`),
which keeps `m = 26`:

- Reserve one residue as a **SHIFT** symbol (the spec uses residue 25). A SHIFT toggles between a
  **letters bank** and a **figures bank** (digits / uppercase); each bank holds 25 ranks (0..24).
- To write a symbol from the other bank, emit one SHIFT, then the symbol; a **contiguous run** in
  one bank shares a single leading SHIFT. Decoding mirrors it: a SHIFT toggles the mode, any other
  residue is a bank symbol.
- This is a **plaintext pre-encoding**, orthogonal to the cipher. The cipher still runs on an
  ordinary 26-letter text (`figshift_stream_is_text`), so the **square stays exactly 26×26** and
  Rimekey2's entire security story is **inherited verbatim** — the SHIFT symbol is just a plaintext
  letter to the cipher (`figshift_cipher_roundtrip`).

**Overhead is per-run, not per-figure** (`encode_length_bound`, `figures_run_costs_two`): a run of
`r` digits costs **2** shift symbols total (one to enter figures, one to return to letters),
*independent of `r`* — not 2 per digit. Worst case (fully alternating banks) at most doubles the
length (`encode_length_worstcase`). So figure-shift is the right tool when case/digits are **rare**;
digit-dense text (coordinates, codes) should instead use a natively larger, confusable-pruned
alphabet (Crockford base32, `m ≈ 32`).

**Honest caveat:** a corrupted SHIFT flips the mode for a whole run — an *encoding-layer* error that
is **unbounded**, unlike the cipher layer's bounded `{j,j+1,j+2}` self-sync window. Figure-shift
preserves the cipher's security; it does not extend the cipher's error-bounding to the encoding it
sits above.

---

## 5. Worked example (matches a machine-checked Rocq test vector)

Encipher `HELLOWORLD` with primer `DO`, using **v1's** feedback shown here for a fully hand-traceable
walk (Rimekey2 adds the `π` strip look-up between the sum and the shift — see
`rimekey-worked-examples.md` §4 for a Rimekey2 trace against `msg_cex`).

Primer `DO = [3;14]`, plaintext `HELLOWORLD = [7;4;11;11;14;22;14;17;11;3]`:

| i | plain | shift derivation | shift k | cipher `(p+k)%26` |
|---|---|---|---|---|
| 0 | 7 (H)  | primer[0]             | 3 (D)  | 10 (K) |
| 1 | 4 (E)  | primer[1]             | 14 (O) | 18 (S) |
| 2 | 11 (L) | c1+c0 = 18+10 = 28→2  | 2 (C)  | 13 (N) |
| 3 | 11 (L) | c2+c1 = 13+18 = 31→5  | 5 (F)  | 16 (Q) |
| 4 | 14 (O) | c3+c2 = 16+13 = 29→3  | 3 (D)  | 17 (R) |
| 5 | 22 (W) | c4+c3 = 17+16 = 33→7  | 7 (H)  | 3 (D)  |
| 6 | 14 (O) | c5+c4 = 3+17 = 20     | 20 (U) | 8 (I)  |
| 7 | 17 (R) | c6+c5 = 8+3 = 11      | 11 (L) | 2 (C)  |
| 8 | 11 (L) | c7+c6 = 2+8 = 10      | 10 (K) | 21 (V) |
| 9 | 3 (D)  | c8+c7 = 21+2 = 23     | 23 (X) | 0 (A)  |

**Ciphertext = `K S N Q R D I C V A` = `[10;18;13;16;17;3;8;2;21;0]`.** This equals the pinned Rocq
vector `HandCipher.rimekey_test_vector_ct` (ground truth); decipher returns `HELLOWORLD`
(`rimekey_test_vector_roundtrip`).

**Figure-shift demo** (matches `RimekeyFigShift.demo_encode_value`, CAS `cas/50_figshift.gp`): the
mixed message `a b <1> <2> c` — modeled as Letters(0), Letters(1), Figures(1), Figures(2),
Letters(2), starting in Letters — encodes to residues `[0; 1; 25; 1; 2; 25; 2]` (length 7 = 5
symbols + 2 switches), then round-trips through Rimekey2.

---

## 6. Security summary

**One-line summary:** *ciphertext-only attack defeated; affine two-crib shortcut closed; but a
~26-crib known-plaintext ceiling remains — a classical hand cipher, not computer-strength.*

**What Rimekey2 resists:**
- **Ciphertext-only.** The v1 public-keystream break fails: the feedback runs through the secret `π`,
  so the eavesdropper cannot evaluate the shift (`rimekey2_defeats_keyless_attack`,
  `rimekey2_ciphertext_only_insufficient`).
- **Affine two-crib shortcut.** With a non-affine (keyword-mixed) alphabet, two known-plaintext
  cribs no longer pin the key by linear algebra (`RimekeyNL.pi_quad_not_affine`,
  `quad_not_two_crib_determined`).
- **Kasiski/periodicity.** The ciphertext-fed keystream has no short period, so there is no repeated
  key to attack (CAS `cas/25_rimekey.gp` §4).

**Honest ceilings (do not oversell):**
- **Monoalphabetic known-plaintext wall.** The feedback is a function of the *single* value
  `(c_{i-1}+c_{i-2}) mod 26`, so ~26 known-plaintext letters that sweep the feedback range recover
  `π` entrywise (`THEORY.md` §10; the KP/unicity ruler, §24). Rimekey3 raises this toward 676 pairs and
  the L-gram to `26^L` (§27); Rimekey4-nonlinear does NOT help — it was broken (#16, §28) and unwinds to
  the same kp=26 as Rimekey2 while also losing self-sync. None reach computer-strength.
- **Frequency signature survives.** Expanding the alphabet dilutes but never destroys the English
  letter skew; the substitution-frequency weakness persists at every `m` (`Confusion.v`).
- **Classical, not computer-strength.** Rimekey is a *hand* cipher: robust, aperiodic, and immune to
  the ciphertext-only break — but a machine with enough known plaintext defeats it. Use it where the
  threat model is a human adversary without your key and without long known-plaintext, not where a
  computer with cribs is in scope.

---

## 7. Crosswalk (spec claim ↔ machine-checked proof ↔ CAS witness)

| Claim | Rocq (0-axiom) | CAS |
|---|---|---|
| tabula recta = Cayley table of (Z/26,+) | `HandCipher.tabula_is_mshift` | `cas/25` §1 |
| Rimekey2 round-trips (any π) | `Rimekey2.rimekey2_roundtrip` | `cas/32` |
| …derived from the library feedback core | `Rimekey2.rimekey2_roundtrip_via_core` | — |
| ciphertext-only break defeated | `Rimekey2.rimekey2_defeats_keyless_attack` | `cas/32` |
| affine 2-crib shortcut closed | `RimekeyNL.pi_quad_not_affine` | `cas/33` |
| bounded {j,j+1,j+2} self-sync | `Rimekey2.rimekey2_error_prefix_unaffected` | `cas/25` §3 |
| ~26-crib KP ceiling | `THEORY.md` §10/§24, `KnownPlaintext.v` | `cas/46` |
| L-gram round-trips (any π, any L) | `RimekeyLgram.rimekey_lgram_roundtrip` | `cas/51`, `usability/rimekey_tool.py` |
| L-gram L=2 coincides with the bigram | `RimekeyLgram.rimekey_lgram_L2_is_bigram` | `cas/51` §2, tool |
| L-gram bounded window `L+1` + resync | `RimekeyLgram.rimekey_lgram_error_resynchronizes` | `cas/51` §4, tool |
| L-gram KP ceiling `26^L` (distinct L-grams) | `RimekeyLgram.lgram_kp_ceiling` | `cas/51` §6 |
| L=3 test vector `[10;18;13;0;19;2;10;22;19;2]` | `RimekeyLgram.rimekey_lgram_L3_vector` | `cas/51` §3, `rimekey_tool.py` |
| L-gram practical hand ceiling **L=3** (SIMULATED) | — (usability, not a theorem) | `usability/sim_lgram.py`, `cas/52` |
| figure-shift layer round-trips | `RimekeyFigShift.figshift_roundtrip` | `cas/50` §1 |
| encoded stream stays a 26-letter text | `RimekeyFigShift.figshift_stream_is_text` | `cas/50` §2 |
| encode → cipher → decode = id | `RimekeyFigShift.figshift_cipher_roundtrip` | `cas/50` §3 |
| overhead is per-run (2/run), not per-figure | `RimekeyFigShift.encode_length_bound`, `figures_run_costs_two` | `cas/50` §4 |

All headline theorems: **0 axioms** (`Print Assumptions` → *Closed under the global context*). CAS:
`cas/50_figshift.gp` **14/14 checks ok**.
