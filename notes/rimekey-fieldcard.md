# Rimekey field cards (one screen per variant)

Pen-and-paper operating cards for the Rimekey family. All arithmetic is done **on the
tabula recta** (the 26x26 Vigenère square) — never in your head. Letters are residues
A=0, B=1, ..., Z=25; the square cell at (row `p`, col `k`) reads `(p+k) mod 26`, which is
exactly the group operation `mshift 26 k p` (proved: `HandCipher.tabula_is_mshift`).

**The one tool.** A tabula recta: 26 rows, each the alphabet cyclically shifted one more
than the row above. Encipher = "row = plaintext letter, column = shift letter, read the
cell." Decipher = "in the *shift-letter's row*, find the ciphertext letter along the row;
its column heading is the plaintext letter" (this is `munshift`, subtraction on the
square). Memorize nothing but the square's construction rule and your key.

The three cards below are the security ladder (THEORY.md §§9-11). Each adds one memorized
element for one named attack closed. Cross-checked worked examples: `rimekey-worked-examples.md`.

---

## Card A — Rimekey v1 (TEACHING ONLY; BROKEN)

> **Do not use for secrets.** v1's keystream is a function of the *ciphertext alone*, so
> anyone holding the ciphertext recovers all but the first two letters with no key
> (`HandCipher.rimekey_v1_broken`, THEORY §9). It is here only to teach the mechanism.

**Rule (one sentence).** Prime with a two-letter key word; to encipher each next letter,
shift it by the **sum of the two previous ciphertext letters**.

**Secret to carry.** A two-letter primer (e.g. DO). Keyspace only `26^2 = 676` — hand-
brute-forceable. Nothing else memorized.

**Per-letter procedure (on the square).**
1. First two letters: shift plaintext by primer letter 1, then primer letter 2 (two square
   look-ups: row = plaintext, column = primer letter, read cell). Write the ciphertext.
2. Every later letter `i`: form the **shift letter** = sum of the two ciphertext letters
   just written — look up their sum on the square (row = `c_{i-1}`, column = `c_{i-2}`,
   read the cell; this is `(c_{i-1}+c_{i-2}) mod 26`, no mental addition). Then encipher:
   row = plaintext letter, column = that shift letter, read the cell.
3. Decipher: same shift letter (computed from the *received* ciphertext), but subtract on
   the square instead of add.

**Two square look-ups per letter** (one to build the shift, one to (de)encipher). Uniform
rhythm, no scratch layout — the two-back ciphertext is right there on the page.

**Recovery on a miskey.** A single wrong ciphertext letter at position `j` corrupts exactly
the decrypt window `{j, j+1, j+2}` (the letter itself, plus the two that use it as a shift),
then **resynchronizes**: positions `>= j+3` decrypt correctly again
(`rimekey_error_prefix_unaffected` + `rimekey_error_resynchronizes`). Nothing before `j` is
touched. Worked example in `rimekey-worked-examples.md` (§miskey).

---

## Card B — Rimekey2 (KEYED; the usable baseline)

> Defeats the v1 ciphertext-only break (`Rimekey2.rimekey2_defeats_keyless_attack`,
> THEORY §10). Honest ceiling: the feedback is *monoalphabetic*, so ~26 known-plaintext
> letters that sweep the feedback range recover the secret alphabet entrywise. Secure
> against **ciphertext-only**, not against **known-plaintext**.

**Rule (one sentence).** As v1, but before shifting, **look the ciphertext-sum up in your
secret alphabet** and shift by what you read.

**Secret to carry.** A **keyed alphabet** `pi`: a permutation of A..Z you memorize as a
keyword-mixed row. Keyspace up to `26!`.

*How to build/lay out the keyed alphabet.* Pick a key phrase, e.g. `RIMEKEY CIPHER`.
Write it out dropping repeats: `R I M E K Y C P H`. Then append the rest of the alphabet
in order, skipping letters already used: `... A B D F G J L N O Q S T U V W X Z`. The full
row is your `pi`:

```
input   A B C D E F G H I J K L M N O P Q R S T U V W X Y Z
pi(in)  R I M E K Y C P H A B D F G J L N O Q S T U V W X Z    (illustrative)
```

Lay it as a two-row strip taped above the tabula recta: top row = plain index (the
feedback sum), bottom row = the shift letter you actually use. One extra look-up, no
arithmetic.

**Per-letter procedure (on the square).**
1. First two letters: shift by the two primer letters (as v1).
2. Later letter `i`: (a) form the ciphertext-sum letter `s = (c_{i-1}+c_{i-2}) mod 26` on
   the square (row `c_{i-1}`, col `c_{i-2}`). (b) Read `pi(s)` off your keyed-alphabet
   strip — **this is the shift letter**. (c) Encipher: row = plaintext, column = `pi(s)`,
   read the cell.
3. Decipher: identical, subtract on the square at step (c).

**Three look-ups per letter** (sum on square, `pi` on strip, (de)encipher on square).

**Recovery on a miskey.** Same bounded `{j, j+1, j+2}` window and resynchronization as v1 —
the keyed alphabet is applied to the *same* public feedback positions, so locality is
unchanged (`Rimekey2.rimekey2_error_prefix_unaffected`; forward resync mirrors v1).

---

## Card C — Rimekey3 / bigram feedback (STRONGEST hand rung)

> Raises the known-plaintext bar from ~26 values toward ~676 pairs
> (`RimekeyNL.rimekey3_feedback_not_through_sum`, THEORY §11). Still not computer-strength;
> it is the strongest of this family a person can run unaided.

**Rule (one sentence).** As Rimekey2, but the shift is **two keyed look-ups**: look the
second-back ciphertext letter up in your secret alphabet, add the previous ciphertext
letter, then look *that* up in the secret alphabet — shift by the result.

**Secret to carry.** The same keyed alphabet `pi` (one memorized row), used twice. Keyspace
`26!` as before; the gain is in *how* it is applied.

**Why it is stronger (and why it stays hand-friendly).** The shift letter is
`tbl(c_{i-1}, c_{i-2}) = pi( (c_{i-1} + pi(c_{i-2})) mod 26 )`. Because `c_{i-2}` passes
through `pi` **before** the sum, the shift does **not** factor through `c_{i-1}+c_{i-2}`:
equal-sum pairs give different shifts (certificate: `(0,1)` and `(1,0)`, equal sum 1, give
2 vs 1). So an analyst can no longer treat the key as 26 unknowns indexed by the sum — it
is a genuine function of the 676 letter *pairs*. Cost to the hand: exactly **one more
strip look-up** per letter.

**Per-letter procedure (on the square + strip).**
1. First two letters: primer shifts.
2. Later letter `i`: (a) read `pi(c_{i-2})` off the strip. (b) On the square, add the
   previous ciphertext letter: row `c_{i-1}`, col `pi(c_{i-2})`, read the sum cell `s`.
   (c) Read `pi(s)` off the strip — **the shift letter**. (d) Encipher: row = plaintext,
   column = `pi(s)`, read the cell.
3. Decipher: identical, subtract at step (d).

**Four look-ups per letter** (strip, square-add, strip, (de)encipher).

**Recovery on a miskey.** Same bounded window `{j, j+1, j+2}` then resync — the feedback
still reads only the two previous ciphertext letters, so a lone error washes out in two
steps (round-trip and self-sync inherited: `RimekeyNL.rimekey3_roundtrip`; locality
identical to v1/Rimekey2).

---

### Modulus / alphabet caveat (THEORY §11, task #41)
These cards assume the 26-letter square. A larger alphabet (`[a-zA-Z]`, `[a-zA-Z0-9]`)
means a **bigger square = slower look-ups and more transcription error**, and introduces
**glyph confusion** (0/O, 1/I/l, 5/S). Note also `26 = 2*13` is hostile to *quadratic*
nonlinearity (the `Delta=13` collapse, THEORY §11) — which is why these cards use a
**keyed lookup alphabet**, not an arithmetic S-box: it is both easier by hand and
differentially stronger.
