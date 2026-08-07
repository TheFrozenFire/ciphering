# Rimekey worked examples (computed on the square, cross-checked to the Rocq vectors)

Every step below is a tabula-recta look-up, no mental modular arithmetic. Each result is
cross-checked against the pinned Rocq test vectors, which are **ground truth**
(`HandCipher.v`, `Rimekey2.v`). Confirmed matches are stated inline.

Conventions: letters are residues A=0 .. Z=25. Encipher shift = add on the square:
`c = (p + k) mod 26` (row = plaintext `p`, column = shift `k`, read the cell). Decipher =
subtract on the square: `p = (c - k) mod 26` (in the shift letter's row, find the
ciphertext letter along the row; its column heading is `p`).

The **shift letter** is derived per variant:
- v1: `k_i = (c_{i-1} + c_{i-2}) mod 26` (read the sum off the square).
- Rimekey2: `k_i = pi( (c_{i-1} + c_{i-2}) mod 26 )` (sum on square, then keyed strip).
- Rimekey3: `k_i = pi( (c_{i-1} + pi(c_{i-2})) mod 26 )` (strip, square-add, strip).

---

## 1. Rimekey v1 — encipher HELLOWORLD (primer DO)

Primer `DO = [3;14]` (D=3, O=14). Plaintext
`HELLOWORLD = [7;4;11;11;14;22;14;17;11;3]`.

For `i < 2` the shift is the primer letter. For `i >= 2` the shift is the sum of the two
previous **ciphertext** letters (read off the square).

| i | plain p (letter) | shift k derivation | k (letter) | cipher c=(p+k)%26 (letter) |
|---|---|---|---|---|
| 0 | 7  (H) | primer[0]              | 3  (D) | 10 (K) |
| 1 | 4  (E) | primer[1]              | 14 (O) | 18 (S) |
| 2 | 11 (L) | c1+c0 = 18+10 = 28->2  | 2  (C) | 13 (N) |
| 3 | 11 (L) | c2+c1 = 13+18 = 31->5  | 5  (F) | 16 (Q) |
| 4 | 14 (O) | c3+c2 = 16+13 = 29->3  | 3  (D) | 17 (R) |
| 5 | 22 (W) | c4+c3 = 17+16 = 33->7  | 7  (H) | 3  (D) |
| 6 | 14 (O) | c5+c4 = 3+17 = 20      | 20 (U) | 8  (I) |
| 7 | 17 (R) | c6+c5 = 8+3 = 11       | 11 (L) | 2  (C) |
| 8 | 11 (L) | c7+c6 = 2+8 = 10       | 10 (K) | 21 (V) |
| 9 | 3  (D) | c8+c7 = 21+2 = 23      | 23 (X) | 0  (A) |

**Ciphertext derived: `K S N Q R D I C V A` = `[10;18;13;16;17;3;8;2;21;0]`.**

**CROSS-CHECK (ground truth):** `HandCipher.ct_HELLO = [10;18;13;16;17;3;8;2;21;0]`
(`rimekey_test_vector_ct`). **MATCH — the hand computation equals K,S,N,Q,R,D,I,C,V,A.**

Note on the "sum on the square": e.g. `c1+c0`, read as row S (18), column K (10): the cell
is `(18+10) mod 26 = 2` = C. No carrying, no mod done in the head.

---

## 2. Rimekey v1 — decipher K S N Q R D I C V A (primer DO)

Same shift letters (regenerated from the *received* ciphertext — the recurrence reads
ciphertext, which the receiver holds verbatim), but subtract on the square.

| i | cipher c (letter) | shift k (letter) | plain p=(c-k)%26 (letter) |
|---|---|---|---|
| 0 | 10 (K) | 3  (D, primer)          | 7  (H) |
| 1 | 18 (S) | 14 (O, primer)          | 4  (E) |
| 2 | 13 (N) | 2  (C = 18+10)          | 11 (L) |
| 3 | 16 (Q) | 5  (F = 13+18)          | 11 (L) |
| 4 | 17 (R) | 3  (D = 16+13)          | 14 (O) |
| 5 | 3  (D) | 7  (H = 17+16)          | 22 (W) |
| 6 | 8  (I) | 20 (U = 3+17)           | 14 (O) |
| 7 | 2  (C) | 11 (L = 8+3)            | 17 (R) |
| 8 | 21 (V) | 10 (K = 2+8)            | 11 (L) |
| 9 | 0  (A) | 23 (X = 21+2)           | 3  (D) |

**Recovered plaintext: `H E L L O W O R L D` = `[7;4;11;11;14;22;14;17;11;3]`.**

**CROSS-CHECK:** equals `HandCipher.msg_HELLO` (`rimekey_test_vector_roundtrip`).
**MATCH.**

---

## 3. Rimekey v1 — the miskey / error-window demonstration

Take the correct ciphertext `K S N Q R D I C V A`. Suppose a single ciphertext letter is
garbled in transit at **position j = 4**: `R (17)` is received as `X (23)`. Decipher the
corrupt stream `K S N Q X D I C V A` with primer DO. The shift letters now use the
corrupt `X` wherever they read position 4.

| i | cipher c (letter) | shift k (letter) | plain p (letter) | vs. HELLOWORLD |
|---|---|---|---|---|
| 0 | 10 (K) | 3  (D)  | 7  (H)  | H  ok |
| 1 | 18 (S) | 14 (O)  | 4  (E)  | E  ok |
| 2 | 13 (N) | 2  (C)  | 11 (L)  | L  ok |
| 3 | 16 (Q) | 5  (F)  | 11 (L)  | L  ok |
| 4 | **23 (X)** | 3  (D = 16+13) | 20 (U) | O -> **U  ERR** |
| 5 | 3  (D) | 13 (N = 23+16)  | 16 (Q)  | W -> **Q  ERR** |
| 6 | 8  (I) | 0  (A = 3+23)   | 8  (I)  | O -> **I  ERR** |
| 7 | 2  (C) | 11 (L = 8+3)    | 17 (R)  | R  **resync** |
| 8 | 21 (V) | 10 (K = 2+8)    | 11 (L)  | L  ok |
| 9 | 0  (A) | 23 (X = 21+2)   | 3  (D)  | D  ok |

Corrupt output: `H E L L U Q I R L D`. The error is confined to positions **{4, 5, 6}**
(the garbled letter at 4, plus the two that use it as feedback), then the cipher
**resynchronizes at position 7** — positions `>= 7` are correct again, and everything
before 4 is untouched.

**CROSS-CHECK:** this is exactly the theorems `rimekey_error_prefix_unaffected` (nothing
before j changes) and `rimekey_error_resynchronizes` (positions `>= j+3` agree). Window
`{j, j+1, j+2} = {4,5,6}`, resync at `j+3 = 7`. **MATCH.**

---

## 4. Rimekey2 — encipher with the keyed swap alphabet (the msg_cex vector)

To match the Rocq vector exactly we use the minimal keyed alphabet `pi_swap01`: swap
A<->B, fix every other letter. As a strip:

```
input   A B C D E F ... (rest unchanged)
pi      B A C D E F ...        i.e. pi(A)=B, pi(B)=A, pi(x)=x otherwise
```

Primer `primer00 = [0;0]` (A, A). Plaintext `msg_cex = [0;0;5;7;9]` = `A A F H J`.

For `i >= 2` the shift is `pi( (c_{i-1}+c_{i-2}) mod 26 )`: form the ciphertext-sum on the
square, then look it up on the swap strip.

| i | plain p (letter) | sum s=(c_{i-1}+c_{i-2})%26 | pi(s) = shift k (letter) | cipher c=(p+k)%26 (letter) |
|---|---|---|---|---|
| 0 | 0 (A) | — (primer) | 0 (A) | 0 (A) |
| 1 | 0 (A) | — (primer) | 0 (A) | 0 (A) |
| 2 | 5 (F) | 0+0 = 0    | pi(0)=1 (B)  | 6  (G) |
| 3 | 7 (H) | 6+0 = 6    | pi(6)=6 (G)  | 13 (N) |
| 4 | 9 (J) | 13+6 = 19  | pi(19)=19 (T)| 2  (C) |

Notice position 2: the sum is 0 (A), but the swap sends `pi(0)=1` (B), so the shift is B,
not A — this is where the secret enters and where the v1 attack fails.

**Ciphertext derived: `A A G N C` = `[0;0;6;13;2]`.**

**CROSS-CHECK (ground truth):** this reproduces `Rimekey2.msg_cex` under `pi_swap01` and
`primer00`; the theorem `rimekey2_defeats_keyless_attack` pins position 2. **MATCH.**

*Decipher* is the same generator with subtraction: shifts `A, A, B, G, T`; subtracting them
from `A A G N C` on the square returns `A A F H J = [0;0;5;7;9]`
(`rimekey2_roundtrip`). **MATCH.**

---

## 5. Rimekey2 — why the ciphertext-only (keyless) attack fails here

The v1 attacker assumes the *unkeyed* feedback `k = (c_{i-1}+c_{i-2}) mod 26` (no `pi`) and
primer-empty, so it computes `p_hat_i = (c_i - (c_{i-1}+c_{i-2})) mod 26`. On our
ciphertext `A A G N C`:

| i | c_i | assumed k = c_{i-1}+c_{i-2} | p_hat=(c_i-k)%26 | true p | agree? |
|---|---|---|---|---|---|
| 2 | 6 (G)  | 0 (A) | 6 (G) | 5 (F) | **NO** (off by pi(0)-0 = 1) |
| 3 | 13 (N) | 6 (G) | 7 (H) | 7 (H) | yes (pi fixes 6) |
| 4 | 2 (C)  | 19 (T)| 9 (J) | 9 (J) | yes (pi fixes 19) |

The attacker recovers `p_i + pi(s_i) - s_i`, which is wrong exactly where `pi(s_i) != s_i`
(here position 2). With a *full* keyed alphabet (not the minimal swap) it errs almost
everywhere — CAS measures the corrupted fraction jumping from 0.000 (v1) to 0.963
(THEORY §10). **This is the security gain over v1, made concrete.**

---

## 6. Rimekey3 — the bigram step (illustrative)

Using the same swap alphabet as `pi`, the shift is
`tbl(c_{i-1}, c_{i-2}) = pi( (c_{i-1} + pi(c_{i-2})) mod 26 )`. The certificate that this
does not collapse to the sum: take the two equal-sum pairs `(c_{i-1},c_{i-2}) = (0,1)` and
`(1,0)` (both sum 1).

- `tbl(0,1) = pi( (0 + pi(1)) mod 26 ) = pi( (0 + 0) ) = pi(0) = 1` (shift B).
- `tbl(1,0) = pi( (1 + pi(0)) mod 26 ) = pi( (1 + 1) ) = pi(2) = 2` (shift C).

Same sum, **different shift** (B vs C) — so the key is no longer 26 unknowns indexed by the
sum but a function of the 676 letter *pairs*. Hand cost: one extra strip look-up per letter.

**CROSS-CHECK:** matches `RimekeyNL.rimekey3_feedback_not_through_sum` (witness pairs
`(0,1)` and `(1,0)`, shifts differ). **MATCH.**

---

## Summary of confirmed matches
- v1 HELLO ciphertext = **K S N Q R D I C V A** = `[10;18;13;16;17;3;8;2;21;0]` — matches
  `HandCipher.ct_HELLO`.
- v1 round-trip returns `HELLOWORLD` — matches `msg_HELLO`.
- v1 miskey at j=4 corrupts exactly `{4,5,6}` and resyncs at 7 — matches the error theorems.
- Rimekey2 `msg_cex` under `pi_swap01` = **A A G N C** = `[0;0;6;13;2]`; keyless attack
  wrong at position 2 — matches `rimekey2_defeats_keyless_attack`.
- Rimekey3 equal-sum pairs give different shifts — matches
  `rimekey3_feedback_not_through_sum`.

No discrepancies were found; every hand computation reproduced the pinned Rocq vector on
the first recomputation.
