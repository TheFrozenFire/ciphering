# Designing pen-and-paper ciphers (the human-computability axis)

A working note seeding task #33. Most of cryptographic theory optimizes for *machine* ciphers, where
arithmetic is free and keys can be arbitrarily long. A **hand cipher** is designed against a different
objective function — one a computer never feels — and that objective is what makes the field its own
craft. Autokey (see `rocq/Autokey.v`) is the exemplar the user singled out, and it scores well on
every criterion below, which is why it's memorable, fast by hand, and still respectable.

## Design criteria for a hand cipher

1. **Memorable construction.** The whole algorithm should fit in one sentence and need no special
   skill. Autokey: *"shift each letter by the previous plaintext letter; start with a short key
   word."* Nothing to look up but the tabula recta, nothing to memorize but a word.

2. **Table-lookup arithmetic (no mental math).** The tabula recta (Vigenère square) turns the group
   operation `(Z_26, +)` into a **2-D lookup**: to compute `c = p + k mod 26`, find row `p`, column
   `k`, read the cell. Formally, *the tabula recta is the Cayley table of `(Z_26, +)`* — the entry at
   `(p, k)` is exactly `mshift 26 k p`. This is the single most important accuracy aid: a human doing
   table lookups makes far fewer errors than one doing modular addition, and the square is trivially
   reconstructable from memory (26 shifted alphabets). *Provable target:* `tabula[p][k] = mshift 26 k p`
   — the hand aid IS the formalized group op, exactly.

3. **Minimal secret material (self-extending keys).** Carrying/transmitting a long key by hand is
   error-prone and insecure. Autokey's key is a short **primer** that self-extends into an aperiodic
   keystream by feeding the message back in. You memorize a word; you get a key as long as the
   message, with no repetition for Kasiski to bite on. *The savings are the whole point:* `L` symbols
   of secret buy an `n`-symbol aperiodic keystream, versus the OTP's `n` symbols of secret for perfect
   secrecy — the practical middle of the Shannon trade-off.

4. **Bounded error propagation / self-synchronization.** By hand, you *will* miskey or drop a letter.
   How that error spreads is a first-class design property, not an afterthought. A key-schedule slip
   in a periodic cipher corrupts *everything after it*; autokey/CFB-style feedback self-synchronizes —
   a single-symbol error corrupts only a **bounded window** (the affected symbol plus the ones that
   use it as key), then the cipher recovers. *Provable target:* a single-symbol keystream error
   affects exactly the positions within lag `L`, and agreement resumes thereafter.

5. **Speed and rhythm.** Uniform per-symbol work (one lookup + one memory recall) with no backtracking
   or block boundaries — a human can find a steady rhythm. Fractionation and transposition break this
   (they need the whole message laid out first); pure streaming substitution keeps it.

These criteria *trade off against the security axes*: a keyed mixed alphabet (Quagmire-style) adds
confusion but is harder to memorize and reconstruct; fractionation (Bifid) adds diffusion but destroys
the streaming rhythm and needs scratch paper. The art is finding a point on the frontier.

## Autokey's one weakness, and the design opening

Classical **plaintext** autokey has a real flaw for a hand cipher's threat model: the keystream *is
the plaintext, shifted*, so it inherits plaintext statistics — an attacker can slide the ciphertext
against a shifted copy of itself and catch high-frequency collisions, or drag common words through.
The fix that keeps every hand-cipher virtue is small and memorable:

- **Ciphertext feedback** (CFB-style): key each symbol by the previous *ciphertext* symbol instead of
  the previous plaintext symbol. The keystream is now ciphertext — which looks flat — so it leaks no
  plaintext statistics, and it is **self-synchronizing** by construction (both parties see the same
  ciphertext). The rule stays one sentence; the tabula recta still does all the arithmetic.

## Candidate novel hand cipher (to refine after the theory deepening)

Working name **"Rimekey"** — a self-synchronizing lagged-ciphertext autokey, computed entirely on the
tabula recta:

> Prime with a short key word. To encipher a letter, shift it (via the square) by the **sum of the two
> previous ciphertext letters** (also read off the square). The first letters use the primer.

It composes only formalized mechanics: autokey feedback (`Autokey.v`), a lagged recurrence
(`Gromark.v`'s lagged-Fibonacci, but on ciphertext), and the additive tabula recta (`CipherTheory`
`mshift`). Its intended, *provable* properties:

- **Correctness** — decrypt is the same feedback with subtraction (both sides regenerate the identical
  ciphertext-derived keystream); one round-trip proof.
- **Aperiodicity** — the keystream depends on ciphertext, so it does not repeat with a fixed period
  (no Kasiski handle), unlike a length-`L` Vigenère key.
- **Bounded error propagation** — a single garbled ciphertext letter corrupts only the next two
  decipherments (the lag-2 window), then self-synchronizes: the hand-error robustness theorem.
- **No plaintext-statistic leak** — the keystream is a function of ciphertext, not plaintext.
- **Hand-computability** — one memorable rule, one lookup + one addition-by-square per letter, no
  scratch layout, uniform rhythm; the two-back ciphertext is right there on the page.

What it deliberately does *not* claim: this is a **classical-strength** hand cipher, not a modern one
— it is linear over `Z_26` (the keystream is a linear function of the ciphertext), so it is not
secure against a computer doing linear algebra. That honesty is the point: the design target is the
best cipher a person can *use unaided*, formally understood, not an AES competitor. A nonlinear
variant (insert a memorizable small S-box / a keyed alphabet) is the natural next rung, trading
memorability for strength — exactly the frontier criterion 5 names.
