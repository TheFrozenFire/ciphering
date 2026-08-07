# Expanding the alphabet (task #41 / Rimekey #8)

A broad exploration of what the Rimekey family gains and loses by enlarging its symbol set beyond
the 26 letters `A..Z`. The question is deliberately framed as an **ergonomics + algebra
optimization**, not "bigger is better": every extra symbol adds keyspace and per-symbol entropy
*and* enlarges the hand square *and* (for case/digits) introduces glyph confusion. This note lays
out the four axes with numbers, the confusable analysis per alphabet, a figure-shift alternative
that keeps `m` small, and a reasoned recommendation.

Backing: general-modulus algebra proven 0-axiom in `rocq/theory/Modulus.v` (namespace
`Ciphering.theory.Modulus`); numeric witnesses in `cas/37_alphabet_expansion.gp` (24/24 checks).
All prior Rimekey work fixes `m = 26`; this note is the `m`-as-a-variable study.

Candidate alphabets:

| Tag | Set | `m` | Factorization |
|---|---|---|---|
| **A26** | `A..Z` | 26 | `2·13` |
| **P32** | Crockford base32 (`0-9A-Z` minus `I L O U`) | 32 | `2^5` |
| **C52** | `a-zA-Z` (add case) | 52 | `4·13` |
| **D62** | `a-zA-Z0-9` (add case + digits) | 62 | `2·31` |

---

## Axis 1 — Algebra (proven general in `Modulus.v`, witnessed in CAS)

The whole confusion layer generalizes cleanly off `m = 26`. The two load-bearing facts are proven
for an **arbitrary** modulus `m` and then evaluated at the four candidates.

- **Shift orbit length = `m / gcd(k, m)`** (`orbit_return_gen`, general `m`; witnessed at
  `orbit_32_k1`, `orbit_52_k4`, `orbit_62_k2`, and for all `k` at all four moduli in CAS). The
  Caesar/Vigenère cycle structure is identical in form at every alphabet size.
- **Affine multiplier is invertible iff `gcd(a, m) = 1`** — proven **both** directions:
  `affmul_unit_has_inverse` (unit ⇒ a two-sided inverse map exists, via Bézout) and
  `affmul_nonunit_collapses` (non-unit ⇒ `a·0 ≡ a·(m/g) ≡ 0`, so the map is not injective). CAS
  confirms every unit gives a bijection and every non-unit collapses, at all four `m`.

| Quantity | A26 | P32 | C52 | D62 |
|---|---|---|---|---|
| `φ(m)` = # invertible affine multipliers | **12** | **16** | **24** | **30** |
| affine group order `φ(m)·m` | 312 | 512 | 1248 | 1860 |
| keyed-alphabet keyspace `m!` (log₂) | 88.4 b | 117.7 b | 225.6 b | 284.0 b |
| bigram feedback space `m²` | 676 | 1024 | 2704 | 3844 |

Structural notes:
- **P32 = 2⁵** is the algebraically cleanest: every **odd** residue is a unit (16 of them,
  `units_32_all_odd`), so affine multipliers are trivial to pick by hand ("any odd number"). But it
  is a power of two, so it has *no odd prime factor* — the multiplicative group is
  `Z/2 × Z/8`, not cyclic, and there are lots of nilpotents; a poor host for multiplicative mixing.
- **C52 = 4·13** and **D62 = 2·31** are both `2 · (odd)`; a residue is a unit iff it is odd **and**
  coprime to the odd part. C52 inherits `26`'s hostile factor 13.
- **The even-modulus weakness carried over from §11 persists at every candidate.** `26`, `32`, `52`,
  `62` are **all even**, so the RimekeyNL "`Δ = m/2` quadratic collapse" (`(x + m/2)² − x² ≡ (m/2)²`
  constant, wrecking differential uniformity of an `x²` S-box) recurs. Only an **odd** modulus would
  escape it, and none of the natural writing alphabets is odd. This is an argument *against* leaning
  on arithmetic nonlinearity regardless of `m`, and *for* a keyed lookup alphabet — the same
  conclusion as §11, now shown to be `m`-independent among the writable sets.

**Verdict on algebra:** enlarging `m` grows all four keyspace measures monotonically, and none of
the algebraic machinery breaks. But the gains are modest against a *computer* (a hand cipher is
already not computer-secure) and P32's power-of-two structure is if anything algebraically weaker.
Algebra alone does not favor expansion.

## Axis 2 — Information (entropy & frequency dilution; CAS §4, §6)

Per-symbol entropy `log₂ m`:

| | A26 | P32 | C52 | D62 |
|---|---|---|---|---|
| bits/symbol | 4.70 | 5.00 | 5.70 | 5.95 |
| gain vs A26 | — | +0.30 | **+1.00** | +1.25 |

The decisive number: **case (26→52) adds exactly +1.000 bit/symbol** (`log₂ 52 − log₂ 26 = log₂ 2`,
proven to 1e-9 in CAS). **Digits on top (52→62) add only +0.254 bit/symbol** — a quarter of what
case buys. This is the first hard number behind the user's framing that *digits are worth much less
than case*.

But per-symbol entropy is only realizable if the extra symbols carry **real information**. The
frequency-dilution probe (CAS §6, unigram Index of Coincidence) makes the caveat concrete:

- Monocase English IoC ≈ **0.0653** (well above the `1/26 = 0.0385` uniform floor → skewed →
  breakable by frequency analysis, exactly the `Confusion.v` weakness).
- **Semantic** case (case used as a genuine ~1-bit channel, modeled as a 50/50 split) roughly
  **halves** IoC to ≈ 0.0326 — real flattening toward the `1/52` floor.
- **Cosmetic** case (only ~5% capitals, e.g. sentence-initial) leaves IoC ≈ 0.0591 — **essentially
  unchanged**. Predictable case buys almost nothing and *is itself a predictable structure* an
  analyst models away.
- Honest ceiling: even semantic 50/50 case stays **above** the `1/52` floor (0.0326 > 0.0192) — the
  26 letter frequencies remain English-skewed within each case class. **Expanding `m` dilutes but
  never destroys the frequency signature**; the `Confusion.v` "frequency analysis breaks every
  substitution" theorem holds at every `m`.

**Verdict on information:** case is worth +1 bit *only if used semantically*; if cosmetic it is a
weakness (predictable structure), not a strength. Digits add little entropy either way.

## Axis 3 — Hand cost (the memorizable square is the whole point)

The tabula recta is an `m × m` square; the small memorizable square is precisely what makes a hand
cipher usable (`HandCipher.v`: it is the Cayley table of `Z/m`, reconstructable from memory as `m`
shifted alphabets).

| | A26 | P32 | C52 | D62 |
|---|---|---|---|---|
| cells `m²` | 676 | 1024 | 2704 | 3844 |
| vs A26 | 1× | 1.5× | **4×** | 5.7× |

Case **doubles each axis**, so it **quadruples** the cell count (2704, proven `= 4·676` in CAS).
Every encipher/decipher look-up is a scan of one row/column, so scan time grows ~linearly in `m`
(a 52-row column scan is ≈2× a 26-row scan) and the number of distinct cells to keep unambiguous
grows as `m²`. The `26×26` square already fills a sheet of paper at legible size; `52×52` is ~4×
the area and no longer "memorizable" in the reconstruct-from-`m`-shifted-alphabets sense — you can
still *derive* it, but you cannot hold it. Per `rimekey-usability.md`, this hits the **strip
look-ups hardest**, so it penalizes Rimekey2/Rimekey3 (which add keyed-alphabet look-ups) more than
v1.

**Verdict on hand cost:** expansion is expensive exactly where Rimekey is strongest (the small
square). C52/D62 roughly quadruple/sextuple the square; P32 is only 1.5×.

## Axis 4 — Glyph confusion (the user's central point)

Writing by hand, look-alike glyphs cause **transcription slips**, and in Rimekey a slip lands at the
feedback positions, so it spreads across the `{j, j+1, j+2}` self-sync window on decrypt
(`HandCipher.v` error-propagation). Confusable pairs by alphabet:

- **A26 (`A..Z`):** essentially none in clean handwriting (maybe `I/l`-style only if you mix case,
  which A26 does not). This is a real, under-appreciated advantage of the status quo.
- **Adding case (→C52):** introduces `I` (cap-i) / `l` (ell) — the classic pair — plus context-poor
  `C/c O/o S/s V/v W/w X/x Z/z` (same shape, size-only). The `I/l` pair is genuinely dangerous.
- **Adding digits (→D62):** introduces the worst offenders — `0/O` (and `0/o`), `1/I/l`, `2/Z`,
  `5/S`, `6/b`, `8/B`, `9/g/q`. Digits are where glyph confusion concentrates. This is the second
  hard argument behind *digits are worse than case*: digits add **both** less entropy **and** more
  confusion.
- **P32 (Crockford base32):** *designed* to avoid this. Crockford's alphabet drops `I L O U` from
  `0-9A-Z`, killing `0/O`, `1/I`, and `1/l` (no `l`), and reads `I→1`, `L→1`, `O→0` on input. So a
  32-symbol set that **includes digits** can still be less confusable than C52, because the pruning
  was chosen to remove exactly the dangerous pairs. A case-aware prune (drop one of each look-alike)
  lands around `m ≈ 32–34`.

### Mitigation (a): confusable-pruned alphabets

P32/Crockford is the sweet-spot end of pruning: `m = 32 = 2⁵` (algebraically simple, "any odd
multiplier"), `log₂ 32 = 5.00` bits/symbol (+0.30 over A26), a `1024`-cell square (only 1.5× A26,
still memorizable), and **fewer** confusable pairs than A26-with-case because the pruning targeted
them. Its costs: (i) it *mixes* letters and digits, so it is unnatural for prose (you would encode
text into base32 first, adding a transcription layer); (ii) power-of-two structure is
algebraically the weakest of the four; (iii) you give up the "letters map to letters" legibility of
A26. A pure-letter case-aware prune (e.g. `A..Z` + lowercase minus the `{I/l, O/o(with 0 absent),
...}` collisions ≈ 34 symbols) keeps prose legibility while regaining some entropy, at the cost of
an irregular, harder-to-memorize alphabet.

### Mitigation (b): figure-shift (Baudot / telegraph-style) — keep `m = 26`

Instead of widening `m`, **encode** case/digits inside the 26-letter square using a reserved
**shift** mechanism, exactly as 5-bit Baudot teleprinter code did (LTRS/FIGS shift characters flip
between a letters bank and a figures bank):

- Reserve one plaintext symbol (say `Q`, rare in English, or a dedicated glyph) as an **escape**.
  A single escape toggles a mode (e.g. UPPER ↔ lower), or an escape + next symbol selects a digit
  (`ESC A` = `1`, … `ESC J` = `0`), Morse-style.
- The cipher itself never leaves `m = 26`: the **small square, the `26!` keyed alphabet, the whole
  proven Rimekey stack, and the near-zero A26 glyph confusion all stay intact.** Case/digits become
  a *plaintext pre-encoding*, orthogonal to the cipher algebra.

Costs of figure-shift: (i) **expansion** — every digit costs ~2 symbols (escape + selector), and
mode toggles cost 1 each; a digit-heavy message inflates. (ii) **fragility** — a corrupted escape
symbol flips the mode for the entire run until the next toggle, which is *worse* than Rimekey's
bounded `{j,j+1,j+2}` window: the self-sync guarantee is about the *cipher* layer, but a mode error
lives in the *encoding* layer above it and is not bounded. (iii) the escape symbol is
frequency-visible (a spike at the escape position) unless the keyed alphabet hides it (it does, per
position, but its *rate* leaks how many shifts occurred).

Figure-shift is the right choice when case/digits are **rare** (occasional proper nouns, a few
numbers): you pay ~2 symbols each but keep the entire A26 advantage. It is the wrong choice when the
plaintext is digit-dense (coordinates, codes) — there, the inflation and mode-error fragility
dominate, and a pruned base32 (P32) that represents digits natively wins.

---

## Reasoned recommendation (argued from the numbers)

**Default: keep `m = 26` (A26), and handle case/digits by figure-shift only when actually needed.**
The numbers point here consistently:

1. **Digits are a clear net loss for hand use.** They add the least entropy (+0.25 bit/symbol, ¼ of
   case) *and* the most glyph confusion (`0/O 1/I/l 2/Z 5/S 8/B`), *and* the most hand cost (D62's
   square is 5.7× A26). Every axis agrees: do **not** add digits to the cipher alphabet. If digits
   must be sent, figure-shift them (rare case) or pre-encode via P32 (dense case).

2. **Case is a real +1 bit — but only if used semantically, and it is not free.** Cosmetic case adds
   ~0 real entropy (CAS: IoC barely moves) while still paying the `I/l` confusion and the 4× square.
   Semantic case does halve the unigram IoC, but (a) it never reaches the uniform floor — the
   `Confusion.v` frequency weakness survives, so it is a *dilution*, not a fix; and (b) the 4× square
   breaks the "memorizable" property that is Rimekey's whole ergonomic premise. The +1 bit does not
   pay for a square you can no longer hold in your head.

3. **If a larger native alphabet is genuinely wanted, prefer a confusable-pruned `m ≈ 32`
   (Crockford base32) over `C52`/`D62`.** It beats case-expansion on every axis except prose
   legibility: +0.30 bit/symbol, only a 1.5× square (still memorizable), trivial affine multipliers
   ("any odd"), and *fewer* confusable pairs than A26-with-case because the pruning removed them.
   Its cost is the base32 pre-encoding of prose and the algebraically weak `2⁵` structure — accept
   it only when the message is naturally alphanumeric (codes/IDs), not prose.

4. **Never lean on arithmetic (`x²`) nonlinearity at any of these moduli.** All four are even, so the
   §11 `Δ = m/2` quadratic collapse recurs at every candidate. Use a **keyed lookup alphabet**
   (differentially stronger *and* hand-friendlier) regardless of `m` — the `m`-independent version of
   the §11 lesson.

**One-line frontier update:** on the memorability↔strength frontier, expanding `m` moves you *down*
(more keyspace/entropy) at a steep ergonomic cost (bigger square + glyph slips), and the move is only
worth it for **semantic case on legible prose you are willing to make a 4× square for**, or a
**pruned base32 on alphanumeric data**. For the canonical use case — enciphering prose by hand —
`m = 26` with figure-shift for the occasional capital or number is the sweet spot, keeping the small
square, the `26!` keyed alphabet, and the bounded-error self-sync guarantee that expansion would
erode.

---

## Crosswalk (Rocq ↔ CAS)

| Property | `Modulus.v` | `cas/37_alphabet_expansion.gp` |
|---|---|---|
| shift orbit = `m/gcd(k,m)`, general `m` | `orbit_return_gen` (+ `orbit_32_k1/52_k4/62_k2`) | §3 orbit checks |
| affine mult. invertible ⇔ `gcd(a,m)=1` | `affmul_unit_has_inverse`, `affmul_nonunit_collapses` (+ `affmul_62_*`) | §2 bijection/collapse checks |
| `φ(m)` = [12,16,24,30] | `phi_26/32/52/62`, `units_26_value`, `units_32_all_odd` | §1 vs PARI `eulerphi` |
| affine order `φ(m)·m` = [312,512,1248,1860] | `affine_order_26/32/52/62` | §1 |
| per-symbol entropy, +1/+0.25-bit split, `m²` square | (report numbers) | §4, §5 |
| frequency dilution real ⇔ semantic case | (report numbers) | §6 (unigram IoC probe) |

All `Modulus.v` headline lemmas: **0 axioms** (`Print Assumptions` → *Closed under the global
context*). CAS: **24/24 checks ok**.
