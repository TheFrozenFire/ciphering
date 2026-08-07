# Cipher coverage roadmap — the ACA types, by structure

Goal: formalize a **wide, structurally diverse** range of ciphers so the theory landscape is clear
before designing a novel scheme. The organizing principle is *mechanism, not recipe* — the 59 ACA
cipher types collapse into a handful of underlying structures, and we prioritize one distinct
representative per structure (well-known first), then deliberately add the esoteric ones whose
algebra is unusual. Every ACA type is mapped to a class below so coverage is complete even where we
formalize only a representative.

Source: [ACA cipher types](https://www.cryptogram.org/resource-area/cipher-types/) (59 types,
counting Quagmire I–IV and Phillips/Phillips-RC).

Each cipher is formalized the project way: a Rocq model (instantiating the reusable
`rocq-proofs` libraries where possible) cross-confirmed by PARI/GP witnesses. Status legend:
✅ done · ⬜ planned · ⭐ high theory value for the novel-scheme goal.

## The structural classes

### 1. Polyalphabetic translation (abelian-group shift) — `CipherTheory` ✅ foundation laid
The Vigenère family: per-position translation in `Z/26Z`, a schedule `nat → Z`. All reuse
`StreamShiftCipher`.

| Cipher | Mechanism | ACA types | Status |
|--------|-----------|-----------|--------|
| **Vigenère** | `c = p + k[i mod L]` | VIGENÈRE | ✅ |
| **Beaufort** | `c = k − p` — *reciprocal / involution* | BEAUFORT | ✅ (self-inverse; `E_k = T_k∘ν`) |
| **Variant** | `c = p − k` (decrypt-Vigenère as encrypt) | VARIANT | ✅ |
| **Gronsfeld** | Vigenère, digit key 0–9 | GRONSFELD | ✅ (keyspace 10^L proven) |
| **Porta / Portax** | reciprocal 13-alphabet table (`Z/13` involution) | PORTA, PORTAX | ✅ Porta (block-swap involution, 13^L keyspace); Portax ⬜ |
| **Quagmire I–IV** | Vigenère with keyed plaintext/ciphertext alphabets | QUAGMIRE I–IV | ✅ all four (conjugation σ∘shift∘σ⁻¹) |
| **Nicodemus** | Vigenère then columnar transposition | NICODEMUS | ✅ (SP-network: not-a-permutation ∧ freq-disturbed) |
| **Slidefair** | Vigenère/digraph hybrid | SLIDEFAIR | ⬜ (bridges 1 & 3) |

### 2. Monoalphabetic & linear substitution — permutation / units of `Z/26`
A single permutation of the alphabet; the *linear* ones expose multiplication that class 1 lacks.

| Cipher | Mechanism | ACA types | Status |
|--------|-----------|-----------|--------|
| **Simple / keyed substitution** | arbitrary permutation ∈ `Sym(26)`; keyword alphabet | KEY PHRASE, HEADLINES, NUMBERED KEY (sub), NULL | ✅ (Sym(26) on alphabet, dual to transposition) |
| **Affine / Atbash** | `c = a·p + b`, `gcd(a,26)=1` — *units group* `(Z/26)*` | (not ACA; archetype) | ✅ ⭐ (units `(Z/26)*⋉(Z/26,+)`) |
| **Homophonic** | one→many, flattens frequency | HOMOPHONIC | ✅ (right-inverse; frequency→uniform toward OTP) |
| **Baconian** | letter → 5-bit codeword | BACONIAN | ✅ (injective 5-bit embedding) |
| **Compressocrat** | substitution + compression | COMPRESSOCRAT | ⬜ |

### 3. Polygraphic substitution — blocks of letters; linear (Hill) vs. combinatorial (squares)
The leap from `Z/26` to `Z/26^n` and to matrix groups.

| Cipher | Mechanism | ACA types | Status |
|--------|-----------|-----------|--------|
| **Hill** | `c = A·p`, `A ∈ GL(n, Z/26)` — *linear, non-abelian* | (not ACA; archetype) | ✅ 2×2 (det-unit invertibility; SPN linear layer) |
| **Playfair & squares** | 5×5 keyed square digraph rules; some reciprocal | PLAYFAIR, TWO-SQUARE, FOURSQUARE, TRI-SQUARE, SERIATED PLAYFAIR, BAZERIES | ✅ Playfair (combinatorial S-box on digraphs); squares ⬜ |
| **Phillips** | 8 alphabets cycled from one 5×5 block | PHILLIPS, PHILLIPS-RC | ✅ Phillips (8-alphabet orbit via row-swaps); Phillips-RC ⬜ |

### 4. Fractionation — split each letter into components, remix, recombine ⭐⭐ (diffusion)
The most interesting class for a novel scheme: this is where *diffusion* lives.

| Cipher | Mechanism | ACA types | Status |
|--------|-----------|-----------|--------|
| **Bifid / Trifid (+ CM, twin, digrafid)** | Polybius coords → transpose → recombine | BIFID, TRIFID, CM BIFID, TWIN BIFID, TWIN TRIFID, DIGRAFID | ✅ Bifid (2n-slot permutation, diffusion); Trifid/variants ⬜ |
| **Polybius numeric (+ Nihilist add)** | letter → number(s); Nihilist adds a Vigenère key on numbers | NIHILIST SUBSTITUTION, CHECKERBOARD, MONOME-DINOME, TRIDIGITAL, SYLLABARY, GRANDPRÉ | ✅ Polybius+Nihilist (coordinate ∘ keyed (Z,+) — first layered cipher); straddling variants ⬜ |
| **Morse fractionation** | text → Morse + separators → regroup — *variable-length prefix code* | FRACTIONATED MORSE, MORBIT, POLLUX | ✅ Fractionated Morse (unique-decodability proven); Morbit/Pollux ⬜ |
| **Position-keyed fractionation** | Ragbaby (word-position shift), Condi | RAGBABY, CONDI | ✅ Ragbaby (text-structure schedule); Condi ⬜ (value-feedback) |

### 5. Transposition — permute positions, letters unchanged — `Sym(n)` / permutation groups
Pure permutation theory; letters are fixed, only positions move.

| Cipher | Mechanism | ACA types | Status |
|--------|-----------|-----------|--------|
| **Columnar family** | keyed column permutation ∈ `Sym(n)` | COMPLETE/INCOMPLETE COLUMNAR, MYSZKOWSKI, AMSCO, NIHILIST TRANSPOSITION, CADENUS | ✅ complete columnar (→ `PermutationCipher`); incomplete/Myszkowski/AMSCO/Cadenus ⬜ |
| **Geometric** | zigzag / route read-out | RAILFENCE, REDEFENCE, ROUTE, SEQUENCE | ✅ Railfence + column Route (keyless geometry); Redefence/Sequence ⬜ |
| **Symmetry-structured** | Grille = rotating stencil (`C4`); Swagman = Latin square | GRILLE, SWAGMAN | ✅ (C4/Latin symmetry → valid perm; → `PermutationCipher`) |

### 6. Keystream & autokey — the frontier toward stream ciphers ⭐⭐
Relax class 1's *periodic* schedule to a general or self-generating keystream `nat → Z`. This directly
generalizes `CipherTheory.senc`, and is the closest classical analogue of modern stream ciphers.

| Cipher | Mechanism | ACA types | Status |
|--------|-----------|-----------|--------|
| **Autokey** | keystream = primer ‖ plaintext (self-propagating) | AUTOKEY | ✅ ⭐⭐ (feedback keystream) |
| **Running key** | keystream = long natural-language text | RUNNING KEY | ✅ (=OTP shape; natural-language weakness) |
| **Progressive / Interrupted key** | shift advances each period / restarts on a trigger | PROGRESSIVE KEY, INTERRUPTED KEY | ✅ (counter-advanced / data-triggered reset) |
| **Gromark / Periodic Gromark** | lagged-Fibonacci PRNG generates the running number key | GROMARK, PERIODIC GROMARK | ✅ Gromark (recurrence proven); Periodic ⬜ |

## Reusable library status (`rocq-proofs`)

Lifted so far, cross-cipher: `CipherTheory` (abstract cipher, abelian translation, modular/stream
shift, `mapi_from_pointwise_inverse`, `senc_ext`, length lemmas), `PermutationCipher` (Sym(n)
gather/inverse/roundtrip, `apply_perm_is_permutation`, `nodup_full_covers`),
`ModularArithmetic.mod_mul_inv_cancel`. Confirmed reuse: Porta/Beaufort → pointwise-inverse;
Bifid/Grille/Columnar → PermutationCipher; Quagmire → Substitution's keyed-alphabet layer.

**Pending lifts** (each awaits or has just reached its second consumer — "prove twice, then lift"):
- *Substitution symbol-layer* (`subst_symbol` + both-direction inverse + `inv_index_is_perm`) →
  `PermutationCipher`/new `AlphabetPermutation.v`. 2nd consumer reached (Quagmire); Nicodemus is the 3rd.
- *Matrix mod-inverse* (`matrix_mod_inv_cancel`, GL(n,Z/m)) → `MatrixTheory`. Awaits a 2nd matrix cipher.
- *Fractionation coordinate-split* (`to_digits`/`from_digits` over a Polybius square) → new
  `Fractionation.v`. Awaits Trifid / Morse (2nd fractionation consumer).
- *Stateful/feedback schedule* (`step : S → Z → (Z×S)`, one `feedback_roundtrip`) → `CipherTheory`;
  subsumes `senc` (feedforward) + Autokey (feedback) + Gromark (PRNG). Task #26.

## Priority order (why this sequence)

1. **Finish class 1** (Beaufort/Variant/Gronsfeld, then Porta) — near-Vigenère, maximal reuse,
   establishes the *reciprocal/involution* pattern cheaply.
2. **Class 2 linear** (keyed substitution, then Affine) — introduces `Sym(26)` and the units group;
   the multiplication Vigenère lacks, and the keyed-alphabet machinery Quagmire needs.
3. **Class 6 keystream** (Autokey, then Gromark) — highest-value generalization of what we already
   have; the schedule abstraction extends here almost for free and points at stream ciphers.
4. **Class 4 fractionation** (Bifid, then Morse) — the diffusion mechanism a novel scheme most wants.
5. **Class 3 polygraphic** (Hill, then Playfair) — matrix groups (reuse `MatrixTheory`) and
   combinatorial digraph rules.
6. **Class 5 transposition** (columnar, then geometric, then Grille/Swagman) — permutation groups;
   compose with substitution classes (Nicodemus, ADFGVX-style) once both exist.

The through-line for the novel scheme: classes 1/2/3 are the *confusion* primitives (substitution,
linear mixing), classes 4/5 are the *diffusion* primitives (fractionation, transposition), and class
6 is *keystream generation*. A modern-feeling design combines one of each — which is exactly the
inventory this roadmap is building, each piece formally understood in isolation first.
