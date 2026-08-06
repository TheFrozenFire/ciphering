# The Theory of Ciphering (working document)

This is the evolving account of the *generalizable* structure behind ciphering — the thing we are
actually trying to formalize. It grows as we add ciphers. Right now it is grounded in one worked
example (Vigenère) plus its two degenerate/limiting relatives (Caesar, the one-time pad), all three
captured by a single definition. Everything asserted here is machine-checked; the theorem names
point at `rocq-proofs/CipherTheory.v` (reusable) and `rocq/Vigenere.v` (instantiation).

## 1. What a cipher *is*, minimally

A **symmetric cipher** is a keyed pair of maps on a message space `M`:

```
enc : K → M → M        dec : K → M → M
```

that is **correct**: `∀ k m, dec k (enc k m) = m`  (`CipherTheory.cipher_correct`).

The first non-obvious fact — and the reason decryption is even well-defined — is that correctness
*alone* forces `enc k` to be **injective** for every key (`cipher_enc_injective`). No two plaintexts
may share a ciphertext under a given key. So a cipher is, at minimum, a **key-indexed family of
injections** (on a finite `M`, permutations) of the message space. This is the floor of the theory:
everything else is extra structure layered on top of "a family of permutations."

## 2. The shift ciphers are *translation by the key* in an abelian group

Caesar/Vigenère/OTP are not arbitrary permutation families — they are the **regular
representation** of an abelian group `G` acting on itself:

```
enc g m = m + g        dec g m = m − g          (G abelian; M = K = G)
```

From the group axioms alone (`CipherTheory.AbelianTranslation`):

- **Correctness** is `(m + g) − g = m` — one line (`translation_correct`).
- **Identity key** `E_0 = id` (`translation_id`); **inverse** `D_k = E_{−k}` (`translation_dec_is_enc_neg`).
- **Key composition is a group homomorphism** `E_{k2} ∘ E_{k1} = E_{k1+k2}` (`translation_hom`) into
  the symmetric group on `M`. The cipher operations therefore **commute** (`translation_comm`): the
  ciphers form an abelian subgroup of `Sym(M)`, isomorphic to `G`.
- **Key uniqueness** — for a fixed plaintext `m` and *any* target ciphertext `c`, there is exactly
  one key (`c − m`) taking `m` to `c` (`translation_key_exists` / `translation_key_unique`).

That last fact is the algebraic seed of **perfect secrecy**: if the key is uniform and used once,
every plaintext maps to a given ciphertext under exactly one key, so the ciphertext is
equidistributed independently of the plaintext.

## 3. One definition for Caesar, Vigenère, and the one-time pad

Instantiate `G = Z/26Z` per symbol and drive a list of symbols with a **key schedule**
`sched : nat → Z`, shifting symbol `i` by `sched i` (`CipherTheory.StreamShiftCipher`):

| Cipher | Schedule `sched i` | Character |
|--------|--------------------|-----------|
| **Caesar** | `s` (constant) | one alphabet; `vig_caesar` shows it is the period-1 case |
| **Vigenère** | `key[i mod L]` (periodic) | `L` alphabets in rotation (`vig_sched`) |
| **One-time pad** | `key[i]`, `L ≥ n`, used once | `n` independent alphabets |

The reusable theorems — round-trip (`stream_roundtrip`), "constant schedule = uniform shift"
(`senc_const_is_uniform_shift`), schedule homomorphism (`senc_hom`), and schedule extensionality
(`senc_ext`) — are proven **once** over an arbitrary schedule and inherited by each cipher by
choosing `sched`. Vigenère's headline results are each two or three lines on top of the library.

The **key period `L` is the single knob** that moves along the family: `L = 1` is Caesar (breakable
by frequency analysis of one alphabet), `1 < L < n` is Vigenère (breakable by recovering `L` — the
schedule repeats, so it is *not* surjective onto `Z_26^n`: only `26^L` of `26^n` ciphertexts are
reachable from a given plaintext, witnessed in `cas/03`), and `L ≥ n` used once is the OTP where
surjectivity becomes a bijection and secrecy is perfect (`cas/03`, exhaustive at `n = 2`).

## 4. The generalization, stated as a target

The picture so far suggests the following axis, from most to least structure:

```
family of permutations  ⊃  abelian-group translation  ⊃  Z/mZ stream cipher (schedule)
   (correctness only)         (hom, inverse, secrecy)        (Caesar / Vigenère / OTP)
```

Open questions this document will answer as more ciphers land:

- **Where do affine and Hill ciphers sit?** Affine (`x ↦ a·x + b`) leaves the translation subgroup
  for the full affine group `AGL(1, 26)`; Hill (`x ↦ A·x`) is `GL(n, 26)`. Does the "keyed family of
  permutations with a group of keys" abstraction survive when the group is non-abelian, and which
  theorems (correctness, composition) survive with it? This is the first real test of the
  generalization.
- **What is the right formal statement of a cryptanalytic weakness?** "Non-surjectivity of a short
  schedule" (§3) is one. Frequency-distribution preservation under a fixed permutation is another.
  We want these as *theorems about the model*, so a candidate scheme can be checked to *lack* them.
- **What minimal extra structure buys security?** The OTP shows the ceiling (perfect secrecy) and its
  price (`|K| ≥ |M|`, Shannon's bound, tight in `cas/03`). A novel scheme lives between "structured
  and breakable" and "unstructured and impractical"; the design surface is exactly the structure
  this document is isolating.

## 5. Toward a novel scheme

The endgame is to design a cipher *on this formal surface*: pick the group/permutation structure and
the key-to-permutation map deliberately, state the intended security property in the same framework
(a non-existence theorem — "no low-cost distinguisher of this shape"), and prove correctness and the
structural properties from the start rather than bolting verification on afterward. Having the theory
before the construction is the entire bet of this repo.
