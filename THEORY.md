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

## 6. Findings from the first cipher batch (Beaufort, Affine, Autokey, Columnar)

Formalizing four ciphers from four different ACA classes sharpened the map. Each pinned down one
axis of the design space, and the recurring structure was lifted into the reusable libraries.

**The substitution / transposition dichotomy is real and total.** A symmetric cipher acts on a
length-`n` message in one of two orthogonal ways. A *substitution* fixes every position and relabels
the symbol there — it lives in `Sym(Σ)^n` (per-position symbol permutations), and this is the entire
subject of `CipherTheory`. A *transposition* does the exact opposite: it fixes every symbol's
identity and permutes the `n` positions — it lives in `Sym(n)`, and needed a **separate library**,
`RocqProofs.PermutationCipher` (gather-by-index-list, inverse index, `perm_index_roundtrip`). The two
share *no* machinery — no modulus, no residues, opaque letters — and meet only at the abstract
`cipher_correct`/`cipher_enc_injective` layer ("decrypt is a left inverse"). `columnar_is_permutation`
(ciphertext = plaintext as a multiset) is the formal reason transposition alone is transparent to
frequency analysis, exactly as substitution alone is transparent to anagramming.

**The confusion axis has additive → multiplicative → affine strata.** Vigenère/Caesar/Beaufort live
in the *additive* group `(Z/26,+)`, where every key is invertible for free (negation), so correctness
carries no side condition. Beaufort refines this: it is translation composed with the fixed order-2
automorphism `ν : x ↦ −x`, i.e. `E_k = T_k ∘ ν` — a *reciprocal* (self-inverse) cipher sitting in the
reflection coset of the affine group, captured generically by
`CipherTheory.mapi_from_pointwise_inverse`. Affine breaks out of the additive world into the full ring
`Z/26`: `x ↦ a·x + b` is correct **only when `a` is a unit** (`gcd(a,26)=1`; the 12 units), a genuine
proof obligation — a non-unit like `a=2` folds the alphabet 2-to-1 (proven). The reusable fact is
`ModularArithmetic.mod_mul_inv_cancel` (an element with a modular inverse is left-cancellable). The
affine key group is the semidirect product `(Z/26)* ⋉ (Z/26,+)` of order 312 — the first *non-abelian*
key group, and the template for every keyed-alphabet / matrix cipher to come (Hill = the scalar unit
`a` promoted to an invertible matrix; Quagmire = the affine map promoted to an arbitrary `Sym(26)`).

**The keystream axis runs feedforward → feedback.** `CipherTheory.senc` fixes the schedule
`sched : nat → Z` *before* seeing the message — a *feedforward* keystream, independent of the data
(the OTP is the perfect-secrecy endpoint). Autokey is the minimal *feedback* generalization: the
keystream is `key ++ plaintext`, so each plaintext symbol becomes the key for the symbol `L` positions
later. This is precisely a self-synchronizing stream cipher's topology (a finite primer seeds a
register; each keystream symbol is a function of prior plaintext), and its weakness — the keystream
*is* the plaintext, shifted, so it inherits its statistics — is exactly why the modern fix (CFB mode)
keeps the feedback topology but replaces identity-feedback with a strong pseudorandom filter. The
generalization these two endpoints point at (a stateful schedule `step : S → Z → (Z × S)` with one
`feedback_roundtrip`, subsuming `senc` and autokey) is the next library addition — see the roadmap.

**Synthesis toward the novel scheme.** The two orthogonal weak actions compose into strength:
alternating substitution (confusion — defeats anagramming, class 1–3) with transposition (diffusion —
spreads each symbol's influence, defeats frequency analysis, class 5) is precisely the
substitution-permutation network at the heart of every modern block cipher, and iterating the
composition reaches far more of `Sym(Σ^n)` than either factor alone. `CipherTheory` (the `Sym(Σ)^n`
side) and `PermutationCipher` (the `Sym(n)` side) are now both in place — the two halves an SPN
formalization instantiates. The remaining primitives to understand before designing are: the
multiplicative/matrix mixing (Hill), the diffusion-by-fractionation family (Bifid, class 4), and the
feedback keystream generalization — after which a novel SPN-shaped scheme can be built and its
correctness + structural properties proven in this same framework from the first line.

## 7. The SP-network, and the diffusion lesson (Glacis)

The reusable `CipherTheory.SPNetwork` framework closes the composition question raised in §6: given a
round family whose every round inverts on and preserves a block-validity predicate `P`, the R-round
cipher is invertible at **any depth** by one induction (`spn_roundtrip`), discharged by two per-round
obligations. The novel cipher **Glacis** (`rocq/Glacis.v`) instantiates it — round = AddKey
(translation) ∘ keyed nonlinear S-box (confusion) ∘ position-permutation (diffusion) — and inherits
round-trip correctness for free, with a provably non-affine S-box so the round tower cannot collapse
to a single affine map the way Hill does under a known-plaintext linear solve.

But Glacis also produced the sharpest *diffusion* result in the project, by failing to diffuse:
**its avalanche is 1/8 at every round depth.** Flipping one input symbol changes exactly one output
symbol, forever. The cause is structural and is the theorem: its "diffusion" layer is a *pure position
permutation* — an element of `Sym(n)` that only **moves** symbols — and its S-box acts **per symbol**,
so no round ever mixes two positions' *values* together. Formally, a transposition has **branch number
1**: each input position maps to exactly one output position, so a single-symbol perturbation is
carried, never spread. Confusion (S-box) changes a value in place; transposition relocates it; neither
lets one position's value *influence another's*. Iterating them therefore permutes-and-relabels but
never avalanches.

The lesson for a real diffusing cipher is precise: **avalanche requires a value-mixing layer**, one
where an output symbol is a function of *several* input symbols. The classical mechanics that provide
it are exactly two we formalized — **linear mixing** (Hill's invertible matrix: `c = A·p`, so every
output coordinate with a nonzero column entry depends on that input; AES's MixColumns is the modern
form) and **fractionation** (Bifid: split each letter into coordinates and *recombine coordinates from
different source letters*, so one input letter's two coordinates land in two different output letters —
branch number 2). Pure `Sym(n)` transposition is the diffusion primitive with the *weakest* possible
spreading; it earns its place only in composition with a mixing layer, and only across many rounds.
So the corrected SPN recipe is confusion ∘ **mixing** ∘ transposition — and Glacis, honestly, is the
control that shows why the middle term cannot be dropped. Its successor swaps the permutation-only
diffusion for a Hill-linear or fractionating mix and should reach full avalanche within a few rounds;
that avalanche bound is the diffusion theorem to prove next (a branch-number / wide-trail argument).

## 8. The deepened axes, and the design constraints for a new cipher

The per-axis deepening (`rocq/theory/*.v`, each 0-axiom and CAS-cross-confirmed) turns the informal
landscape of §§1–7 into a set of **machine-checked design constraints**: for each classical family we
proved *both* its algebraic structure and the exact property an attacker exploits, so "what a secure
cipher must not do" is now a list of theorems, not folklore.

| Axis | Structure proven | Weakness proven (the constraint) | File |
|---|---|---|---|
| **Confusion** | shift = cyclic `Z/26` (`orbit_return`: `26/gcd(k,26)`-cycles); affine = `(Z/26)*⋉Z/26`, order 312, shift group inside | a fixed substitution only *relabels* the frequency histogram — same multiset (`subst_histogram_multiset_preserved`) → frequency analysis | `Confusion.v` |
| **Diffusion** | transposition = `Sym(n)` on positions; multiset-preserving | branch number **1**: one input → one output (`transposition_*`), no spreading → anagramming, and *no avalanche* (Glacis, §7) | `Fractionation.v`, `Cryptanalysis.v` |
| **Fractionation** | base-`b` coordinate bijection (`from_to_digits`) | *positive* result: branch number **≥ 2** (`diffusion_branch_two`) — the value-mixing transposition lacks | `Fractionation.v` |
| **Keystream** | one `feedback_roundtrip` over a state machine; senc/Autokey/Gromark are instances | a linear-recurrence (LFG/LFSR) keystream is a *linear map of the seed* (`lfg_raw_linear`) → solvable from `O(L)` output; fixed schedules are periodic (`fixed_sched_kasiski`) → Kasiski | `Keystream.v` |
| **Secrecy** | OTP is perfectly secret (`otp_perfect_secrecy`, one key per `(m,c)`) | Shannon: `|K| ≥ |M|` (`shannon_short_key_not_secret`); every short-key cipher is non-surjective → not secret | `Secrecy.v` |
| **Linearity** | affine/Hill are invertible linear maps | two known pairs *pin* the key, with a closed form (`affine_key_determined`/`affine_recover_a`) → known-plaintext | `Cryptanalysis.v` |
| **Composition** | `spn_roundtrip`: correctness at any depth from one induction | `spn_necessity`: substitution preserves the frequency multiset, transposition preserves the letter multiset — each half transparent to one attack | `CipherTheory.SPNetwork`, `Cryptanalysis.v` |

**The synthesis — a checklist for a new cipher, every item a theorem it must escape:**

1. **Confusion must be nonlinear and data-dependent.** A fixed relabeling is read off the histogram
   (`subst_histogram_multiset_preserved`); a linear map is solved from two pairs (`affine_key_determined`).
   So the S-box must be nonlinear (Glacis's `sbox8` is provably non-affine) *and* vary with the key/data.
2. **Diffusion must mix values, not just move them — branch number ≥ 2.** Pure `Sym(n)` transposition
   has branch 1 and gives no avalanche (Glacis, `diffusion_output` locality); the mixing must be
   Hill-linear (`c = A·p`) or fractionating (`diffusion_branch_two`) so one input reaches many outputs.
3. **Compose them, and iterate.** Neither half alone hides both invariants (`spn_necessity`); the
   composition must disturb frequency *and* multiset (Nicodemus does). Correctness of the iterated
   tower is then free (`spn_roundtrip`); the remaining obligation is an *avalanche/wide-trail* bound.
4. **Keystreams: avoid linear state.** A linear-recurrence generator is solved from its output
   (`lfg_raw_linear`); a periodic schedule is caught by Kasiski (`fixed_sched_kasiski`). Feedback
   (self-synchronizing, `feedback_roundtrip`) buys aperiodicity but plaintext-feedback leaks statistics.
5. **Know where you sit against Shannon.** Perfect secrecy needs `|K| ≥ |M|` (`Secrecy.v`); any usable
   short key is provably below it, and the structure that makes the key usable is what a cryptanalyst
   attacks. A design chooses its point on that trade deliberately.

**Two novel-scheme tracks fall out, one per objective function:**

- **Computer track — Glacis's successor.** Glacis is the honest control: nonlinear S-box (✓ constraint 1)
  but permutation-only diffusion (✗ constraint 2), so avalanche is pinned at 1/8. The fix is exactly
  constraint 2 — swap the position permutation for a Hill-linear `MixColumns`-style layer or a
  fractionating layer, giving branch ≥ 2, and prove the avalanche bound. Everything else (round-trip at
  any depth, key schedule) is already in place.
- **Hand track — Rimekey (the user's target).** Optimizes the *human* objective (§ pen-and-paper): the
  tabula recta is provably the group's Cayley table (`tabula_is_mshift`) so a person does zero mental
  arithmetic; the key self-extends from a memorable primer; and errors self-synchronize
  (`rimekey_error_resynchronizes`) so human slips stay local. It deliberately accepts constraint-1/2
  failure (it is linear over `Z/26`, no computer-strength) in exchange for being computable unaided —
  the best cipher a person can *use*, formally understood. Its next rung is a memorizable nonlinearity
  (a small S-box or keyed alphabet), trading a little memorability for real strength — the exact
  frontier the design criteria name.

## 9. The Rimekey v1 break: ciphertext feedback leaks unless the feedback is keyed

Before adding a nonlinearity, Rimekey v1 must face a harder verdict — and it is the honest analogue of
§7's "Glacis avalanche = 1/8". Rimekey v1's keystream is `k_i = (c_{i-1} + c_{i-2}) mod 26`: a function
of **ciphertext alone**, with no secret in it. The 2-letter primer seeds only the first two positions.
The consequence is fatal (`rocq/theory/HandCipher.v` Part 4, `cas/31_rimekey_break.gp`):

> **`rimekey_v1_broken` (0-axiom).** For every primer and message, the *keyless* decryptor
> `rimekey_attack ct = rimekey_dec_aux 0 0 [] ct` — which reads only the ciphertext — recovers the
> plaintext at **every** position `i ≥ 2`: `p_i = (c_i − c_{i-1} − c_{i-2}) mod 26`. Only positions 0,1
> are protected, by the `26² = 676` primer (`rimekey_v1_leading_hidden_HELLO`, and CAS check 2: exactly
> one primer matches a known 2-letter head). So v1 provides essentially **no confidentiality** — all but
> the first two letters fall out of the ciphertext with no key.

The mechanism made this *look* like a feature: because the keystream is a public function of ciphertext,
both legitimate parties regenerate it, which is exactly why v1 self-synchronizes (§ Part 3) — and it is
*also* exactly why the attacker regenerates it. Self-synchronization and the leak are the same fact.

**The design lesson, now a constraint on the hand track.** *Ciphertext feedback leaks unless the
feedback function is itself keyed.* Modern CFB survives precisely because its feedback runs through a
keyed block cipher `E_K`; Rimekey's runs through key-free addition, so the keystream carries no secret.
This sharpens §8's constraint 4: feedback buys aperiodicity and self-synchronization, but the *combiner*
must depend on the key or the whole keystream is public. Rimekey's next rung (a keyed mixed alphabet /
memorizable S-box) is therefore not merely a strength upgrade — it is the **minimum fix that makes the
cipher secret at all**, by putting the secret where the feedback reads it.

## 10. Rimekey2: the keyed feedback path (the fix, and its honest ceiling)

Rimekey2 (`rocq/theory/Rimekey2.v`, all headline theorems 0-axiom; `cas/32_rimekey2.gp`) applies §9's
lesson minimally. Keep the memorable, self-synchronizing two-back ciphertext feedback, but route it
through a **secret keyed alphabet** `π` (a keyword-mixed row the cipherer memorizes) — one extra square
lookup per letter:

> `k_i = π((c_{i-1} + c_{i-2}) mod 26)`  for `i ≥ 2` (primer for `i < 2`); `c_i = (p_i + k_i) mod 26`.

This is exactly CFB with the "keyed block cipher" specialized to a hand-computable monoalphabetic
substitution. What is now machine-checked:

- **Correctness is free of any assumption on `π`** (`rimekey2_roundtrip`): the feedback argument is a
  value *both* parties hold, so both realize the identical shift and `mshift`/`munshift` cancel — no
  invertibility hypothesis needed. The identity alphabet collapses it back to v1 (`rimekey2_id_is_v1`).
- **The v1 ciphertext-only break is defeated** (`rimekey2_defeats_keyless_attack`,
  `rimekey2_ciphertext_only_insufficient`): the keyless attacker can still form the public sum
  `(c_{i-1}+c_{i-2})`, but cannot evaluate `π` on it, so it recovers `p_i + π(s_i) − s_i` and errs
  wherever `π(s_i) ≠ s_i`. CAS: the attack's mean corrupted fraction jumps from **0.000** (v1) to
  **0.963** under a random keyed alphabet.
- **The key is observable per feedback value** (`rimekey2_key_distinguishes_at_zero`): distinct
  alphabets separate on a probe reaching the value they differ on. This is the keyspace's strength
  (up to `26!` keyword-mixed rows) *and* its ceiling.
- **Self-synchronization is inherited** (`rimekey2_error_prefix_unaffected`): decryption reads the same
  public feedback positions, merely composing `π`, so a lone error still cannot reach backward; the
  forward-resync half mirrors v1's `dec_skipn_run` argument and is witnessed in CAS.

**Honest ceiling (the opening for task #36).** Rimekey2's feedback is *monoalphabetic*: the same
observability that gives the keyspace means ~26 known-plaintext letters that sweep the feedback range
recover `π` entrywise. So Rimekey2 defeats **ciphertext-only** recovery but not **known-plaintext** —
the classic monoalphabetic wall. It satisfies §8 constraint 4 (secret in the combiner) but not yet
constraint 1 (the combiner is still a fixed substitution, read off the histogram of `(s_i, k_i)` pairs
given cribs). The next rung is a *data-dependent / nonlinear* keyed combiner that resists that entrywise
recovery — the genuine memorizable nonlinearity.

## 11. RimekeyNL: two nonlinear rungs, and what each provably buys

`rocq/theory/RimekeyNL.v` (all headline theorems 0-axiom; `cas/33_rimekey_nl.gp`) adds nonlinearity to
Rimekey2's keyed feedback in two rungs, each with a certificate of *exactly* the attack it closes — and
one honest negative surprise from the even modulus.

**Rung 1 — a non-affine keyed alphabet (closes the linear 2-crib shortcut).** Rimekey2's keyed alphabet
`π` might be *affine* (`π x = (a x + b) mod 26`), and an affine alphabet is pinned by just **two**
known-plaintext cribs (`Cryptanalysis.v` `affine_key_determined`). A keyed **quadratic**
`pi_quad a b c x = (a x² + b x + c) mod 26` escapes this: its consecutive differences are not constant
mod 26 (`pi_quad_not_affine` via `affine_consec_diff`), and two quadratics can agree on two cribs yet
differ on a third (`quad_not_two_crib_determined`) — so two points cannot pin a nonlinear alphabet, and
the attacker is forced back to the full sweep.

**The honest surprise — non-affine ≠ differentially strong over an even modulus.** One expects a quadratic
to also have low differential uniformity; over `Z/26` it does **not**. At `Δ = 13`, `2·Δ = 26 ≡ 0`, so
`(x+13)² − x² ≡ 13` for *every* `x` — a total collapse, forcing differential uniformity to the maximal
`26` (CAS: all 26 inputs share one difference). So `x²` is non-affine but differentially degenerate. A
keyed **lookup** alphabet (a keyword-mixed permutation) instead measures DU ≈ **10** — genuinely nonlinear.
Two lessons fall out: (i) prefer the hand-friendly *lookup* alphabet over arithmetic nonlinearity — it is
both easier by hand *and* differentially stronger here; (ii) the modulus itself matters (26 = 2·13 is
hostile to quadratic nonlinearity), which is exactly the axis task #41 opens. Rung 1 also does *not* lift
the monoalphabetic ceiling: whatever `π`, it is still a function of one feedback value, so ~26 cribs
recover it entrywise. Rung 1 defeats the *linear/affine* shortcut, not known-plaintext.

**Rung 2 — bigram feedback (raises the known-plaintext bar itself).** Key the feedback on the *pair*
`(c_{i-1}, c_{i-2})` through a two-lookup table `tbl x y = π((x + π y) mod 26)` (`rimekey3`). Because `y`
passes through `π` before the sum, the shift does **not** factor through `x + y`
(`rimekey3_feedback_not_through_sum`: equal-sum pairs `(0,1)`,`(1,0)` give different shifts; CAS: all 26
sum-classes are split). An analyst can no longer treat the key as 26 unknowns indexed by the sum — the
key is a genuine function of 676 pairs, so the known-plaintext bar rises from 26 values toward 676. And
round-trip is still free for *any* table (`rimekey3_roundtrip`: both parties hold both taps), just as for
Rimekey2 — so this costs the hand-cipherer only a second square lookup per letter.

**The frontier, made concrete.** v1 (broken, ciphertext-only) → Rimekey2 (keyed, defeats ciphertext-only,
KP bar 26) → rung 1 (non-affine, defeats the 2-crib linear shortcut) → rung 2 (bigram, KP bar 676). Each
step is one more memorized element (a mixed alphabet; then a second lookup) traded for one named attack
closed — the memorability↔strength frontier the hand-cipher criteria (§ pen-and-paper) name, now a ladder
of theorems rather than folklore. None claims computer strength; each states its own ceiling.

## 12. The diffusion asymmetry, and a streaming-security model

`rocq/theory/StreamSecurity.v` (0-axiom) formalizes two things the earlier sections used informally.

**The diffusion asymmetry.** Rimekey runs a single ciphertext-feedback recurrence
`k_i = f(c_{i-1}, c_{i-2})`, `c_i = (p_i + k_i) mod 26`, yet its two sides have opposite locality.
Decryption is *local*: a lone ciphertext error at position `j` is confined to the window `{j, j+1, j+2}`
and then re-synchronizes (`rimekey_error_prefix_unaffected` / `_resynchronizes`), because the decryptor
reads only ciphertext taps `i-2, i-1, i`. Encryption is *non-local*: because positions `< j` fix the
threaded state, the keystream symbol `k_j` is shared between any two plaintexts agreeing before `j`
(`enc_key_shared_at_j`), so a plaintext edit at `j` necessarily surfaces in ciphertext `j`
(`enc_local_change_at_j`, via injectivity of `mshift`) — and since `c_j` then feeds every later keystream
symbol, the perturbation propagates arbitrarily far forward, witnessed by a position-0 edit that changes
ciphertext position 9 (`enc_propagation_unbounded_HELLO`). Same feedback, opposite locality: the
decryptor's bounded window *is* the encryptor's forward-only sensitivity read backward, which is exactly
the mechanism that yields self-synchronization. We prove the encryption-side position-`j` necessity
universally and the forward reach existentially (a downstream delta can cancel at an individual position
over Z/26, so "all later positions differ" is deliberately not claimed) — `diffusion_asymmetry` packages
both halves.

**Streaming-security model.** We factor the v1 break into a cipher-agnostic predicate `keystream_public`
— "the keystream is a public function of the ciphertext alone." Rimekey v1 satisfies it
(`v1_keystream_public`), and any such cipher is broken ciphertext-only past the primer
(`public_keystream_broken`, instantiating `rimekey_v1_broken`). The remedy is a secret in the combiner:
Rimekey2's keyed feedback violates the predicate and the keyless attacker then fails
(`secret_feedback_defeats_break`). This ties to the secrecy axis: Rimekey's ciphertext is a deterministic
function of the short primer over a fixed alphabet (`rimekey_ciphertext_determined_by_primer`,
`rimekey_ct_length`), so the reachable ciphertexts are a `26^L` slice of `26^n` — the same short-key gap
that breaks Caesar in `Secrecy.caesar_not_perfectly_secret`. Even keyed-feedback Rimekey is a
classical-strength hand cipher, not a one-time pad.

## 13. Statistical validation (CAS battery)

`cas/34_rimekey_flatness.gp`, `cas/35_rimekey_ioc.gp`, `cas/36_rimekey_attackcost.gp` confirm empirically
what §§9–11 argue structurally. On English-skewed plaintext (length 2000), the chi-square of the letter
histogram against uniform falls from **1419 (plaintext)** to **25.0–26.2** for all three variants (right at
the df=25 uniform expectation, under the ~44 critical value), whereas a monoalphabetic substitution control
*preserves* it (**1405**) — substitution only permutes the histogram, feedback flattens it. The Index of
Coincidence collapses from plaintext **0.0654** to **0.0384–0.0385** (≈ 1/26), erasing Friedman's key-length
signal, while a period-7 Vigenère control keeps an elevated profile and a low-lag **autocorrelation spike at
lag 7 (0.066 vs 0.038 off-period)** — the Kasiski handle Rimekey lacks (peak autocorrelation ~0.045, the
statistical floor). On attack cost, *counting* cribs makes the ladder concrete: v1 broken ciphertext-only
(0 cribs, head keyspace exactly 676); Rimekey2's monoalphabetic feedback recovered entrywise in ~**103 crib
letters** (coupon-collector over 26 feedback values); an **affine** alphabet collapses to just **2 cribs**,
but a keyed **lookup** alphabet defeats that 2-crib solve in 200/200 trials; the **bigram** feedback exposes
~**300 distinct pairs vs 26 sums** in a 400-letter crib, lifting the known-plaintext bar from O(26) toward
O(676). Measured ordering — v1 (0) < affine (2) < Rimekey2 (~26) < bigram (O(676)) — matches §11. (Caveat:
Monte-Carlo estimates at modest sample sizes with deliberately loose thresholds; the O(676) bigram bar is
an extrapolated distinct-pair count, not a run-to-completion recovery.)

## 14. Hand-usability (the pen-and-paper deliverable)

`notes/rimekey-fieldcard.md`, `notes/rimekey-worked-examples.md`, and `notes/rimekey-usability.md` carry the
human-factors axis: one-screen field cards per variant, full on-the-square encipher/decipher worked
examples cross-checked to the Rocq pinned vectors (v1 HELLO → `K,S,N,Q,R,D,I,C,V,A`; Rimekey2 `msg_cex`
under `pi_swap01`; the miskey error window `{j,j+1,j+2}` and resynchronization), a repeatable time-and-error
protocol, and the frontier table. **Frontier conclusion:** the sweet spot is Rimekey2 with a keyword-mixed
(non-affine) keyed alphabet — one memorized alphabet and one extra strip lookup per letter over broken v1
(2→3 lookups) crosses to ciphertext-only security *and* defeats the linear 2-crib shortcut; the bigram's
second lookup (3→4) is worth it only against a known-plaintext threat. Prefer a keyed *lookup* alphabet over
an arithmetic `x²` S-box (the Δ=13 collapse over `26=2·13`), and note the alphabet-size↔usability tension
(bigger square = slower + glyph confusion 0/O, 1/I) that task #41 takes up.

## 15. The alphabet-size axis

`rocq/theory/Modulus.v` (0-axiom; `cas/37_alphabet_expansion.gp`, 24/24) lifts the shift/affine algebra
off the fixed `m = 26` and studies `m ∈ {26, 32, 52, 62}` (A..Z, a confusable-pruned base32, a-zA-Z,
a-zA-Z0-9): the shift orbit length is `m/gcd(k,m)` at every `m` (`orbit_return_gen`), and an affine
multiplier is invertible iff `gcd(a,m)=1`, proven both ways (`affmul_unit_has_inverse` via Bézout;
`affmul_nonunit_collapses` collapses `0` and `m/g`). `φ(m) = 12/16/24/30` and affine order
`φ(m)·m = 312/512/1248/1860` across the candidates. The ergonomic verdict: expansion is a poor trade for
hand use. Case adds exactly **+1 bit/symbol** but only when *semantic* — a unigram-IoC probe shows cosmetic
case leaves the histogram (and its breakability) essentially unchanged (0.065→0.059), and even semantic case
never reaches the `1/52` uniform floor, so the §6 frequency weakness survives at every `m` — while
quadrupling the memorizable square (`52² = 2704 = 4·676`). Digits add only **+0.254 bit** yet contribute the
most glyph confusion (`0/O, 1/I/l, 2/Z, 5/S, 8/B`) and the largest square (`62² = 3844`). All four writable
moduli are even, so §11's `Δ = m/2` quadratic collapse is `m`-independent — a further argument for a keyed
*lookup* alphabet over arithmetic nonlinearity. **Recommendation:** keep `m = 26` with a Baudot-style
figure-shift for rare case/digits (preserving the small square, the `26!` keyed alphabet, and the
bounded-error self-sync), reaching for a confusable-pruned base32 (`m ≈ 32`, Crockford drops `I/L/O/U`) only
when the plaintext is natively alphanumeric.

## 16. Differential & linear cryptanalysis over Z/m (a machine-checked attack framework)

`rocq-proofs/DifferentialCryptanalysis.v` (0-axiom; instantiated in `rocq/theory/DiffCryptDemo.v`, cross-
confirmed by `cas/38_ddt.gp`) lifts differential/linear cryptanalysis from a CAS *measurement* (cas/33) to
a reusable *theory* over a general modulus `m`. An S-box is any `f : Z -> Z` on the residues `0..m-1`; the
Difference Distribution Table cell `ddt_count m f dx dy` counts inputs `x` with `(f(x+dx) - f(x)) mod m = dy`,
and differential uniformity `du m f` is its maximum over nonzero input differences. Proven for general `m`:
each DDT row partitions the `m` inputs (`ddt_row_sum`); an **affine** S-box `f x = (a x + b) mod m` has the
worst possible `DU = m` (`affine_du_max`, its difference `(a·dx) mod m` is constant in `x`); and — promoting
§11's CAS observation to a theorem — over any **even** modulus the *nonlinear* map `x^2 mod m` also collapses
to `DU = m` at `dx = m/2` (`sq_even_du_max`; `sq_du_26` gives the concrete `du 26 (x^2 mod 26) = 26`). A
counting "affine-predictability" proxy (`lin_best`, honestly *not* the complex-character Fourier linearity of
Z/m — that is out of scope for an integer-only development) shows affine maps are perfectly predictable
(`affine_lin_best_max`). Instantiated on the corpus' real S-boxes the security gap is concrete and matches
CAS value-for-value: Glacis' `sbox8` has `DU = 5, lin_best = 16`; the keyed-lookup alphabet `DU = 10,
lin_best = 14`; Glacis' `diff8` over Z/8 has `DU = 4` — every genuinely nonlinear S-box beats the
affine/even-modulus ceiling of `m`. This is the foundation the wide-trail bound builds on: once an S-box's DU
is a theorem, "no differential trail over R rounds exceeds probability `(DU/m)^(active S-boxes)`" becomes a
composable, checkable claim.

## 17. Glacis-2: a branch >= 2 mixing layer, and full diffusion by R=4

Glacis (§7) diffuses by a pure position permutation — branch number 1, avalanche pinned at 1/8, because a
permutation only relabels a single active symbol. Glacis-2 (`rocq/theory/Glacis2.v`, 0-axiom;
`cas/39_glacis2.gp`) keeps Glacis's keyed shift and nonlinear S-box verbatim and replaces the diffusion with a
two-part mixing stage: a MixColumns-style linear column map `c = A*p mod 26` with `A = [[1,1],[1,2]]` (det 1,
invertible over Z/26), followed by Glacis's permutation to spread mixing across columns. Because A is
invertible the mixing layer has **branch number >= 2** — proved generally (`mixcol_branch_two`): every nonzero
input column difference forces at least one active output, the value-spreading a permutation structurally
lacks. The concrete matrix reaches the maximal 2x2 branch number 3 for every nonzero difference *except* the
single Z/26 zero-divisor case `dy=13` (`2*13 = 0`), pinned honestly by `mixcol_dy13_only_branch_two` — the
field-vs-ring price of a real modulus (over GF(2^k) or a prime, A would be strictly MDS). Correctness at any
round depth is inherited for free from the `CipherTheory.SPNetwork` framework (`glacis2_roundtrip`).
Numerically Glacis-2's avalanche climbs 2->4->6->8 of 8 over rounds 1–4 — **full diffusion by R=4, mean
7.70/8** — versus Glacis's fixed 1/8. The per-round-pair trail-weight step (`wide_trail_step`,
`du^k * m^B <= du^B * m^k` for `B <= k`) packages the arithmetic so the R-round avalanche/trail bound (§ next)
composes it against the S-box DDT number from §16 (Glacis's `sbox8`: DU = 5 over Z/26, per-active-box factor
5/26). Honest scope: branch >= 2 is general; branch 3 is generic-but-not-universal over Z/26 (the dy=13 drop);
the full combinatorial R-round active-S-box count and the all-R avalanche theorem are the next task, which
this section's per-round-pair step feeds.

## 18. The wide-trail bound — the project's first positive security theorem

Composing the per-round-pair trail-weight step `du^k * m^B <= du^B * m^k` (§17's `wide_trail_step`, itself
resting on the branch-number fact `mixcol_branch_two`) over the SPN round structure yields the corpus's first
*positive* security result (`rocq/theory/Glacis2Bound.v`, 0-axiom; `cas/40_widetrail.gp`). It flips the
project's thesis: alongside "prove ciphers BROKEN" (rimekey_v1_broken, Glacis avalanche=1/8, x^2 collapse) we
can now "prove a cipher STRONG in a stated model."

**The theorem** (`glacis2_no_high_prob_trail`): for Glacis-2, no single differential characteristic over R
rounds has probability exceeding `(du/m)^(B*floor(R/2))`, a ceiling that decays geometrically in R. For the
concrete instance (`sbox8` differential uniformity `du = 5` from §16, modulus `m = 26`, guaranteed branch
number `B = 2` from §17) the decisive integer inequality `5^28 * 2^64 < 26^28` is machine-checked
(`glacis2_28_rounds_trail_bound`), so **at R = 28 rounds every single differential trail has probability below
2^-64** — and R = 27 provably does not yet suffice (`glacis2_27_rounds_not_yet`). The same wide-trail
arithmetic instantiated at the affine-predictability proxy `lin_best = 16` bounds single linear
characteristics (`glacis2_no_high_corr_linear_trail`; R ~ 92 for a comparable target). CAS independently
recomputes du=5, lin_best=16, the branch number, and confirms empirically-searched short-round trails respect
the ceiling.

**Honest scope (prominent, CLAUDE.md #5).** This is a single-CHARACTERISTIC bound — the standard first-order
wide-trail guarantee — NOT a proof the cipher is secure. (1) A real differential's probability sums over all
trails with the same input/output difference; this bounds each trail, not the sum (the differential effect;
likewise linear hull vs single characteristic). (2) The "active boxes over a round pair >= branch number" is
proven arithmetically and via invertibility, but the general combinatorial count for arbitrary width is a
`valid_trail` well-formedness hypothesis (every concrete Glacis-2 trail satisfies it; CAS confirms). (3) Out
of model: related-key, structural/integral/algebraic attacks, key-schedule weaknesses, and the exact Fourier
linear correlation (lin_best is a counting proxy). Every theorem says "no single trail exceeds p," never "the
cipher is secure." A single-trail differential-and-linear ceiling is necessary, not sufficient.

## 19. Reduction-style provable security: the classical/modern bridge

`rocq-proofs/ProvableSecurity.v` + `rocq/theory/RimekeyPRF.v` (both 0-axiom) bring the modern game-based canon
onto the Rocq surface, constructively. A distinguisher is a boolean function; "advantage" is modeled
combinatorially as an integer count over an explicit finite key sample (the numerator of `|Pr_real - Pr_ideal|`
over a common denominator — the same integer-fraction discipline as the wide-trail bound, never dividing). On
the PRF game (keyed family vs ideal random function) and an IND game it proves the reduction skeleton: from a
construction-distinguisher `A` and a `world_transform` building `A`'s view from an oracle, the reduced
distinguisher `B(A) = A o world_transform` satisfies `Adv_construction = Adv_PRF(B(A))` (tight, EasyCrypt
`byequiv`-style), with a triangle inequality for multi-hop proofs. `RimekeyPRF.v` instantiates it: because
`rimekey2_enc` uses its alphabet only as a function `Z->Z`, it *is* a world-transform, giving **"Rimekey2 is a
secure stream cipher up to advantage eps if the keyed alphabet pi is an eps-PRF"** (`rimekey2_streamcipher_secure`),
and the analogue for the bigram feedback (`rimekey3_streamcipher_secure`). The games are proven non-vacuous by
a concrete separating adversary.

**The honest payoff.** This replaces the qualitative "classical-strength, not AES" caveat with a precise
statement of *where* the gap is: the ARCHITECTURE is reduction-sound, only the PRIMITIVE is classical. The
premise "pi is an eps-PRF" is a hypothesis the development does not discharge for the concrete hand-computable
alphabets — pi is a fixed 26-letter monoalphabetic map, and §10/§16 already show ~26 cribs recover it, so
`Adv_PRF` is large for those alphabets. Scope of the model (stated at the definitions): advantage is a counting
measure over a finite keyspace with one fixed ideal random function (not a resampling measure-theoretic Pr),
and the adversary is an arbitrary Rocq function with no running-time/query bound — i.e. information-theoretic
indistinguishability of the world-transcripts, no computational hardness. Relating the Glacis-2 wide-trail bound
to a PRP-advantage is noted but not proven (it needs a per-query summation model beyond a one-hop reduction).

## 20. The attack-cost atlas: a verified map of cipher-space

`rocq/theory/AttackCostAtlas.v` (0-axiom; `notes/attack-cost-atlas.md`; `cas/43_atlas.gp` 22/22) unifies the
corpus's scattered weakness- and bound-theorems into a single verified coordinate system. Each modeled cipher
is a point over four attack-class axes — ciphertext-only cribs, known-plaintext cribs, brute-force keyspace
bits, and the wide-trail differential exponent `B*floor(R/2)` — with every coordinate carrying a bound flag
(Exact / LowerBound / UpperBound) and citing the theorem that pins it. On these coordinates we define the
product (Pareto) DOMINANCE order, prove it a strict partial order (`dominates_irrefl/_trans/_asym`) with a
decidable procedure (`dominates_b_correct`), and discharge the dominance chains the theorems support: the
Rimekey ladder (v1 |> Rimekey2 |> bigram; affine |> non-affine |> bigram, tracking the cas/36 crib ladder
0 < 2 < ~26 < 676) and the Glacis-2 differential progression (R=28 |> R=10), plus cross-family placements
(Glacis-2 R=28 |> Caesar, |> substitution). Crucially the atlas is honest about its ceiling: it *proves*
`glacis2_bigram_incomparable` — Glacis-2 and the strongest hand cipher are INCOMPARABLE (Glacis-2 wins the
differential axis; the bigram cipher wins the modeled known-plaintext axis) — so no cipher is silently
over-ranked. Coordinate provenance is flagged: Exact (all co=0 breaks, affine kp=2, keyspace bits from proven
group orders), one-sided (kp=1 / co=1 directions proven, values not), CAS-empirical LowerBounds (kp~26/~676
from coupon-collector/distinct-pair counts), and single-characteristic trail exponents (per Glacis2Bound's
scope). `trail=0` for classical ciphers means "no *proven* differential guarantee," not "differentially
broken" — which is exactly why Glacis-2 lands incomparable to, not dominating, the bigram hand cipher.

## 21. The (effort, security) Pareto frontier

`rocq/theory/EffortSecurityFrontier.v` (0-axiom; `notes/effort-security-frontier.md`; `cas/44_frontier.gp`
22/22). Because the project formalizes *both* the attack-cost axis (§20) and a hand-effort axis, each cipher
becomes a point on an (effort, security) plane and Pareto-optimality becomes a theorem. Effort is a concrete
tuple — table lookups per symbol (v1~2, Rimekey2~3, bigram~4, from the worked examples), memorization load, and
a *proven* error-resynchronization window (the `{j,j+1,j+2}` window of the Rimekey error theorems).
Pareto-dominance (no worse effort, no worse on every attack-cost axis, strictly better on one) is proven a
strict partial order, and v1, Rimekey2, the bigram, Vigenere and the OTP are each proven Pareto-optimal: the
Rimekey ladder *climbs* the frontier, each rung paying +1 lookup to close a named attack, so the rungs are
incomparable and all lie on it (`sweet_spot_is_pareto`).

Two IMPOSSIBILITY theorems make the trade-off a proven wall, not just plotted points: a public-keystream hand
cipher is broken ciphertext-only *at any effort* (`effort_cannot_lift_public_keystream` — only a SECRET, not
more lookups, lifts `co` off 0; generalizes rimekey_v1_broken), and monoalphabetic feedback caps
known-plaintext resistance at the alphabet size regardless of lookups or nonlinearity
(`monoalphabetic_feedback_caps_kp` / `kp_ceiling_flat_in_effort_within_mono` — the ceiling that forced the 2-D
bigram). Honest scope: the effort tuple is a stated abstraction — only the error window is a *proven* effort
coordinate; lookups are procedure cell-reads (the empirical timing protocol lives in notes/rimekey-usability.md),
memory reuses the atlas's part-empirical keyspace bits, and the OTP/Vigenere placements are sentinel/anchor
coordinates. What is PROVEN is the order structure (who dominates whom, who is optimal, the two ceilings); what
is MODELED is each point's placement, only as strong as its flag.

## 22. Prover-in-the-loop generative cipher design

The §8 checklist becomes a set of *decidable* predicates over a candidate's components
(`rocq/theory/DesignConstraints.v`, 0-axiom; `cas/45_generative.gp`; driver `scripts/generate_search.py`,
via uv), and a bounded search loop lets the prover accept or refute proposed constructions — automated cipher
design against verified constraints. Confusion is scored by `sbox_nonlinear m f := du m f <? m` (DU below the
affine ceiling), diffusion by a one-symbol avalanche probe `mixing_spreads` (the decidable shadow of
`mixcol_branch_two`), keystream and Shannon position by declared flags. Every score is a machine-checked
`= true`/`= false`: `sbox_nonlinear 26 sbox8 = true` (DU 5<26), `= false` for `x^2` (the even-modulus
collapse, DU=26) and for any affine map, and `mixing_spreads` true for MixColumns but false for the branch-1
permutation. Over a 40-candidate space (5 S-boxes x 2 mixing x 2 keystream x 2 round counts, cap 200 logged,
no truncation) the loop **rediscovers** all three corpus failures (branch-1 permutation -> no avalanche;
x^2/even-modulus -> differentially degenerate; affine -> DU ceiling) and **accepts** the non-trivial Glacis-2
construction (nonlinear sbox8 + branch>=2 MixColumns + keyed feedback) with a real certificate, plus a second
keyed-lookup design (a family, not one point). Three independent tools (Rocq vm_compute, Python, PARI/GP)
agree on every score. Honest scope: bounded space, single-characteristic proxy metrics — `candidate_accept =
true` is a NECESSARY condition (rediscovers every known failure, admits Glacis-2), NOT a security proof; the
accepted design's strength is only the single-characteristic wide-trail ceiling of §18.

## 23. Three-tool cross-confirmation (adding an adversarial SMT search)

The wide-trail security bound is now verified by three tools that fail along ORTHOGONAL axes (`smt/`,
integrated into `run-check.sh` as a third track that SKIPs cleanly when z3 is absent). Rocq proves, for all
inputs, that no differential characteristic over R rounds exceeds `(du/m)^(B*floor(R/2))` — but only *given*
the wide-trail active-S-box count as a hypothesis (Glacis2Bound's honest-scope premise); a false branch claim
fed in as that premise would prove a false ceiling with a clean proof. PARI/GP recomputes the DDT, branch
number, and pinned thresholds *forward* from the definitions, catching a mismodeled object but never
*searching* for a bound violation. Z3 closes the gap: encoding sbox8's DDT and the mixcol diffusion as
constraints, it searches the trail space for a counterexample — confirming branch >= 2 (UNSAT), the wide-trail
ceiling (UNSAT), and the decisive `5^28*2^64 < 26^28` (negation UNSAT), while independently rediscovering the
honest Z/26 branch-2 exception at the zero divisor 13 (SAT). The three agree; and the value of the third is
demonstrated concretely: the plausible-but-wrong "matrix is MDS => branch 3 everywhere" (true over a field,
false over Z/26) is fed in, and only the SMT search refutes it — with the explicit counterexample (dx,dy)=(0,13)
— whereas a designer who wrote that false branch into the Rocq `valid_trail` premise gets a green proof of a
false ceiling and CAS's mean-avalanche read stays high. A disagreement fails the gate rather than passing
quietly. Honest scope: z3 is fetched at runtime via uv (absent => track SKIPs, cross-confirmation simply
absent there, not faked); the probe bounds a single round-pair characteristic (same single-trail scope as the
other tracks); and it targets the Glacis-2 wide-trail bound specifically — correctness, perfect-secrecy, and
the PRF reductions remain two-tool (Rocq+CAS).

## 24. The known-plaintext wall as a two-sided ruler; unicity distance; and Rimekey4

Two files turn the Rimekey known-plaintext WALL from empirical lower-bounds into a proven, measured ruler,
and a third builds a cipher designed to beat it.

**The KP ruler (`rocq/theory/KnownPlaintext.v`, 0-axiom; `cas/46_kp_unicity.gp`).** The known-plaintext bar
for each rung is now a two-sided theorem about a concrete recovery function. Affine keyed alphabet: two cribs
with unit input-difference pin (a,b) exactly (`affine_kp_two_cribs_suffice`) and one provably cannot
(`affine_kp_one_crib_insufficient`) — the bar is *exactly* 2. General keyed alphabet: the attacker reads
`pi(s) = (c_i - p_i) mod 26` off each crib and recovers pi *iff* the feedback s is covered
(`kp_two_sided`, `kp_recover_domain`), an uncovered value genuinely undetermined
(`kp_uncovered_undetermined`) — so cribs-to-full-recovery = distinct feedback values observed, ceiling 26
(`monoalphabetic_ceiling_26`). Bigram inherits the identical ruler over distinct pairs, ceiling 676
(`bg_two_sided`, `pair_code_injective`, `bigram_ceiling_676`). These promote the atlas's kp coordinates from
LowerBound to **Exact** for the ceiling (the coupon-collector *mean* crib length ~101 letters stays CAS).

**Unicity distance (`rocq/theory/UnicityDistance.v`, 0-axiom).** Shannon's `U = H(K)/D` with proven key
entropies — 9<=H<10 bits for the 26^2 primer, 8<=H<9 for the affine alphabet, and 88<=H<89 for the full 26!
keyed alphabet from the closed inequality `2^88 <= 26! < 2^89` (`fact26_bounds`) — over a *stated* source
redundancy D. The rank U(affine) < U(primer) < U(keyed) is proven for every D>0 (D cancels, so the ordering is
model-independent); with the English figure D=3.2 bits/symbol the concrete distances are ~3, ~3, ~28 symbols.
Honest: D is a property of the message source, not the cipher — only the H(K) half is proven; the scale is
model-conditional, the ordering is not.

**Rimekey4 (`rocq/theory/Rimekey4.v`, 0-axiom; `cas/47_rimekey4.gp`).** The attempt to beat the wall, still
hand-computable: the keyed alphabet becomes STATE — a running strip, advanced each step by the
ciphertext-derived feedback (a Saint-Cyr slide). Two update families: additive (slide by the feedback, the
affine control) and nonlinear (swap the two strip entries the feedback indexes). Because each position uses a
different strip, the effective substitution at a fixed feedback value now VARIES (measured: up to 18 distinct
shifts additive, 10 nonlinear, vs 1 for a fixed alphabet) — cribs stop pooling. Round-trip is free for any
update rule and any starting table (`rk4_roundtrip`). Adding state has a PROVEN cost: self-synchronization is
only half-preserved — the backward-unaffected half survives (`rk4_error_prefix_unaffected`) but the lag-2
forward RESYNC is destroyed (`rk4_add_error_unbounded_forward`, `rk4_swap_error_unbounded_forward`,
`rk4_error_does_not_resync`; CAS: a lone error corrupts ~17 (additive) / ~3.5 (nonlinear) later positions).
Whether the crib-pooling defeat actually raises the KP/unicity bar past the bigram is the verdict (§ next):
this section proves correctness and characterizes the error-window cost only, and claims NO KP-resistance yet.

## 25. The Rimekey4 verdict: additive unwinds, nonlinear beats 676 (at a cost)

Applying the §24 known-plaintext/unicity ruler to the self-modifying alphabet (`rocq/theory/Rimekey4Cryptanalysis.v`,
0-axiom; `cas/48_rimekey4_verdict.gp`) splits the two update families cleanly.

**The additive advance UNWINDS — completely.** Sliding the strip by the feedback is affine over Z/26: the
slide accumulates a *public*, ciphertext-computable offset `acc = sum of past feedbacks`, so the effective
shift `k_i = (s_i + acc_i) mod 26` is a public function of the ciphertext. A machine-checked keyless recovery
(`rimekey4_additive_unwinds`) inverts it past the primer with ZERO cribs (CAS: 0 mismatches / 3000 trials; and
subtracting the accumulator removes every crib-pooling conflict). Additive self-modification adds no
known-plaintext resistance whatever — it collapses to the v1 public-keystream break, *below* Rimekey2's wall.
On the atlas it coincides with v1 (`rimekey4_add_coincides_v1`), and on the frontier it is Pareto-DOMINATED by
v1 (`v1_pareto_dominates_rimekey4_add`) — same broken security, strictly more effort and a blown-open error
window. The honest negative, in the tradition of the v1 break.

**The nonlinear (swap) advance BEATS 676 — by the honest weaker route.** Swapping the two strip cells the
feedback indexes is not affine-collapsible: the swap table is a message-history-dependent permutation with no
public accumulator, so the linear strip-off provably FAILS (`rimekey4_nonlinear_resists_additive_attack`) and
cribs no longer pool into any fixed 26- or 676-entry table (CAS: same-feedback conflicts stay irreducible for
swap, ~70, but become removable ->0 for additive once the accumulator is subtracted — the clean separator). On
the atlas this lifts the KP bar strictly past the bigram's 676 (`rimekey4_nl_dominates_bigram`, kp=677 as a
LowerBound = "past 676, shortcuts closed", NOT a proven exact super-676 crib count) — the widest hand-cipher KP
bar in the corpus, incomparable to Glacis-2 (`glacis2_rimekey4_nl_incomparable`).

**But the gain is PAID FOR, and the frontier says so.** Carrying state destroyed bounded self-synchronization
(§24's `rk4_*_error_unbounded_forward`, error window 3 -> unbounded). So on the (effort, security) plane the
nonlinear rung does NOT Pareto-dominate the bigram (`rimekey4_nl_not_pareto_dominates_bigram`,
`bigram_not_pareto_dominates_rimekey4_nl`) — it is a DISTINCT, more-secure-but-more-fragile point
(`rimekey4_frontier_verdict`), a stronger-KP cipher purchased with error-fragility, not a free upgrade. A
time-varying keyed alphabet is a step TOWARD a PRF (query independence widens the KP gap past any fixed table,
`RimekeyPRF.time_varying_alphabet_widens_kp_gap`) but stays a CLASSICAL hand cipher: a wider crib gap, not
computer-strength. Honest scope: "beats the wall" = cribs-to-recovery/unicity in the stated model; the kp=677
is a LowerBound (no hardness bound claimed); the error-window collapse and the additive unwind are the fully
proven parts.

## 26. Making the effort axis real, and the figure-shift variant (the finishers)

**Measured usability (§21 made real; `usability/sim_usability.py`, `cas/49_usability.gp` 19/19).** The Pareto
frontier's effort coordinates were honestly MODELED — only the error-resync window was proven. A Monte-Carlo
human-error/timing simulator (stated inputs: per-lookup ~1.2-2.2s, per-op slip ~0.6-2.0%, a decipher penalty,
a costlier strip-advance) turns lookups-per-symbol into SIMULATED seconds- and error-per-symbol: enc/dec time
and error rise monotonically v1 < Rimekey2 < bigram (2->3->4 lookups), so the integer lookups coordinate is a
faithful proxy and every Rocq Pareto verdict survives measurement. The headline result is the message-level
failure-rate-vs-LENGTH curve: the self-synchronizing variants (v1/Rimekey2/bigram) have catastrophic
message-failure flat at 0 for all lengths (their {j,j+1,j+2} window is a proven bound — a slip is a local,
context-repairable garble), whereas Rimekey4's compounds toward 1 with length (0.18 at 10 letters, 0.87 at
100, ~1 at 500) because its proven unbounded forward window turns any single strip-advance slip into total
loss of the tail. This is the MEASURED face of §25's verdict: Rimekey4's KP gain (676->677) is bought with
message-level fragility growing in length, so for hand use the bigram's bounded window is the more robust KP
upgrade, and the Rimekey2 non-affine sweet spot survives the measured error rates unchanged. (All SIMULATED
with stated inputs; the ordering and both curve shapes follow from the procedure structure and the proven
error-window theorems, not the constants.)

**The figure-shift variant realized (§15 addendum; `rocq/theory/RimekeyFigShift.v` 0-axiom;
`cas/50_figshift.gp` 14/14).** The alphabet study's recommendation — keep m=26, carry case/digits by a
Baudot/telegraph figure-shift rather than growing the 26x26 square to 52x52 — is now formal: a two-bank source
alphabet (Letters/Figures) encodes to a 26-letter residue stream via a reserved SHIFT symbol (residue 25) that
toggles banks. The layer round-trips (`figshift_roundtrip`); the encoded stream is a valid 26-letter text so
the tabula recta stays exactly 26x26 (`figshift_stream_is_text`); running Rimekey2 over it and decoding
recovers the message (`figshift_cipher_roundtrip`) — the SHIFT symbol is just plaintext to the cipher, so
figure-shift INHERITS Rimekey2's security verbatim rather than adding any. Overhead is two shift symbols per
contiguous figures RUN, not per figure (`figures_run_costs_two`; worst case <= 2x length). In the same pass
Rimekey2's round-trip was consolidated onto the reusable `FeedbackCipher` core (`rimekey2_roundtrip_via_core`):
the enc side is a definitional instance and the dec side an instance on residue ciphertexts (honestly
conditional — the ciphertext-feedback mismatch the core's header flagged), making Rimekey a genuine
specialization of the one generic feedback round-trip. The canonical, adoptable spec is `notes/rimekey-spec.md`:
the recommended variant is Rimekey2 with a keyword-mixed non-affine keyed alphabet (NOT Rimekey4 — its KP gain
destroys bounded self-sync), one-line summary "ciphertext-only defeated and the affine 2-crib shortcut closed,
but a ~26-crib known-plaintext ceiling remains — a classical hand cipher, not computer-strength."

## 27. The L-gram feedback family — the clean Pareto climb Rimekey4 wasn't

The Rimekey4 verdict (§25) showed nonlinear self-modification beats the bigram's 676-crib known-plaintext bar
only by carrying mutable state that destroys bounded self-synchronization — a single slip corrupts the tail
forever. The L-gram (`rocq/theory/RimekeyLgram.v`, 0-axiom; `cas/51_lgram.gp`) fixes this WITHOUT mutable
state: it keys the shift on a *bounded but wider* window — the last L ciphertext letters through L nested strip
lookups with one memorized alphabet, `k_i = pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L})...)))`. This is CFB
with a keyed L-block window; L=2 is exactly the existing bigram (`rimekey_lgram_L2_is_bigram`).

Round-trip holds for any pi and any L (`rimekey_lgram_roundtrip`). Because the shift reads only the last L
ciphertext letters, a slip at j is confined to `{j,...,j+L}` (width L+1) and the cipher RESYNCHRONIZES at
j+L+1 — proven in BOTH halves (`rimekey_lgram_error_prefix_unaffected`, `rimekey_lgram_error_resynchronizes`,
generalizing HandCipher's lag-2 `dec_prefix_agree`/`dec_skipn_run` to lookback L), a bounded window unlike
Rimekey4's unbounded one (CAS: L+1=5 vs Rimekey4's mean 17.4). The known-plaintext bar rises to the
distinct-L-gram ceiling `26^L`: the L-gram code is injective on residue L-tuples (`lgram_code_injective`, the
generalization of `pair_code_injective`), inheriting the two-sided KP ruler.

On the attack-cost atlas the L-gram (L=3, kp=26^3=17576) DOMINATES the bigram, Rimekey2, AND Rimekey4-nonlinear
(`rimekey_lgram_dominates_bigram/_rimekey2/_rimekey4_nl`); on the effort-security frontier it is the clean
Pareto point Rimekey4 was not (`lgram_beats_rimekey4_nl_on_security_and_robustness`: strictly higher KP AND a
proven bounded window 4 < 1000, same memory, honest +1 lookup). Honest scope: `26^L` is the distinct-L-gram
CEILING — the full bar needs a *spreading* pi (`lgram_spread_condition`); a weak pi pools grams below it, proven
concretely (`lgram_weak_pi_collides`: swap01 collides [0;1;2]/[1;0;2]). Hand cost is L nested lookups/symbol;
the ceiling on how large an L a human can sustain is the next question (§ next). But the structural result is
clean: the L-gram recovers Rimekey4's KP resistance WITHOUT the self-sync sacrifice, along a tunable curve
window(L+1) vs KP(26^L), every point self-synchronizing.

## 28. The hand-computability ceiling on L (make it real)

The L-gram's cost is L nested strip lookups per symbol, growing hand-effort linearly in L. A Monte-Carlo
usability simulation (`usability/sim_lgram.py`, cross-confirmed by `cas/52_lgram_usability.gp` 22/22), reusing
§21's effort model plus one stated assumption (a nested read, holding the running fold, costs ~x1.15 time /
x1.25 error over an independent one), sweeps L=1..5. Decipher cost rises ~4.0 s/symbol per rung: 9.5s at L=2
(the bigram), 13.6s at L=3, 17.6s at L=4. Under a stated hand wall (<=15 s/symbol and <=10% per-symbol error)
the **practical ceiling is L=3** (window 4, KP requirement 26^3=17576) — L=4 is a computer's job. Crucially,
because the L-gram self-synchronizes at every L (the bounded window L+1 is proven), its catastrophic
message-failure rate is flat 0 for every L and length, unlike Rimekey4's compounding-to-1. No cheaper
memorizable rule reaches the same bar: any rule funneling the L-gram through a single residue before one keyed
lookup collapses the KP bar to 26. An honest refinement found here: the nested fold's depth-2 structure caps
its *algebraic* shift diversity at 676 for any L>=2, so the L>2 benefit is raw-crib coverage (26^L) rather
than new key degrees of freedom — making L=3 the L-axis sweet spot for both usability and cryptanalytic
reasons. Deliverables toward adoption: a reference cipher-slide tool (`usability/rimekey_tool.py`, validated
against the Rocq vectors), a break-challenge (`notes/rimekey-challenge.md`), and a live-trial protocol. The
canonical spec (`notes/rimekey-spec.md`) is now two-tier: Rimekey2 non-affine as the minimum-effort default,
escalating to the L=3 L-gram (not the bigram, not Rimekey4) under a known-plaintext threat.

## 29. Correction: nonlinear Rimekey4 unwinds (supersedes §25's "beats 676")

The attack hunt (`rocq/theory/Rimekey4Attack.v`, 0-axiom; `cas/53_rimekey4_attack.gp`; `smt/rk4_swap_recover.py`)
overturns §25's claim that nonlinear (swap) Rimekey4 beats the bigram's 676-crib bar. That claim rested on the
kp=677 *placeholder* ("past 676, no fixed table closes"), which was never a proven lower bound. The truth is
the opposite: the swap update transposes the two strip cells at indices `(s, s+1)` keyed on the **public**
feedback `s = (c_{i-1}+c_{i-2}) mod 26`, NOT the secret read-off `k`. So the entire transposition schedule is
ciphertext-derived — the attacker replays it with no key (`rk4_swap_state_recovery`, `swap_tables_track_dec`),
and each crib reads one entry of the fixed *starting* alphabet at a public index
(`rk4_swap_crib_reads_alph0_entry`). Cribs therefore pool entrywise into the 26-entry starting table exactly as
Rimekey2: the true bar is **kp = 26**, not 677 (`rimekey4_swap_unwinds`, `rimekey4_nl_coincides_rimekey2`).
Three tools agree: Rocq (0-axiom), PARI/GP (coupon-collector mean ~101 letters, ceiling 26), and a Z3
uniqueness search on scaled instances. The correction cascades: the atlas coordinate C_rimekey4_nl kp goes
677 LowerBound -> **26 Exact**; the bigram now DOMINATES the swap rung (`bigram_dominates_rimekey4_nl`, and on
the frontier `bigram_pareto_dominates_rimekey4_nl`); the L-gram's dominance over it widens (17576 vs 26); and
the PRF-gap claim in RimekeyPRF was inverted and corrected (`time_varying_alphabet_does_not_widen_kp_gap`).
**The lesson — and the deeper design principle:** carrying state buys NO known-plaintext resistance when the
state transition is PUBLIC; the transition must depend on a secret, which the swap schedule does not. Both
Rimekey4 families (additive §25, nonlinear here) are honest negatives: self-modification with a public
transition is a strict loss (no KP gain, bounded self-sync sacrificed). The L-gram (§27) is the vindicated
answer — KP resistance 26^L with a *proven bounded* window, because its wider window is read directly from
ciphertext rather than accumulated in public mutable state.

## 30. Operational unicity distance: statistical known-plaintext beats the entrywise wall

The known-plaintext ceilings of §§6,24 — 26 distinct feedbacks for the keyed alphabet, 676 pairs for the
bigram — are ENTRYWISE: they count the distinct probes needed to read the key off cell by cell (a
coupon-collector wall of ~101 letters). A redundancy-exploiting attacker does better
(`rocq/theory/StatisticalKP.v`, 0-axiom; `cas/54_statistical_kp.gp`; `smt/statistical_kp.py`). Because natural
language is redundant, only one key decrypts a long-enough ciphertext to VALID plaintext, so the key becomes
unique once the crib length exceeds Shannon's unicity distance U = H(K)/D. This is proven as a COUNTING
theorem: under a stated source-redundancy bound the number of spurious keys consistent with a length-n
ciphertext is <= 2^(H - nD) (`spurious_bound`), which drops below 1 once n > U (`spurious_count_zero`), so the
key is uniquely determined (`unique_beyond_unicity`). Measured recoveries confirm it — on scaled alphabets
cribs-to-unique-key tracks U = log2(M!)/D (e.g. 7.7 vs 9.7), and the full 26-letter maximum-likelihood
recovery reproduces the whole plaintext in ~48 letters versus the ~101-letter entrywise wall. The operational
KP cost is therefore ~U (~28 letters for the 26! keyed alphabet, from the proven bracket 2^88<=26!<2^89 and
assumed D=3.2), BELOW the entrywise ceiling — recorded in the atlas as an operational annotation alongside the
(unchanged) entrywise Exact coordinates. The design implication is proven (`operational_kp_rises_with_keyspace`):
since U rises with the keyspace, the operative lever against a redundancy-exploiting attacker is a LARGER
keyspace — the L-gram's 26^L — not the entrywise count. Honest scope: D is a SOURCE property, not a cipher
property (same flag as §24's UnicityDistance); the pigeonhole counting crossover is a Rocq theorem, while the
language-model recovery hitting ~U is MEASURED (CAS/Python), explicitly not claimed as a theorem.
