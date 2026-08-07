# Rimekey break-challenge — test the known-plaintext claims empirically

The Rimekey family makes **specific, falsifiable** cryptanalytic claims (THEORY §§10, 25, 27;
`Rimekey2.v`, `RimekeyLgram.v`): a ciphertext-only defeat, a monoalphabetic ~26-crib known-plaintext
wall for Rimekey2, and a `26^L` distinct-`L`-gram raw-crib requirement for the L-gram. This note
publishes concrete ciphertexts with stated variants and crib budgets, inviting cryptanalysis to
**test those claims on paper**. If someone recovers a plaintext with fewer cribs than the claim
allows, that is a finding we want; if the stated budgets are needed, the claims are empirically
supported.

All ciphertexts below were produced by `usability/rimekey_tool.py` (which reproduces the pinned Rocq
vectors exactly), on residues A=0..Z=25, computed on the tabula recta. Each round-trips.

> **How to submit a break.** Recover the plaintext (and, ideally, the key: primer + `pi` strip)
> and state how many known-plaintext letters/cribs you used. Post the recovered plaintext and the
> crib count. A "break" that beats the stated crib budget falsifies the corresponding claim.

---

## Challenge A — Rimekey2, key partly disclosed (the ~26-crib KP wall)

- **Variant:** Rimekey2 (shift `k_i = pi((c_{i-1}+c_{i-2}) mod 26)`), non-affine keyword-mixed `pi`.
- **Disclosed:** primer = `QX`. `pi` is a keyword-mixed alphabet from an **English 2-word phrase**
  (undisclosed which). Alphabet is A..Z, `m=26`.
- **Crib budget:** you may assume the plaintext is English and begins with a common word.
- **Claim under test:** Rimekey2 is monoalphabetic in its feedback, so **~26 known-plaintext letters
  that sweep the feedback range recover `pi` entrywise** (`Rimekey2` / THEORY §10). With the primer
  disclosed and one cribbed word you should be able to bootstrap the sweep. A break needing far more
  than ~26 crib letters, or no break at all, would contradict the wall.

```
CHAL-A  (Rimekey2, primer QX, pi = keyword-mixed, 58 letters)
JENSTMERBPFDCGFKPOVRJPBQHKDQQQCIBRPRKQOEXONBMXQOZALXGGLWPZ
```

---

## Challenge B — L-gram L=3, key partly disclosed (the raw-trigram requirement)

- **Variant:** L-gram, **L = 3** (`k_i = pi(c_{i-1} + pi(c_{i-2} + pi(c_{i-3})))`), keyword-mixed `pi`.
- **Disclosed:** primer = `ZK`; lookback **L = 3** (window 4, self-syncing). `pi` undisclosed.
- **Crib budget:** English plaintext; assume one probable word (a place/time reference) appears.
- **Claim under test:** the L-gram's shift depends on the **whole ciphertext trigram**, so a naive
  entrywise cribber must observe up to **`26³ = 17576` distinct raw trigrams** before it can predict
  an arbitrary shift (`RimekeyLgram.lgram_kp_ceiling`). In a 72-letter message only ~69 trigrams
  occur, almost all distinct — so entrywise recovery should be **impossible from this message alone**.
  *However* (the honest refinement, `notes/rimekey-lgram-usability.md` Part 2): the depth-2 fold
  collapses the shift to `(c_{i-1}, innerfold)` — at most **676** algebraic behaviors — so a clever
  attacker exploiting the fold structure has a smaller effective target. **This challenge tests which
  bound bites in practice.** A recovery from ≪ 676 well-chosen cribs would be a real result.

```
CHAL-B  (L-gram L=3, primer ZK, pi = keyword-mixed, 72 letters)
LOPFNQLAABSAQUIVSUHVWMNJFWTMDXVANADSDOQRPAQBUMXFJPENWFTCCHQWDVIUSVBHZECD
```

---

## Challenge C — L-gram L=3, full key secret (the operational case)

- **Variant:** L-gram, **L = 3**, keyword-mixed `pi`. **Primer AND `pi` both secret.**
- **Disclosed:** only that it is an L-gram at L=3 on `m=26`, English plaintext.
- **Crib budget:** probable-word / ciphertext-only. This is the intended operational threat model:
  a human adversary without the key and without long known-plaintext.
- **Claim under test:** with no key material disclosed and a single 114-letter ciphertext, the L-gram
  should resist recovery — the ciphertext-only defeat (inherited from Rimekey2) plus the raw-trigram
  requirement should leave the message secure against paper cryptanalysis. A ciphertext-only or
  short-crib break here would be the strongest possible result against the family.

```
CHAL-C  (L-gram L=3, primer + pi secret, 114 letters)
DQSAIRFKOFILIBMLKCPXQTNRLGJEJCAPXDDNFBKORFRQXKUMATWFIUJTUPCNJFDMFPWVDLQONLVWESYKUEXYEHFFHCVZUVQNOLKZXRMQQIXUAGSXHU
```

---

## What a result means

| Outcome | Interpretation |
|---|---|
| A broken with ~26 crib letters | **Confirms** the Rimekey2 monoalphabetic wall (expected). |
| A broken with ≪ 26 cribs | Contradicts the wall — a finding; report the method. |
| B/C broken exploiting the `(c₁, innerfold)` fold to ~676 or fewer cribs | **Confirms** the honest structural-cap refinement (the fold's depth-2 collapse) — a valuable empirical check that the L>2 KP gain is raw-coverage, not algebraic. |
| B/C unbroken from the single message | Consistent with the raw-`26^L` requirement biting for a lone message. |
| C broken ciphertext-only | Would contradict the inherited ciphertext-only defeat — the strongest result; report immediately. |

These challenges are **hand-cipher-scale**, not computer-strength claims: the whole point of Rimekey
is the best cipher a person can run unaided. A computer with enough known plaintext defeats every
variant (the honest ceiling, `rimekey-spec.md` §6). The challenge tests the **human-adversary,
short-crib** regime the cipher is actually for.

*(Generation is reproducible: `usability/rimekey_tool.py` with the stated variant/primer and a
keyword-mixed `pi`; solutions can be checked by re-enciphering the recovered plaintext.)*
