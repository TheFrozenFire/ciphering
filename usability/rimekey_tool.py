#!/usr/bin/env python3
"""Rimekey reference cipher tool + validator (task #15 "make it real").

================================================================================
WHAT THIS IS
================================================================================
A hand-checkable REFERENCE IMPLEMENTATION of the recommended Rimekey variants,
plus a cipher-slide / strip DESIGN and a VALIDATOR that reproduces the pinned
Rocq test vectors. It is the "checking tool" a paper operator uses to confirm a
hand run, and the machine cross-check that this Python matches the machine-checked
Rocq definitions (CLAUDE.md #1: cross-confirm with a tool that fails differently).

It implements, on residues A=0..Z=25, all computed EXACTLY as on the tabula recta
(no idealized real arithmetic — CLAUDE.md #3):

  * v1        : k_i = (c_{i-1} + c_{i-2}) mod 26                      (2 sq lookups)
  * Rimekey2  : k_i = pi((c_{i-1} + c_{i-2}) mod 26)                  (2 sq + 1 strip)
  * bigram    : k_i = pi((c_{i-1} + pi(c_{i-2})) mod 26)   [= L-gram L=2]
  * L-gram    : k_i = pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L}) ...)))
                (L nested strip lookups over the last L ciphertext letters)

Enciphering ADDS the shift on the square (mshift); deciphering SUBTRACTS
(munshift). The shift depends only on CIPHERTEXT, so both directions regenerate
the identical keystream — this is why the L-gram self-synchronizes (a slip scrolls
out of the length-L window after L+1 positions).

================================================================================
THE ROCQ VECTORS IT VALIDATES AGAINST (ground truth)
================================================================================
  HandCipher : v1, primer DO=[3;14], HELLO -> K,S,N,Q,R,D,I,C,V,A
               = [10;18;13;16;17;3;8;2;21;0]
  RimekeyLgram : L=3, pi_swap01, primer [3;14], HELLO msg
               -> lgram_ct3 = [10;18;13;0;19;2;10;22;19;2]
  Rimekey2 : msg_cex=[0;0;5;7;9], pi_swap01, primer [0;0] -> A,A,G,N,C = [0;0;6;13;2]
  RimekeyLgram : L=2 L-gram (tbl_pipi combiner) == bigram on the HELLO msg.
Run this file with `uv run usability/rimekey_tool.py` — it prints the vectors,
runs round-trips, and asserts every one matches. Nonzero exit on any mismatch.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable

M = 26


# =============================================================================
# The tabula-recta group ops (residues), EXACTLY as the Rocq CipherTheory core.
# =============================================================================
def mshift(k: int, x: int) -> int:
    """Encipher cell: (x + k) mod 26 — add on the square."""
    return (x + k) % M


def munshift(k: int, c: int) -> int:
    """Decipher cell: (c - k) mod 26 — subtract on the square."""
    return (c - k) % M


# =============================================================================
# Keyed alphabets (pi strips)
# =============================================================================
def pi_swap01(x: int) -> int:
    """Minimal keyed alphabet used by the Rocq vectors: swap A<->B, fix the rest.
    Matches Rimekey2.pi_swap01 exactly."""
    xm = x % M
    if xm == 0:
        return 1
    if xm == 1:
        return 0
    return xm


def pi_identity(x: int) -> int:
    return x % M


def keyword_alphabet(phrase: str) -> list[int]:
    """Build a keyword-mixed keyed alphabet (the recommended non-affine pi) as a
    26-entry table: index A..Z on top, this permutation underneath. Drops repeats
    from the phrase, then appends the unused letters in order. Matches the field
    card BUILD pi recipe (rimekey-spec.md sec 3)."""
    seen: list[int] = []
    for ch in phrase.upper():
        if "A" <= ch <= "Z":
            v = ord(ch) - ord("A")
            if v not in seen:
                seen.append(v)
    for v in range(M):
        if v not in seen:
            seen.append(v)
    assert len(seen) == M and sorted(seen) == list(range(M))
    return seen  # seen[i] = pi(i)


def pi_from_table(table: list[int]) -> Callable[[int], int]:
    return lambda x: table[x % M]


# =============================================================================
# v1 (unkeyed feedback) — the sum of the last two ciphertext letters.
# =============================================================================
def v1_run(primer: list[int], data: list[int], encipher: bool) -> list[int]:
    out: list[int] = []
    c2 = c1 = 0  # prev2, prev1 (most recent = c1)
    for i, sym in enumerate(data):
        if i < len(primer):
            k = primer[i]
        else:
            k = (c1 + c2) % M
        res = mshift(k, sym) if encipher else munshift(k, sym)
        out.append(res)
        c = res if encipher else sym  # feedback is ALWAYS ciphertext
        c2, c1 = c1, c
    return out


# =============================================================================
# bigram / rimekey3 (tbl combiner on the two previous ciphertext letters).
# =============================================================================
def tbl_pipi(pi: Callable[[int], int], x: int, y: int) -> int:
    """The memorable bigram combiner: pi((x + pi(y)) mod 26). x=prev1, y=prev2.
    Matches RimekeyNL.tbl_pipi with pi=pi_swap01."""
    return pi((x + pi(y)) % M)


def bigram_run(pi: Callable[[int], int], primer: list[int],
               data: list[int], encipher: bool) -> list[int]:
    out: list[int] = []
    prev2 = prev1 = 0
    for i, sym in enumerate(data):
        if i < len(primer):
            k = primer[i]
        else:
            k = tbl_pipi(pi, prev1, prev2)
        res = mshift(k, sym) if encipher else munshift(k, sym)
        out.append(res)
        c = res if encipher else sym
        prev2, prev1 = prev1, c
    return out


# =============================================================================
# The L-gram: k_i = nested_fold(pi, window), window = last L ciphertext letters
#             (most-recent FIRST). Matches RimekeyLgram exactly.
# =============================================================================
def nested_fold(pi: Callable[[int], int], window: list[int]) -> int:
    """Fold window (most-recent first) through L nested pi lookups, seed 0 innermost:
        nested_fold([])        = 0
        nested_fold(w :: ws')  = pi((w + nested_fold(ws')) mod 26)
    So for window=[c_{i-1}; c_{i-2}; ...; c_{i-L}] this is
        pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L})...)))."""
    acc = 0
    for w in reversed(window):  # innermost (oldest) first
        acc = pi((w + acc) % M)
    return acc


def push_window(L: int, c: int, window: list[int]) -> list[int]:
    """Prepend the new ciphertext letter, truncate to length L (keep newest L)."""
    return ([c] + window)[:L]


def lgram_run(L: int, pi: Callable[[int], int], primer: list[int],
              data: list[int], encipher: bool) -> list[int]:
    out: list[int] = []
    window: list[int] = []
    for i, sym in enumerate(data):
        if i < len(primer):
            k = primer[i]
        else:
            k = nested_fold(pi, window)
        res = mshift(k, sym) if encipher else munshift(k, sym)
        out.append(res)
        c = res if encipher else sym
        window = push_window(L, c, window)
    return out


def lgram_enc(L, pi, primer, msg):
    return lgram_run(L, pi, primer, msg, encipher=True)


def lgram_dec(L, pi, primer, ct):
    return lgram_run(L, pi, primer, ct, encipher=False)


# =============================================================================
# Text <-> residue helpers (A=0..Z=25).
# =============================================================================
def to_res(s: str) -> list[int]:
    return [ord(c) - ord("A") for c in s.upper() if "A" <= c.upper() <= "Z"]


def to_txt(rs: list[int]) -> str:
    return "".join(chr(r % M + ord("A")) for r in rs)


# =============================================================================
# The cipher-slide / strip DESIGN (reference layout the tool checks against).
# =============================================================================
STRIP_DESIGN = r"""
REFERENCE CIPHER-SLIDE / STRIP DESIGN (for hand use)
====================================================
Two physical pieces, both on card stock:

  (1) TABULA RECTA card (26x26). Row p, column k reads (p+k) mod 26. Row 0 is the
      plain alphabet A..Z; each row below is shifted one further. Used for BOTH the
      ciphertext-sum lookup and the (en/de)cipher cell — it is the Cayley table of
      Z/26 (HandCipher.tabula_is_mshift).

  (2) KEYED-ALPHABET STRIP pi (two rows), taped above the square:
          index :  A B C D E F G H I J K L M N O P Q R S T U V W X Y Z   (0..25)
          pi    :  [ your keyword-mixed permutation of A..Z ]
      Reading pi(s): find s on the top row, read the letter beneath.

For the L-GRAM you use the SAME single strip pi, applied L times (nested):
      innermost: read pi(c_{i-L})
      then     : read pi( c_{i-L+1} + previous-read )   (sum on the square, then strip)
      ...       repeat, working OUTWARD to c_{i-1}
      the last read IS the shift k_i.
No second strip, no mutable state — the L-gram costs L strip reads + (L-1) square
sums to form the shift, then the (en/de)cipher cell. Contrast Rimekey4, which needs
a SEPARATE state strip you ADVANCE each letter (and never resyncs).

MASK aid (optional): a small L-window card with L slots, slid along the ciphertext,
that shows exactly the L letters c_{i-1}..c_{i-L} feeding the current shift — the
same window the self-sync proof tracks (firstn L (rev ...)).
""".strip()


# =============================================================================
# VALIDATION against the pinned Rocq vectors.
# =============================================================================
def validate() -> tuple[list[str], int]:
    msgs: list[str] = []
    fails = 0

    def check(cond: bool, label: str):
        nonlocal fails
        if cond:
            msgs.append(f"  ok  {label}")
        else:
            fails += 1
            msgs.append(f" FAIL {label}")

    # --- HandCipher v1 vector: HELLO, primer DO -> K,S,N,Q,R,D,I,C,V,A ------
    primer_DO = to_res("DO")               # [3, 14]
    hello = to_res("HELLOWORLD")           # [7,4,11,11,14,22,14,17,11,3]
    ct_v1 = v1_run(primer_DO, hello, encipher=True)
    check(ct_v1 == [10, 18, 13, 16, 17, 3, 8, 2, 21, 0],
          f"v1 HELLO/DO -> {to_txt(ct_v1)} == KSNQRDICVA (HandCipher.ct_HELLO)")
    check(v1_run(primer_DO, ct_v1, encipher=False) == hello,
          "v1 round-trips HELLO (HandCipher.rimekey_test_vector_roundtrip)")

    # --- RimekeyLgram L=3 vector: pi_swap01, primer [3;14], HELLO msg -------
    ct_l3 = lgram_enc(3, pi_swap01, primer_DO, hello)
    check(ct_l3 == [10, 18, 13, 0, 19, 2, 10, 22, 19, 2],
          f"L-gram L=3 swap/DO -> {ct_l3} == RimekeyLgram.lgram_ct3")
    check(lgram_dec(3, pi_swap01, primer_DO, ct_l3) == hello,
          "L-gram L=3 round-trips HELLO (rimekey_lgram_L3_roundtrip)")

    # --- L=2 L-gram == bigram (tbl_pipi) on the HELLO msg -------------------
    ct_l2 = lgram_enc(2, pi_swap01, primer_DO, hello)
    ct_bg = bigram_run(pi_swap01, primer_DO, hello, encipher=True)
    check(ct_l2 == ct_bg,
          f"L=2 L-gram == bigram(tbl_pipi): {ct_l2} (rimekey_lgram_L2_is_bigram)")

    # --- Rimekey2 msg_cex vector: pi_swap01, primer [0;0] -> A,A,G,N,C ------
    # Rimekey2 shift is pi((c_{i-1}+c_{i-2}) mod 26). That is the L-gram with the
    # SUM combiner, NOT tbl_pipi. Implement it directly as the spec states.
    def rimekey2_run(pi, primer, data, encipher):
        out = []
        c2 = c1 = 0
        for i, sym in enumerate(data):
            k = primer[i] if i < len(primer) else pi((c1 + c2) % M)
            res = mshift(k, sym) if encipher else munshift(k, sym)
            out.append(res)
            c = res if encipher else sym
            c2, c1 = c1, c
        return out

    msg_cex = [0, 0, 5, 7, 9]
    ct_r2 = rimekey2_run(pi_swap01, [0, 0], msg_cex, encipher=True)
    check(ct_r2 == [0, 0, 6, 13, 2],
          f"Rimekey2 msg_cex swap/[0,0] -> {to_txt(ct_r2)} == AAGNC (Rimekey2.msg_cex)")
    check(rimekey2_run(pi_swap01, [0, 0], ct_r2, encipher=False) == msg_cex,
          "Rimekey2 round-trips msg_cex (rimekey2_roundtrip)")

    # --- bounded self-sync L+1: corrupt one ct letter, count corrupted decrypts.
    # For L=3 the window is L+1=4 wide: a slip at j garbles {j..j+3}, resyncs at j+4.
    for L in (1, 2, 3):
        # long enough ct so the tail can resync
        m = to_res("THEQUICKBROWNFOXJUMPSOVERTHELAZYDOG")
        pi = pi_from_table(keyword_alphabet("RIMEKEY CIPHER"))
        ct = lgram_enc(L, pi, primer_DO, m)
        j = 8
        ctc = list(ct)
        ctc[j] = (ctc[j] + 7) % M          # single-letter corruption at j
        d0 = lgram_dec(L, pi, primer_DO, ct)
        d1 = lgram_dec(L, pi, primer_DO, ctc)
        corrupted = [i for i in range(len(d0)) if d0[i] != d1[i]]
        # prefix untouched, resync at >= j+L+1, window subset of {j..j+L}
        ok_prefix = all(i >= j for i in corrupted)
        ok_resync = all(i < j + L + 1 for i in corrupted)
        ok_subset = set(corrupted).issubset(set(range(j, j + L + 1)))
        check(ok_prefix and ok_resync and ok_subset,
              f"L={L}: single slip confined to {{{j}..{j+L}}} (width L+1={L+1}), resyncs "
              f"(corrupted={corrupted})")

    return msgs, fails


def demo():
    """Encipher/decipher demo with the recommended keyword-mixed pi at L=3."""
    pi_tbl = keyword_alphabet("RIMEKEY CIPHER")
    pi = pi_from_table(pi_tbl)
    primer = to_res("DO")
    pt = "ATTACKATDAWN"
    m = to_res(pt)
    print(f"DEMO (L-gram L=3, pi=keyword('RIMEKEY CIPHER'), primer DO)")
    print(f"  pi table (index A..Z): {to_txt(pi_tbl)}")
    print(f"  plaintext : {pt}  = {m}")
    for L in (2, 3):
        ct = lgram_enc(L, pi, primer, m)
        back = lgram_dec(L, pi, primer, ct)
        print(f"  L={L}: ciphertext {to_txt(ct)}  round-trip {'OK' if back == m else 'FAIL'}")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--design", action="store_true", help="print the strip/slide design")
    ap.add_argument("--demo", action="store_true", help="print an encipher/decipher demo")
    ap.add_argument("cmd", nargs="?", choices=["enc", "dec"], help="encipher/decipher stdin")
    ap.add_argument("--variant", default="lgram", choices=["v1", "rimekey2", "bigram", "lgram"])
    ap.add_argument("-L", type=int, default=3)
    ap.add_argument("--pi", default="RIMEKEY CIPHER", help="keyword for keyed alphabet")
    ap.add_argument("--primer", default="DO")
    ap.add_argument("--text", default="", help="text to (en/de)cipher (else just validate)")
    args = ap.parse_args()

    if args.design:
        print(STRIP_DESIGN)
        print()

    print("=" * 72)
    print("VALIDATION against pinned Rocq vectors")
    print("=" * 72)
    msgs, fails = validate()
    for line in msgs:
        print(line)
    print(f"\nvalidation: {sum(1 for m in msgs if m.startswith('  ok'))} ok, {fails} fail")

    if args.demo:
        print()
        demo()

    if args.text:
        pi = pi_from_table(keyword_alphabet(args.pi))
        primer = to_res(args.primer)
        data = to_res(args.text)
        enc = args.cmd != "dec"
        if args.variant == "v1":
            out = v1_run(primer, data, enc)
        elif args.variant == "rimekey2":
            def r2(pi, primer, data, enc):
                o = []; c2 = c1 = 0
                for i, s in enumerate(data):
                    k = primer[i] if i < len(primer) else pi((c1 + c2) % M)
                    r = mshift(k, s) if enc else munshift(k, s)
                    o.append(r); c = r if enc else s; c2, c1 = c1, c
                return o
            out = r2(pi, primer, data, enc)
        elif args.variant == "bigram":
            out = bigram_run(pi, primer, data, enc)
        else:
            out = lgram_run(args.L, pi, primer, data, enc)
        print(f"\n{args.variant} {'ENC' if enc else 'DEC'}: {to_txt(out)}")

    if fails:
        raise SystemExit("TOOL VALIDATION FAILED")


if __name__ == "__main__":
    main()
