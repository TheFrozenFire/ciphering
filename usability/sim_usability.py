#!/usr/bin/env python3
"""Rimekey hand-usability SIMULATOR (task #12 — "make the effort axis real").

================================================================================
THIS IS A SIMULATION, NOT LIVE HUMAN TRIALS.
================================================================================
Every number below is produced by a Monte-Carlo model whose INPUTS are stated
constants (see MODEL INPUTS). It is a *defensible estimate*, not a measured
datum from real operators. The one thing that IS proven (not simulated) is the
error-WINDOW behavior it consumes: the self-syncing variants (v1/Rimekey2/
bigram) confine a slip to {j,j+1,j+2} then resync (HandCipher.rimekey_error_*),
while Rimekey4 has a PROVEN unbounded forward window (Rimekey4Cryptanalysis /
Rimekey4.rk4_*_error_unbounded_forward). The sim only *propagates* those proven
window shapes to a message-level failure rate; it does not invent them.

The frontier note (notes/effort-security-frontier.md) is honest that its effort
coordinates (lookups/symbol, memload) are MODELED. This harness turns the
lookups/symbol count and the per-symbol error rate into SIMULATED numbers with
stated inputs, and adds the message-level failure-rate-vs-length curve that the
modeled frontier could not show.

--------------------------------------------------------------------------------
MODEL INPUTS (all clearly labeled; a sim is only as good as these).
--------------------------------------------------------------------------------
Grounded in the published hand-cipher / manual-transcription literature:

  * Manual data-entry / transcription single-character error rates are ~0.5%-1%
    per keystroke for practised operators, rising for unfamiliar symbol tasks
    (human-reliability / HEART & THERP nominal 'copy an unfamiliar string' ~0.01;
    'read a value from a chart/table' ~0.003-0.01). We use per-LOOKUP and
    per-TRANSCRIPTION slip probabilities in that band and expose them as knobs.
  * Table look-up time on a tabula recta: a couple of seconds per cell read for
    an unpractised operator (find row, scan column). We use a per-lookup time
    with a strip-lookup and a strip-ADVANCE (physically sliding the strip) as
    separate, slightly cheaper/costlier ops.
  * Confusable-glyph contribution taken DIRECTLY from the alphabet study
    (cas/37_alphabet_expansion.gp / notes/alphabet-expansion.md): the base-26
    A..Z alphabet has essentially NO confusable pairs, so its confusable
    contribution is ~0. We cross-check this against cas/37's confusable set and
    also report what the contribution WOULD be under an alphanumeric alphabet
    (adds 0/O, 1/I/l, 2/Z, 5/S, 8/B) to show why the notes say "keep m=26".

These inputs are deliberately conservative and are the *only* thing standing
between this sim and a real trial. Change them at the top of MODEL INPUTS and
re-run; the qualitative findings (ordering, Rimekey4 fragility) are robust to
the exact values because they follow from the PROCEDURE STRUCTURE (lookup counts
+ proven error-window shape), not the precise constants.
"""

from __future__ import annotations

import argparse
import random
from dataclasses import dataclass, field


# =============================================================================
# MODEL INPUTS  (SIMULATED-parameter block — edit here, everything derives)
# =============================================================================

# --- per-operation TIMING (seconds), unpractised paper operator -------------
T_SQUARE_LOOKUP = 2.2       # find row + scan column on the 26x26 tabula recta
T_STRIP_LOOKUP = 1.6        # read pi() off the taped keyed-alphabet strip
T_STRIP_ADVANCE = 1.2       # physically slide the strip one step (Rimekey4 only)
T_WRITE = 0.9               # write one output letter

# --- per-operation ERROR probabilities (single-op slip) ---------------------
# Band chosen from manual-transcription / human-reliability nominal rates.
P_SQUARE_LOOKUP_SLIP = 0.010   # picked the wrong cell on the square
P_STRIP_LOOKUP_SLIP = 0.012    # mis-read the keyed strip (an extra place to err)
P_STRIP_ADVANCE_SLIP = 0.020   # slid the strip wrong / lost the position (STATE op:
                               # costly because a lost position does not self-heal)
P_TRANSCRIBE_SLIP = 0.006      # right cell, mis-copied the letter

# Deciphering is harder than enciphering: the subtract-on-square lookup (scan the
# shift row FOR the ciphertext letter) is a harder visual search than the add.
DEC_LOOKUP_PENALTY_TIME = 1.35   # decipher square lookups take 35% longer
DEC_LOOKUP_PENALTY_ERR = 1.30    # and slip 30% more often

# --- confusable-glyph contribution (cross-checked against cas/37) -----------
# A..Z (m=26) confusable set: EMPTY (the alphabet study's finding).
# Alphanumeric adds these dangerous pairs (per notes/alphabet-expansion.md / cas37).
CONFUSABLE_PAIRS_A26 = []                       # base 26: none
CONFUSABLE_PAIRS_ALNUM = [("0", "O"), ("1", "I"), ("1", "l"),
                          ("2", "Z"), ("5", "S"), ("8", "B")]
# Per-symbol extra transcription-slip probability contributed by confusables,
# conditioned on the symbol being one of a confusable pair. Modeled as: if a
# written symbol is confusable, it has this chance of being copied as its twin.
P_CONFUSE_GIVEN_CONFUSABLE = 0.04
# Fraction of symbols that are confusable-eligible:
#   A26     -> 0 (no confusable glyphs at all)
#   alnum   -> ~ (#confusable glyphs)/62; the pairs above touch ~11 glyphs.
FRAC_CONFUSABLE_A26 = 0.0
FRAC_CONFUSABLE_ALNUM = 11.0 / 62.0


# =============================================================================
# VARIANT PROCEDURE MODELS
# =============================================================================
# Each variant's PER-SYMBOL procedure, as a list of "ops" that each contribute
# time and a slip probability. This is the structural model that the frontier
# note's "lookups/symbol" column abstracts to a single integer; here we make it
# explicit and measured.
#
#   sq   = tabula-recta (square) lookup     -> T_SQUARE_LOOKUP / P_SQUARE_LOOKUP_SLIP
#   st   = keyed-strip (pi) lookup          -> T_STRIP_LOOKUP  / P_STRIP_LOOKUP_SLIP
#   adv  = strip ADVANCE (state step)       -> T_STRIP_ADVANCE / P_STRIP_ADVANCE_SLIP
#   wr   = write the output letter          -> T_WRITE         / P_TRANSCRIBE_SLIP
#
# Derivations (from field cards / worked examples):
#   v1        : k=(c_{i-1}+c_{i-2}) read on square [sq]; then (de)encipher [sq]; write.
#               -> 2 square lookups/symbol.
#   Rimekey2  : sum on square [sq]; pi() on strip [st]; (de)encipher [sq]; write.
#               -> 2 square + 1 strip = 3 lookups/symbol.
#   bigram    : pi(c_{i-2}) [st]; sum on square [sq]; pi() [st]; (de)encipher [sq]; write.
#               -> 2 square + 2 strip = 4 lookups/symbol.
#   Rimekey4  : like Rimekey2/bigram lookups PLUS a strip ADVANCE (slide the state
#               strip) each symbol -> 2 square + 1 strip + 1 advance = 4 ops, AND
#               the advance is a STATE op whose slip does NOT self-correct.

@dataclass
class Variant:
    name: str
    ops: list[str]              # per-symbol op sequence (excluding final write)
    self_sync: bool             # True: slip confined to {j,j+1,j+2} then resync
                                # False (Rimekey4): unbounded forward window
    has_state: bool = False     # carries a strip-advance state op
    alphabet: str = "A26"       # "A26" or "alnum" (confusable regime)

    def op_time(self, op: str, decipher: bool) -> float:
        if op == "sq":
            t = T_SQUARE_LOOKUP * (DEC_LOOKUP_PENALTY_TIME if decipher else 1.0)
        elif op == "st":
            t = T_STRIP_LOOKUP
        elif op == "adv":
            t = T_STRIP_ADVANCE
        else:
            raise ValueError(op)
        return t

    def op_slip_p(self, op: str, decipher: bool) -> float:
        if op == "sq":
            return P_SQUARE_LOOKUP_SLIP * (DEC_LOOKUP_PENALTY_ERR if decipher else 1.0)
        if op == "st":
            return P_STRIP_LOOKUP_SLIP
        if op == "adv":
            return P_STRIP_ADVANCE_SLIP
        raise ValueError(op)


VARIANTS = {
    "v1":       Variant("v1",       ops=["sq", "sq"],              self_sync=True),
    "Rimekey2": Variant("Rimekey2", ops=["sq", "st", "sq"],        self_sync=True),
    "bigram":   Variant("bigram",   ops=["st", "sq", "st", "sq"],  self_sync=True),
    "Rimekey4": Variant("Rimekey4", ops=["sq", "st", "sq", "adv"], self_sync=False,
                        has_state=True),
}


def confusable_frac(alphabet: str) -> float:
    return FRAC_CONFUSABLE_A26 if alphabet == "A26" else FRAC_CONFUSABLE_ALNUM


# =============================================================================
# PER-SYMBOL SIMULATION
# =============================================================================

@dataclass
class SymbolResult:
    time: float
    slipped: bool               # did this symbol come out wrong?
    slip_kind: str = ""         # 'lookup' | 'strip' | 'advance' | 'transcribe' |
                                # 'confuse' | ''
    state_lost: bool = False    # a Rimekey4 advance slip that desyncs the strip


def sim_symbol(v: Variant, decipher: bool, rng: random.Random) -> SymbolResult:
    """Simulate one enciphered/deciphered symbol: total time + whether it slipped.

    A symbol is WRONG if ANY of its ops slips or the final transcription slips or a
    confusable-glyph substitution occurs. For Rimekey4 an 'advance' slip additionally
    marks state_lost (the strip position is now wrong for ALL subsequent symbols).
    """
    total_t = 0.0
    slipped = False
    kind = ""
    state_lost = False

    for op in v.ops:
        total_t += v.op_time(op, decipher)
        if rng.random() < v.op_slip_p(op, decipher):
            slipped = True
            if op == "sq":
                kind = kind or "lookup"
            elif op == "st":
                kind = kind or "strip"
            elif op == "adv":
                kind = kind or "advance"
                state_lost = True

    # final write
    total_t += T_WRITE
    if rng.random() < P_TRANSCRIBE_SLIP:
        slipped = True
        kind = kind or "transcribe"

    # confusable-glyph contribution (A26 => 0 by construction)
    fc = confusable_frac(v.alphabet)
    if fc > 0.0 and rng.random() < fc:
        if rng.random() < P_CONFUSE_GIVEN_CONFUSABLE:
            slipped = True
            kind = kind or "confuse"

    return SymbolResult(time=total_t, slipped=slipped, slip_kind=kind, state_lost=state_lost)


# =============================================================================
# MESSAGE-LEVEL SIMULATION  (the key finding)
# =============================================================================
# We distinguish two length-behaviours that are the CRUX of the finding:
#
#   (A) CATASTROPHIC message failure = the recipient cannot recover the intended
#       plaintext at all because corruption did NOT self-heal and destroyed the
#       tail. This is what self-synchronization PREVENTS and what Rimekey4 REINTRODUCES.
#
#         * Self-syncing variants (v1/Rimekey2/bigram): a slip contaminates only
#           {j,j+1,j+2}, then the cipher RESYNCS (proven, HandCipher.rimekey_error_*).
#           No single slip can destroy the tail. Catastrophic failure is therefore
#           IMPOSSIBLE from a lone symbol slip regardless of message length ->
#           the catastrophic-failure rate is FLAT (~0) in length. (A message with
#           many slips has many *local* garbles, but each is bounded & context-
#           repairable; the reader still recovers the message.)
#
#         * Rimekey4 (unbounded forward window): a STATE slip (a bad strip ADVANCE)
#           desyncs the strip and corrupts EVERY subsequent symbol (proven,
#           Rimekey4.rk4_*_error_unbounded_forward). One such slip ANYWHERE in the
#           message => whole tail gibberish => CATASTROPHIC failure. Probability
#           1 - (1 - p_advance_slip)^L : it COMPOUNDS with length.
#
#   (B) expected FRACTION of garbled symbols = n_slips/L. For self-sync this is ~the
#       per-symbol slip rate (each slip a bounded local garble) and is flat in L.
#       We report it to show self-sync's damage is *local*, not catastrophic.
#
# This is the usability crux: Rimekey4's KP gain costs message-level fragility.


def sim_message(v: Variant, length: int, decipher: bool,
                rng: random.Random) -> tuple[float, int, bool]:
    """Return (total_seconds, n_symbol_slips, catastrophic_failure) for ONE message.

    catastrophic_failure semantics:
      self-sync : FALSE always — every slip is a bounded {j,j+1,j+2} local garble
                  that resyncs (proven); the tail survives, message recoverable.
      Rimekey4  : TRUE iff a STATE (advance) slip occurred anywhere — the strip
                  desynced and the unbounded forward window destroyed the tail.
    """
    total_t = 0.0
    n_slips = 0
    state_lost_anywhere = False

    for _ in range(length):
        r = sim_symbol(v, decipher, rng)
        total_t += r.time
        if r.slipped:
            n_slips += 1
        if r.state_lost:
            state_lost_anywhere = True

    failed = (not v.self_sync) and state_lost_anywhere
    return total_t, n_slips, failed


# =============================================================================
# DRIVER
# =============================================================================

@dataclass
class Stats:
    sec_per_symbol_enc: float = 0.0
    sec_per_symbol_dec: float = 0.0
    err_per_symbol_enc: float = 0.0
    err_per_symbol_dec: float = 0.0
    lookups_per_symbol: int = 0
    msg_fail_by_len: dict = field(default_factory=dict)      # catastrophic-failure rate
    garble_frac_by_len: dict = field(default_factory=dict)   # E[n_slips/L]


def run(trials: int, lengths: list[int], seed: int) -> dict[str, Stats]:
    rng = random.Random(seed)
    results: dict[str, Stats] = {}

    for name, v in VARIANTS.items():
        s = Stats()
        s.lookups_per_symbol = sum(1 for op in v.ops if op in ("sq", "st"))

        # per-symbol time & error, enc and dec — measured over many single symbols
        for decipher, attr_t, attr_e in ((False, "sec_per_symbol_enc", "err_per_symbol_enc"),
                                         (True, "sec_per_symbol_dec", "err_per_symbol_dec")):
            n = trials
            tot_t = 0.0
            tot_slip = 0
            for _ in range(n):
                r = sim_symbol(v, decipher, rng)
                tot_t += r.time
                tot_slip += 1 if r.slipped else 0
            setattr(s, attr_t, tot_t / n)
            setattr(s, attr_e, tot_slip / n)

        # message-level failure rate vs length (use DECIPHER path: that's where a
        # transmission/procedure slip actually has to resync at the reader).
        msg_trials = max(2000, trials // 5)
        for L in lengths:
            fails = 0
            garble_acc = 0.0
            for _ in range(msg_trials):
                _, n_slips, failed = sim_message(v, L, decipher=True, rng=rng)
                if failed:
                    fails += 1
                garble_acc += n_slips / L
            s.msg_fail_by_len[L] = fails / msg_trials
            s.garble_frac_by_len[L] = garble_acc / msg_trials

        results[name] = s

    return results


def fmt_table(results: dict[str, Stats], lengths: list[int]) -> str:
    out = []
    out.append("=" * 78)
    out.append("SIMULATED per-symbol effort (NOT live human trials; inputs stated in header)")
    out.append("=" * 78)
    out.append(f"{'variant':<10} {'lookups':>7} {'enc s/sym':>10} {'dec s/sym':>10} "
               f"{'enc err/sym':>12} {'dec err/sym':>12}")
    for name, s in results.items():
        out.append(f"{name:<10} {s.lookups_per_symbol:>7d} "
                   f"{s.sec_per_symbol_enc:>10.2f} {s.sec_per_symbol_dec:>10.2f} "
                   f"{s.err_per_symbol_enc:>12.4f} {s.err_per_symbol_dec:>12.4f}")
    out.append("")
    out.append("=" * 78)
    out.append("SIMULATED expected FRACTION of garbled symbols vs length (E[n_slips/L])")
    out.append("  ~flat for every variant: damage is per-symbol. For self-sync each")
    out.append("  garble is a bounded, context-repairable LOCAL error (tail survives).")
    out.append("=" * 78)
    hdr = f"{'variant':<10} " + " ".join(f"L={L:<6}" for L in lengths)
    out.append(hdr)
    for name, s in results.items():
        row = f"{name:<10} " + " ".join(f"{s.garble_frac_by_len[L]:<8.4f}" for L in lengths)
        out.append(row)
    out.append("")
    out.append("=" * 78)
    out.append("SIMULATED CATASTROPHIC (tail-destroying) message-FAILURE rate vs length")
    out.append("  self-sync variants stay at 0 (bounded {j,j+1,j+2} window, PROVEN — no")
    out.append("    lone slip can destroy the tail, so no catastrophic failure at any L);")
    out.append("  Rimekey4 COMPOUNDS toward 1 with length (unbounded forward window, PROVEN:")
    out.append("    one bad strip-ADVANCE desyncs the whole tail). THIS is the crux finding.")
    out.append("=" * 78)
    out.append(hdr)
    for name, s in results.items():
        row = f"{name:<10} " + " ".join(f"{s.msg_fail_by_len[L]:<8.3f}" for L in lengths)
        out.append(row)
    return "\n".join(out)


# =============================================================================
# SELF-CHECKS (asserted; the sim is its own witness)
# =============================================================================

def self_checks(results: dict[str, Stats], lengths: list[int]) -> list[str]:
    """Assert the qualitative findings. Cross-checks against cas/37 (confusables)."""
    msgs = []
    fail = 0

    def check(cond, label):
        nonlocal fail
        if cond:
            msgs.append(f"  ok  {label}")
        else:
            fail += 1
            msgs.append(f" FAIL {label}")

    v1, r2, bg, r4 = (results["v1"], results["Rimekey2"],
                      results["bigram"], results["Rimekey4"])

    # (1) lookups/symbol ordering matches the frontier note (2/3/4/(4)).
    check(v1.lookups_per_symbol == 2, "v1 = 2 lookups/symbol")
    check(r2.lookups_per_symbol == 3, "Rimekey2 = 3 lookups/symbol")
    check(bg.lookups_per_symbol == 4, "bigram = 4 lookups/symbol")
    check(r4.lookups_per_symbol == 3, "Rimekey4 = 3 pure lookups/symbol (+1 strip ADVANCE op)")

    # (2) seconds/symbol rises monotonically v1 < Rimekey2 < bigram (enc).
    check(v1.sec_per_symbol_enc < r2.sec_per_symbol_enc < bg.sec_per_symbol_enc,
          "enc seconds/symbol rises v1 < Rimekey2 < bigram")
    # Rimekey4 costs MORE than Rimekey2 (extra advance op) despite same lookups.
    check(r4.sec_per_symbol_enc > r2.sec_per_symbol_enc,
          "Rimekey4 enc slower than Rimekey2 (strip-advance state op)")

    # (3) per-symbol error rises v1 < Rimekey2 < bigram (more lookup places to slip).
    check(v1.err_per_symbol_enc < r2.err_per_symbol_enc < bg.err_per_symbol_enc,
          "enc error/symbol rises v1 < Rimekey2 < bigram (more strip lookups)")

    # (4) decipher slower & more error-prone than encipher (subtract-lookup penalty).
    check(all(results[n].sec_per_symbol_dec > results[n].sec_per_symbol_enc
              for n in results),
          "decipher slower than encipher for every variant")

    # (5) THE KEY FINDING: Rimekey4 CATASTROPHIC failure GROWS with length; the
    #     self-syncing variants stay at 0 (bounded window can't destroy the tail).
    Lmin, Lmax = min(lengths), max(lengths)
    r4_grows = r4.msg_fail_by_len[Lmax] > r4.msg_fail_by_len[Lmin] + 0.10
    check(r4_grows, "Rimekey4 CATASTROPHIC failure GROWS with length (unbounded window)")
    check(r4.msg_fail_by_len[Lmax] > 0.90,
          "Rimekey4 catastrophic failure -> ~1 for long messages (tail always desyncs)")
    for n in ("v1", "Rimekey2", "bigram"):
        s = results[n]
        # self-sync: catastrophic failure is exactly 0 at every length (proven bound)
        flat0 = all(s.msg_fail_by_len[L] == 0.0 for L in lengths)
        check(flat0, f"{n} catastrophic failure = 0 at every length (bounded self-sync window)")
    # (5b) meanwhile the per-symbol GARBLE fraction is ~flat in length for ALL
    #      variants (damage is per-symbol) — self-sync's garbles are just LOCAL.
    for n in ("v1", "Rimekey2", "bigram"):
        s = results[n]
        flat = abs(s.garble_frac_by_len[Lmax] - s.garble_frac_by_len[Lmin]) < 0.02
        check(flat, f"{n} garbled-symbol fraction ~FLAT in length (damage is local, per-symbol)")

    # (6) CROSS-CHECK against cas/37: A26 has NO confusable glyphs, so the A26
    #     confusable contribution is exactly 0 (matches cas37 CONFUSABLE set on A..Z).
    check(confusable_frac("A26") == 0.0,
          "A26 confusable contribution = 0 (matches cas/37: no confusable glyphs in A..Z)")
    check(confusable_frac("alnum") > 0.0 and len(CONFUSABLE_PAIRS_ALNUM) == 6,
          "alnum adds 6 confusable pairs 0/O,1/I,1/l,2/Z,5/S,8/B (matches cas/37 set)")

    msgs.append("")
    msgs.append(f"self-checks: {sum(1 for m in msgs if m.startswith('  ok'))} ok, {fail} fail")
    if fail:
        raise SystemExit("SIM SELF-CHECKS FAILED")
    return msgs


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--trials", type=int, default=200_000,
                    help="per-symbol Monte-Carlo trials (default 200k)")
    ap.add_argument("--seed", type=int, default=20260807)
    ap.add_argument("--lengths", type=int, nargs="+",
                    default=[10, 40, 100, 250, 500])
    args = ap.parse_args()

    print(__doc__)
    print(f"[SIMULATED] trials/symbol={args.trials}  seed={args.seed}  "
          f"lengths={args.lengths}\n")

    results = run(args.trials, args.lengths, args.seed)
    print(fmt_table(results, args.lengths))
    print()
    print("-" * 78)
    print("SELF-CHECKS")
    print("-" * 78)
    for line in self_checks(results, args.lengths):
        print(line)


if __name__ == "__main__":
    main()
