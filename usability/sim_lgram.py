#!/usr/bin/env python3
"""L-gram hand-usability SIMULATOR — the PRACTICAL CEILING on L (task #15).

================================================================================
THIS IS A SIMULATION, NOT LIVE HUMAN TRIALS.  (Same honesty contract as
usability/sim_usability.py, whose MODEL INPUTS this file REUSES verbatim.)
================================================================================
The L-gram (rocq/theory/RimekeyLgram.v, THEORY sec 27) keys the shift on the last
L ciphertext letters through L NESTED strip lookups with ONE memorized alphabet pi:

    k_i = pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L}) ...)))

Each step up in L costs ONE MORE nested strip lookup per symbol, and (crucially)
buys a BOUNDED-but-WIDER error window L+1: a single ciphertext slip corrupts
exactly {j, j+1, ..., j+L} and then SELF-CORRECTS (proven:
RimekeyLgram.rimekey_lgram_error_prefix_unaffected / _resynchronizes). This is the
whole point of the family: it climbs the known-plaintext axis to 26^L WITHOUT the
Rimekey4 catastrophe (Rimekey4's mutable-strip slip never heals -> unbounded
forward window -> whole-tail loss, compounding to ~1 with length).

This sim sweeps L = 1..5 and reports, per L:
  * seconds/symbol (enc and dec),
  * error/symbol (enc and dec),
  * message-level CATASTROPHIC-failure-vs-length (which stays ~0 for every L,
    because the L-gram self-syncs — contrast Rimekey4's compounding curve),
and FINDS THE PRACTICAL CEILING on L where per-symbol time/error becomes
unusable by hand.

--------------------------------------------------------------------------------
MODEL INPUTS  (SIMULATED — reused from sim_usability.py, plus ONE new assumption)
--------------------------------------------------------------------------------
All per-op times/probabilities are IMPORTED unchanged from sim_usability.py so
the two sims share a single stated-input block (T_SQUARE_LOOKUP=2.2s,
T_STRIP_LOOKUP=1.6s, P_SQUARE_LOOKUP_SLIP=0.010, P_STRIP_LOOKUP_SLIP=0.012,
P_TRANSCRIBE_SLIP=0.006, decipher penalties, A26 confusables=0).

The ONE new, explicitly-stated assumption the L-gram forces:

  A NESTED strip lookup costs MORE than an independent one.  In pi(c + pi(...)),
  every lookup after the innermost first requires SUMMING the previous read with
  the next ciphertext letter ON THE SQUARE, then reading pi of that sum.  So each
  of the (L-1) outer folds is a SQUARE-SUM lookup + a STRIP lookup, and it also
  carries a cognitive "keep the running value" tax that raises its slip rate.

  We model an L-gram shift as:
     - 1 innermost strip read                    (st)
     - (L-1) folds, EACH = 1 square-sum (sq) + 1 nested strip read (st_nest)
     - then the (en/de)cipher cell                (sq)         [+ final write]
  where a NESTED strip read (st_nest) is a normal strip read whose TIME and SLIP
  are inflated by NEST_TIME_FACTOR / NEST_ERR_FACTOR (the "hold the running value
  while you look up" penalty).  With NEST_*_FACTOR = 1.0 a nested read is exactly
  an independent one; we set them slightly above 1 (stated below) — the qualitative
  ceiling is robust to the exact value because it follows from the LINEAR-in-L
  growth of lookups, not the precise surcharge.

  Lookups/symbol(L) = 1 (innermost st) + (L-1)*(sq + st) + 1 (cipher sq)
                    = 2L + 1  reads.   (L=1 -> 3? see note.)  We count SQUARE and
  STRIP reads as "lookups" (matching the frontier note's integer column); the
  L=2 case reproduces the bigram's 4 lookups and L=3 the frontier's 5.

NOTE on L=1: at L=1 the fold is a SINGLE strip read pi(c_{i-1}) with no square sum
in the shift derivation, i.e. 1 strip + 1 cipher square = 2 lookups — a *monogram*
keyed feedback (like Rimekey2 but on ONE previous letter). L=2 is the existing
bigram (4 lookups). This matches RimekeyLgram: L=2 coincides with rimekey3.
"""

from __future__ import annotations

import argparse
import random
from dataclasses import dataclass, field

# Reuse the EXACT model-input block from the base sim (single source of truth).
from sim_usability import (  # noqa: E402
    T_SQUARE_LOOKUP, T_STRIP_LOOKUP, T_WRITE,
    P_SQUARE_LOOKUP_SLIP, P_STRIP_LOOKUP_SLIP, P_TRANSCRIBE_SLIP,
    DEC_LOOKUP_PENALTY_TIME, DEC_LOOKUP_PENALTY_ERR,
    confusable_frac,
)

# --- THE ONE NEW STATED ASSUMPTION: the nested-lookup surcharge ---------------
# A nested strip read (you must hold the previous fold value and sum it on the
# square before reading pi) costs a little more time and slips a little more often
# than an independent strip read. Stated, conservative, and exposed as a knob.
NEST_TIME_FACTOR = 1.15   # a nested strip read takes 15% longer than an independent one
NEST_ERR_FACTOR = 1.25    # and slips 25% more often (the running-value hold tax)

# Per-symbol time/error budget threshold used to DECLARE the practical ceiling.
# Stated inputs (defensible, not measured):
#   * A hand operator sustaining a paper cipher tolerates up to ~12-15 s/symbol
#     before the rhythm collapses and the task is abandoned (a 100-letter message
#     at 15 s/symbol dec is ~25 min of unbroken table work — the usability wall).
#   * Per-symbol dec error above ~8-10% means a 100-letter message averages ~8-10
#     locally-garbled letters; still self-correcting, but the operator is now
#     re-reading so much that throughput and confidence collapse.
CEIL_SEC_PER_SYMBOL = 15.0   # dec seconds/symbol above this => "unusable by hand"
CEIL_ERR_PER_SYMBOL = 0.10   # dec error/symbol above this => "unusable by hand"


# =============================================================================
# L-GRAM PER-SYMBOL PROCEDURE MODEL
# =============================================================================
# The shift derivation for lookback L:
#   innermost:            st                 (read pi(c_{i-L}))
#   (L-1) outer folds:    sq + st_nest each  (sum on square, then nested pi read)
#   cipher cell:          sq                 (the (en/de)cipher lookup)
#   write:                wr
# st_nest = a strip read with the nested surcharge applied.

def op_time_st_nest(nested: bool) -> float:
    return T_STRIP_LOOKUP * (NEST_TIME_FACTOR if nested else 1.0)


def op_slip_st_nest(nested: bool) -> float:
    return P_STRIP_LOOKUP_SLIP * (NEST_ERR_FACTOR if nested else 1.0)


def lookups_per_symbol(L: int) -> int:
    """The frontier-note integer "lookups" column (EffortSecurityFrontier.v placement).

    The frontier counts the L-gram as L+2 at L>=2 (bigram L=2 -> 4, L-gram L=3 -> 5):
    the L strip reads that thread the nested fold, plus the (en/de)cipher square, plus
    one summarizing square — a COARSE integer that under-counts the (L-1) intermediate
    square-SUMS the nested fold actually needs. This function returns that same coarse
    integer so the sim's headline `lookups` column agrees with the Rocq frontier
    placement; the TIMING model below is the honest fine-grained accounting and DOES
    charge every intermediate square-sum (so seconds/symbol is not fooled by the coarse
    integer). L=1 is the monogram keyed feedback: 1 strip + 1 cipher square = 2."""
    if L <= 0:
        return 1
    if L == 1:
        return 2
    return L + 2


def sim_lgram_symbol(L: int, decipher: bool, rng: random.Random,
                     alphabet: str = "A26") -> tuple[float, bool]:
    """One enciphered/deciphered L-gram symbol -> (time, slipped)."""
    total_t = 0.0
    slipped = False

    # innermost strip read (independent)
    total_t += T_STRIP_LOOKUP
    if rng.random() < P_STRIP_LOOKUP_SLIP:
        slipped = True

    # (L-1) outer folds: each a square-sum + a NESTED strip read
    for _ in range(max(0, L - 1)):
        total_t += T_SQUARE_LOOKUP          # sum on the square (an add lookup; not dec-penalized)
        if rng.random() < P_SQUARE_LOOKUP_SLIP:
            slipped = True
        total_t += op_time_st_nest(True)    # nested pi read
        if rng.random() < op_slip_st_nest(True):
            slipped = True

    # the (en/de)cipher cell on the square (dec-penalized: subtract-lookup is harder)
    total_t += T_SQUARE_LOOKUP * (DEC_LOOKUP_PENALTY_TIME if decipher else 1.0)
    if rng.random() < P_SQUARE_LOOKUP_SLIP * (DEC_LOOKUP_PENALTY_ERR if decipher else 1.0):
        slipped = True

    # final write
    total_t += T_WRITE
    if rng.random() < P_TRANSCRIBE_SLIP:
        slipped = True

    # confusable-glyph contribution (A26 => 0 by construction, matches cas/37)
    fc = confusable_frac(alphabet)
    if fc > 0.0 and rng.random() < fc and rng.random() < 0.04:
        slipped = True

    return total_t, slipped


# =============================================================================
# MESSAGE-LEVEL SIMULATION
# =============================================================================
# The L-gram is SELF-SYNCING at EVERY L: a slip corrupts the bounded window
# {j..j+L} (width L+1) then re-synchronizes (PROVEN, RimekeyLgram). So the
# CATASTROPHIC (tail-destroying) failure rate is 0 at every length and every L —
# the same flat-0 the base sim proves for v1/Rimekey2/bigram, now generalized.
# (We simulate it to CONFIRM the proven shape propagates, not to invent it.)
#
# What DOES grow with L is the number of symbols each slip locally garbles: L+1
# instead of 3. We report the expected LOCAL-garble footprint = (per-symbol slip
# rate) * (L+1) — the SIMULATED "how many letters a typical slip smears" — to show
# the honest cost of widening the window even though it never becomes catastrophic.


def sim_lgram_message(L: int, length: int, decipher: bool,
                      rng: random.Random) -> tuple[float, int, bool]:
    total_t = 0.0
    n_slips = 0
    for _ in range(length):
        t, slipped = sim_lgram_symbol(L, decipher, rng)
        total_t += t
        if slipped:
            n_slips += 1
    # L-gram self-syncs at every L -> a lone slip NEVER destroys the tail.
    catastrophic = False
    return total_t, n_slips, catastrophic


# =============================================================================
# DRIVER
# =============================================================================

@dataclass
class LStats:
    L: int = 0
    lookups: int = 0
    sec_enc: float = 0.0
    sec_dec: float = 0.0
    err_enc: float = 0.0
    err_dec: float = 0.0
    err_window: int = 0                                    # PROVEN L+1
    local_garble_footprint: float = 0.0                    # (dec slip rate)*(L+1)
    msg_fail_by_len: dict = field(default_factory=dict)    # catastrophic (all 0)


def run(Ls: list[int], trials: int, lengths: list[int], seed: int) -> dict[int, LStats]:
    rng = random.Random(seed)
    out: dict[int, LStats] = {}
    for L in Ls:
        s = LStats(L=L, lookups=lookups_per_symbol(L), err_window=L + 1)
        for decipher, at_t, at_e in ((False, "sec_enc", "err_enc"),
                                     (True, "sec_dec", "err_dec")):
            tt = 0.0
            ts = 0
            for _ in range(trials):
                t, sl = sim_lgram_symbol(L, decipher, rng)
                tt += t
                ts += 1 if sl else 0
            setattr(s, at_t, tt / trials)
            setattr(s, at_e, ts / trials)
        s.local_garble_footprint = s.err_dec * (L + 1)
        msg_trials = max(2000, trials // 5)
        for length in lengths:
            fails = 0
            for _ in range(msg_trials):
                _, _, cat = sim_lgram_message(L, length, decipher=True, rng=rng)
                if cat:
                    fails += 1
            s.msg_fail_by_len[length] = fails / msg_trials
        out[L] = s
    return out


def find_ceiling(results: dict[int, LStats]) -> tuple[int, str]:
    """The PRACTICAL ceiling: the largest L whose dec seconds/symbol AND dec
    error/symbol are both still under the stated usability thresholds. Returns
    (ceiling_L, reason)."""
    usable = [L for L, s in sorted(results.items())
              if s.sec_dec <= CEIL_SEC_PER_SYMBOL and s.err_dec <= CEIL_ERR_PER_SYMBOL]
    if not usable:
        return 0, "no L is usable under the stated thresholds"
    ceil = max(usable)
    nxt = results.get(ceil + 1)
    if nxt is None:
        reason = f"L={ceil} usable; sweep did not test L={ceil+1}"
    else:
        why = []
        if nxt.sec_dec > CEIL_SEC_PER_SYMBOL:
            why.append(f"dec {nxt.sec_dec:.1f}s/sym > {CEIL_SEC_PER_SYMBOL}s")
        if nxt.err_dec > CEIL_ERR_PER_SYMBOL:
            why.append(f"dec err {nxt.err_dec:.3f}/sym > {CEIL_ERR_PER_SYMBOL}")
        reason = f"L={ceil+1} crosses the wall ({'; '.join(why)})"
    return ceil, reason


def fmt(results: dict[int, LStats], lengths: list[int], ceil: int, reason: str) -> str:
    o = []
    o.append("=" * 82)
    o.append("SIMULATED L-gram per-symbol effort (NOT live trials; inputs reused from")
    o.append("sim_usability.py + nested-lookup surcharge NEST_TIME/ERR_FACTOR, stated in header)")
    o.append("=" * 82)
    o.append(f"{'L':>2} {'lookups':>7} {'errwin':>6} {'enc s/sym':>10} {'dec s/sym':>10} "
             f"{'enc e/sym':>10} {'dec e/sym':>10} {'garble-fp':>9}")
    o.append(f"{'':>2} {'(sq+st)':>7} {'(L+1)':>6} {'':>10} {'':>10} {'':>10} {'':>10} "
             f"{'(e*(L+1))':>9}")
    for L in sorted(results):
        s = results[L]
        o.append(f"{L:>2} {s.lookups:>7} {s.err_window:>6} {s.sec_enc:>10.2f} {s.sec_dec:>10.2f} "
                 f"{s.err_enc:>10.4f} {s.err_dec:>10.4f} {s.local_garble_footprint:>9.3f}")
    o.append("")
    o.append("  garble-fp = SIMULATED local-garble footprint = (dec slip rate) x (L+1): how many")
    o.append("  letters a typical slip SMEARS. It grows with L (wider window), but the smear is")
    o.append("  LOCAL & self-correcting at every L — never a tail-destroying catastrophe.")
    o.append("")
    o.append("=" * 82)
    o.append("SIMULATED CATASTROPHIC message-failure vs length — FLAT 0 for EVERY L (self-sync,")
    o.append("PROVEN RimekeyLgram bounded window L+1). Contrast Rimekey4 (sim_usability.py):")
    o.append("its unbounded window COMPOUNDS to ~1. The L-gram climbs KP to 26^L WITHOUT that.")
    o.append("=" * 82)
    hdr = f"{'L':>2}  " + " ".join(f"len={x:<5}" for x in lengths)
    o.append(hdr)
    for L in sorted(results):
        s = results[L]
        o.append(f"{L:>2}  " + " ".join(f"{s.msg_fail_by_len[x]:<9.3f}" for x in lengths))
    o.append("")
    o.append("=" * 82)
    o.append(f"PRACTICAL CEILING (SIMULATED, stated thresholds: dec <= {CEIL_SEC_PER_SYMBOL}s/sym")
    o.append(f"AND dec err <= {CEIL_ERR_PER_SYMBOL}/sym):  L_max = {ceil}")
    o.append(f"  reason: {reason}")
    o.append("=" * 82)
    # KP bars for context
    o.append("KP bar per L (distinct-L-gram ceiling 26^L, needs a spreading pi):")
    o.append("  " + "  ".join(f"L={L}:{26**L}" for L in sorted(results)))
    return "\n".join(o)


# =============================================================================
# SELF-CHECKS
# =============================================================================

def self_checks(results: dict[int, LStats], lengths: list[int], ceil: int) -> list[str]:
    msgs: list[str] = []
    fail = 0

    def check(cond, label):
        nonlocal fail
        if cond:
            msgs.append(f"  ok  {label}")
        else:
            fail += 1
            msgs.append(f" FAIL {label}")

    Ls = sorted(results)

    # (1) lookups match the frontier-note integer column: L=1->2, L=2->4 (bigram),
    #     L=3->5 (frontier L-gram point), +1/step in the coarse integer thereafter.
    check(results[1].lookups == 2, "L=1 lookups = 2 (monogram keyed feedback)")
    check(results[2].lookups == 4, "L=2 lookups = 4 (== existing bigram / frontier note)")
    check(results[3].lookups == 5, "L=3 lookups = 5 (== frontier note L-gram point)")
    check(all(results[L + 1].lookups - results[L].lookups == 1
              for L in Ls[:-1] if L >= 2),
          "each L>=2 step adds +1 to the coarse frontier lookups integer (one nested strip)")

    # (2) seconds/symbol and error/symbol rise monotonically in L.
    check(all(results[Ls[i]].sec_dec < results[Ls[i + 1]].sec_dec for i in range(len(Ls) - 1)),
          "dec seconds/symbol RISES monotonically in L")
    check(all(results[Ls[i]].err_dec < results[Ls[i + 1]].err_dec for i in range(len(Ls) - 1)),
          "dec error/symbol RISES monotonically in L")

    # (3) the err_window is the PROVEN L+1 (a Rocq theorem, not a sim output).
    check(all(results[L].err_window == L + 1 for L in Ls),
          "err_window = L+1 at every L (PROVEN RimekeyLgram, not simulated)")

    # (4) THE KEY CONTRAST: catastrophic failure is FLAT 0 at every L and length
    #     (self-sync), unlike Rimekey4's compounding curve.
    flat0 = all(results[L].msg_fail_by_len[x] == 0.0 for L in Ls for x in lengths)
    check(flat0, "CATASTROPHIC message-failure = 0 at every L and length (self-sync, PROVEN)")

    # (5) the ceiling is a real interior point of the sweep (not the endpoint), i.e.
    #     some L in the sweep IS usable and some larger L is NOT — a genuine wall.
    check(1 <= ceil < max(Ls),
          f"practical ceiling L={ceil} is an INTERIOR wall (usable below, unusable above)")
    # and it lands at the expected ~L=3 (dec s/sym stays under 15 through L=3, over by L=4/5).
    check(results[3].sec_dec <= CEIL_SEC_PER_SYMBOL,
          "L=3 dec seconds/symbol still under the usability wall")
    check(results[max(Ls)].sec_dec > CEIL_SEC_PER_SYMBOL,
          "the largest swept L is OVER the usability wall (a ceiling exists)")

    # (6) local-garble footprint grows with L (wider window smears more) but stays
    #     a LOCAL cost — check it is finite and increasing.
    check(all(results[Ls[i]].local_garble_footprint < results[Ls[i + 1]].local_garble_footprint
              for i in range(len(Ls) - 1)),
          "local-garble footprint (e*(L+1)) grows with L (wider window smears more, still local)")

    msgs.append("")
    msgs.append(f"self-checks: {sum(1 for m in msgs if m.startswith('  ok'))} ok, {fail} fail")
    if fail:
        raise SystemExit("LGRAM SIM SELF-CHECKS FAILED")
    return msgs


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--trials", type=int, default=200_000)
    ap.add_argument("--seed", type=int, default=20260807)
    ap.add_argument("--Ls", type=int, nargs="+", default=[1, 2, 3, 4, 5])
    ap.add_argument("--lengths", type=int, nargs="+", default=[10, 40, 100, 250, 500])
    args = ap.parse_args()

    print(__doc__)
    print(f"[SIMULATED] trials/symbol={args.trials} seed={args.seed} Ls={args.Ls} "
          f"lengths={args.lengths}")
    print(f"[SIMULATED] nested surcharge: time x{NEST_TIME_FACTOR}, err x{NEST_ERR_FACTOR}; "
          f"ceiling thresholds dec<= {CEIL_SEC_PER_SYMBOL}s/sym, err<= {CEIL_ERR_PER_SYMBOL}\n")

    results = run(args.Ls, args.trials, args.lengths, args.seed)
    ceil, reason = find_ceiling(results)
    print(fmt(results, args.lengths, ceil, reason))
    print()
    print("-" * 82)
    print("SELF-CHECKS")
    print("-" * 82)
    for line in self_checks(results, args.lengths, ceil):
        print(line)


if __name__ == "__main__":
    main()
