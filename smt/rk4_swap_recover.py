#!/usr/bin/env python3
"""SMT (Z3) adversarial track — an independent third check on the Rimekey4-swap UNWIND (task #16).

Cross-confirms rocq/theory/Rimekey4Attack.v and cas/53_rimekey4_attack.gp, but FAILS DIFFERENTLY:

  * Rocq  (Rimekey4Attack.v) proves the swap SCHEDULE is public and that, given the starting
    alphabet, the keyless replay reproduces the plaintext — deductively, over ALL messages, but it
    does NOT search for how FEW cribs pin the key.
  * CAS   (cas/53) replays the attack forward on random keyed alphabets and MEASURES the
    cribs-to-full-recovery distribution (mean ~101 letters) — forward computation, sampled.

Neither SEARCHES the space of starting alphabets for a SECOND solution consistent with the cribs.
That is exactly the SMT question: encode the starting table alph0 as unknown residues (a
permutation), add one equality constraint per crib — A[perm_i[s_i]] == (c_i - p_i) mod M, where the
provenance permutation perm_i is the PUBLIC replay of the swap schedule — then ask:

  (a) is the true alph0 a model?          (SAT, and it recovers the truth)
  (b) once cribs cover all M indices, is the solution UNIQUE?  (block-and-recheck => UNSAT)

UNIQUE at the coupon-collector coverage point is the machine-independent statement of "cribs pool
entrywise into the M-entry starting table, ceiling M" — the swap self-modification adds NO KP
resistance over the fixed monoalphabetic alphabet.  We run it on SCALED instances (M = 6, 8) so the
search is fast; the structure is identical to the M = 26 Rocq/CAS object.

  Fails differently: constraint-solving + a UNIQUENESS (block-and-recheck) search
                     vs Rocq's deductive replay-correctness
                     vs CAS's forward sampled measurement.

Exit 0 on agreement (SAT + UNIQUE everywhere), non-zero (prints DISAGREE) on any mismatch.
Prints SKIP and exits 0 if z3 is unavailable.
"""
import random
import sys

try:
    import z3
except Exception:
    print("smt: z3 python module not importable — SKIP")
    sys.exit(0)


def rk4_swap_enc(primer, msg, alph0, M):
    """Exact mirror of Rimekey4.v adv_swap family on a mod-M alphabet."""
    alph = list(alph0)
    prev2 = prev1 = 0
    pr = list(primer)
    out = []
    for i, pm in enumerate(msg):
        if i < len(pr):
            s = pr[i]; k = pr[i]
        else:
            s = (prev1 + prev2) % M
            k = alph[s]
        c = (pm + k) % M
        if i >= len(pr):
            a, b = s % M, (s + 1) % M
            alph[a], alph[b] = alph[b], alph[a]
        out.append(c)
        prev2, prev1 = prev1, c
    return out


def index_map(primer, ct, M):
    """PUBLIC replay: perm[x] = original starting index whose value sits at current index x."""
    perm = list(range(M))
    prev2 = prev1 = 0
    out = []
    for i, c in enumerate(ct):
        if i < len(primer):
            out.append(None)
        else:
            s = (prev1 + prev2) % M
            out.append((s, list(perm)))
            a, b = s % M, (s + 1) % M
            perm[a], perm[b] = perm[b], perm[a]
        prev2, prev1 = prev1, c
    return out


def recover(M, seed, msglen):
    """Return (recovered_ok, unique) for one scaled instance."""
    rng = random.Random(seed)
    alph0 = list(range(M)); rng.shuffle(alph0)
    primer = [rng.randrange(M), rng.randrange(M)]
    msg = [rng.randrange(M) for _ in range(msglen)]
    ct = rk4_swap_enc(primer, msg, alph0, M)
    im = index_map(primer, ct, M)

    A = [z3.Int(f"A{i}") for i in range(M)]
    s = z3.Solver()
    for a in A:
        s.add(a >= 0, a < M)
    s.add(z3.Distinct(A))          # a permutation of 0..M-1
    covered = set()
    for i in range(len(primer), len(ct)):
        s_i, perm = im[i]
        k = (ct[i] - msg[i]) % M   # the crib datum = alph_i[s_i]
        s.add(A[perm[s_i]] == k)   # pins one STARTING-table entry at a PUBLIC index
        covered.add(perm[s_i])

    if s.check() != z3.sat:
        return (False, False)
    m = s.model()
    sol = [m[A[i]].as_long() for i in range(M)]
    recovered_ok = (sol == alph0)

    unique = None
    if len(covered) == M:          # coupon-collector coverage reached => expect UNIQUE
        s.add(z3.Or([A[i] != sol[i] for i in range(M)]))
        unique = (s.check() == z3.unsat)
    return (recovered_ok, unique)


def main():
    fail = 0
    for M, ntrials, msglen in [(6, 40, 120), (8, 20, 240)]:
        rec_ok = uniq_ok = uniq_tested = 0
        for seed in range(ntrials):
            ok, uniq = recover(M, seed, msglen)
            if ok:
                rec_ok += 1
            else:
                print(f"DISAGREE: M={M} seed={seed} — SMT model != true starting alphabet")
                fail = 1
            if uniq is not None:
                uniq_tested += 1
                if uniq:
                    uniq_ok += 1
                else:
                    print(f"DISAGREE: M={M} seed={seed} — a SECOND alph0 fits the cribs "
                          f"at full coverage (kp bar would exceed {M})")
                    fail = 1
        print(f"  M={M}: recovered true alph0 {rec_ok}/{ntrials}; "
              f"UNIQUE at full coverage {uniq_ok}/{uniq_tested}")
    if fail:
        print("smt/rk4_swap_recover: solver DISAGREES with the entrywise-recovery claim", file=sys.stderr)
        sys.exit(1)
    print("smt/rk4_swap_recover: OK — starting alphabet UNIQUELY recovered at coverage M "
          "(swap unwinds to the monoalphabetic bar, no 677 lower bound)")


if __name__ == "__main__":
    main()
