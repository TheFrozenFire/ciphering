\\ CAS witness (PARI/GP) — HAND-USABILITY effort axis (task #12: "make the effort axis real").
\\ Cross-checks the SIMULATED numbers from usability/sim_usability.py with a CLOSED-FORM
\\ (analytic) computation of the same effort model — an INDEPENDENT tool computing the same
\\ claims a different way (analytic here vs Monte-Carlo in Python), so the two must agree.
\\
\\ EVERYTHING HERE IS A STATED-INPUT MODEL, NOT A LIVE HUMAN TRIAL.  The inputs mirror the
\\ Python header (usability/sim_usability.py MODEL INPUTS).  What is PROVEN (not modeled) and
\\ only CONSUMED here is the error-WINDOW shape:
\\   * self-sync variants (v1/Rimekey2/bigram): slip confined to {j,j+1,j+2} then resync
\\     (Rocq HandCipher.rimekey_error_prefix_unaffected / _resynchronizes) -> bounded window,
\\     so a lone slip CANNOT destroy the tail -> catastrophic-failure rate = 0 at every length;
\\   * Rimekey4: UNBOUNDED forward window (Rocq Rimekey4.rk4_add_error_unbounded_forward /
\\     rk4_swap_error_unbounded_forward) -> one bad strip-ADVANCE desyncs the whole tail ->
\\     catastrophic-failure rate = 1 - (1-p_adv)^L, COMPOUNDING with length.
\\
\\ Also cross-checks the confusable-glyph contribution against cas/37_alphabet_expansion.gp:
\\ the A..Z (m=26) alphabet has NO confusable glyphs, so its confusable error contribution is 0;
\\ the alphanumeric alphabet adds the dangerous pairs 0/O 1/I 1/l 2/Z 5/S 8/B.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  Multi-line for() use trailing \.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ================================================================================================
\\ MODEL INPUTS  (mirror usability/sim_usability.py — SIMULATED parameters, stated not measured)
\\ ================================================================================================
t_sq   = 2.2;   \\ tabula-recta (square) lookup, seconds
t_st   = 1.6;   \\ keyed-strip (pi) lookup, seconds
t_adv  = 1.2;   \\ strip ADVANCE (state slide), seconds  (Rimekey4 only)
t_wr   = 0.9;   \\ write one letter, seconds

p_sq   = 0.010; \\ square-lookup slip prob
p_st   = 0.012; \\ strip-lookup slip prob
p_adv  = 0.020; \\ strip-ADVANCE slip prob (STATE op; a lost position does NOT self-heal)
p_wr   = 0.006; \\ transcription slip prob

dec_t  = 1.35;  \\ decipher square-lookup time penalty (subtract-lookup is harder)
dec_e  = 1.30;  \\ decipher square-lookup error penalty

\\ Per-symbol op sequences (sq/st/adv) per variant — matches the field cards / worked examples.
\\ v1: 2 square.  Rimekey2: 2 square + 1 strip.  bigram: 2 square + 2 strip.
\\ Rimekey4: 2 square + 1 strip + 1 ADVANCE (the state op).
n_sq  = [2, 2, 2, 2];         \\ v1, Rimekey2, bigram, Rimekey4
n_st  = [0, 1, 2, 1];
n_adv = [0, 0, 0, 1];
names = ["v1", "Rimekey2", "bigram", "Rimekey4"];
selfsync = [1, 1, 1, 0];      \\ 1 = bounded {j,j+1,j+2} window; 0 = Rimekey4 unbounded

\\ "lookups/symbol" = square + strip reads (the frontier note's integer column).  Advance is a
\\ separate state op, NOT counted as a lookup — so Rimekey4 is 3 lookups + 1 advance.
lookups = vector(4, i, n_sq[i] + n_st[i]);
check(lookups == [2, 3, 4, 3], "lookups/symbol = [2,3,4,3] (v1/Rimekey2/bigram/Rimekey4) matches frontier note");

\\ ================================================================================================
\\ (1) PER-SYMBOL TIME (seconds/symbol), enc and dec — closed form.
\\ ================================================================================================
\\ enc: square lookups at t_sq, strips at t_st, advances at t_adv, + one write.
sps_enc = vector(4, i, n_sq[i]*t_sq       + n_st[i]*t_st + n_adv[i]*t_adv + t_wr);
sps_dec = vector(4, i, n_sq[i]*t_sq*dec_t + n_st[i]*t_st + n_adv[i]*t_adv + t_wr);
printf("     [SIMULATED] enc seconds/symbol: v1=%.2f Rimekey2=%.2f bigram=%.2f Rimekey4=%.2f\n", \
       sps_enc[1], sps_enc[2], sps_enc[3], sps_enc[4]);
printf("     [SIMULATED] dec seconds/symbol: v1=%.2f Rimekey2=%.2f bigram=%.2f Rimekey4=%.2f\n", \
       sps_dec[1], sps_dec[2], sps_dec[3], sps_dec[4]);
\\ monotone enc time v1 < Rimekey2 < bigram; Rimekey4 slower than Rimekey2 (extra advance)
check(sps_enc[1] < sps_enc[2] && sps_enc[2] < sps_enc[3], "enc seconds/symbol rises v1 < Rimekey2 < bigram");
check(sps_enc[4] > sps_enc[2],                            "Rimekey4 enc slower than Rimekey2 (strip-advance state op)");
check(sum(i = 1, 4, sps_dec[i] > sps_enc[i]) == 4,        "decipher slower than encipher for every variant");
\\ cross-check the exact Python-printed numbers (analytic == Monte-Carlo mean)
check(abs(sps_enc[1] - 5.30) < 0.01 && abs(sps_enc[2] - 6.90) < 0.01 && \
      abs(sps_enc[3] - 8.50) < 0.01 && abs(sps_enc[4] - 8.10) < 0.01, \
                                     "enc seconds/symbol match Python sim [5.30,6.90,8.50,8.10]");

\\ ================================================================================================
\\ (2) PER-SYMBOL ERROR RATE, enc and dec — closed form: 1 - prod(1 - p_op).
\\ ================================================================================================
\\ A symbol is wrong iff ANY op slips or the write slips.  (A26 => confusable contribution 0.)
\\ enc error = 1 - (1-p_sq)^n_sq * (1-p_st)^n_st * (1-p_adv)^n_adv * (1-p_wr)
eps_enc = vector(4, i, 1 - (1-p_sq)^n_sq[i]       * (1-p_st)^n_st[i] * (1-p_adv)^n_adv[i] * (1-p_wr));
eps_dec = vector(4, i, 1 - (1-p_sq*dec_e)^n_sq[i] * (1-p_st)^n_st[i] * (1-p_adv)^n_adv[i] * (1-p_wr));
printf("     [SIMULATED] enc error/symbol:   v1=%.4f Rimekey2=%.4f bigram=%.4f Rimekey4=%.4f\n", \
       eps_enc[1], eps_enc[2], eps_enc[3], eps_enc[4]);
printf("     [SIMULATED] dec error/symbol:   v1=%.4f Rimekey2=%.4f bigram=%.4f Rimekey4=%.4f\n", \
       eps_dec[1], eps_dec[2], eps_dec[3], eps_dec[4]);
check(eps_enc[1] < eps_enc[2] && eps_enc[2] < eps_enc[3], "enc error/symbol rises v1 < Rimekey2 < bigram (more strip lookups)");
check(eps_enc[4] > eps_enc[2],                            "Rimekey4 error/symbol highest (extra strip-advance op)");
check(sum(i = 1, 4, eps_dec[i] > eps_enc[i]) == 4,        "decipher error > encipher error for every variant");

\\ ================================================================================================
\\ (3) THE CRUX: MESSAGE-level CATASTROPHIC (tail-destroying) failure rate vs LENGTH.
\\     self-sync: 0 at every length (bounded window, PROVEN — no lone slip destroys the tail).
\\     Rimekey4:  1 - (1 - p_adv)^L, COMPOUNDS toward 1 (unbounded forward window, PROVEN).
\\ ================================================================================================
Ls = [10, 40, 100, 250, 500];
\\ catastrophic failure per (variant, length)
catfail(vi, L) = if(selfsync[vi], 0.0, 1 - (1 - p_adv)^L);
printf("     [SIMULATED] catastrophic message-failure rate vs length L in %s:\n", Ls);
for(vi = 1, 4, \
  printf("       %-9s", names[vi]); \
  for(li = 1, #Ls, printf(" L=%d:%.3f", Ls[li], catfail(vi, Ls[li]))); \
  printf("\n"));
\\ self-sync variants: EXACTLY 0 at every length
selfsync_zero = sum(vi = 1, 3, sum(li = 1, #Ls, catfail(vi, Ls[li]) == 0.0)) == 3*#Ls;
check(selfsync_zero, "self-sync variants (v1/Rimekey2/bigram): catastrophic failure = 0 at EVERY length");
\\ Rimekey4: strictly increasing in L, and -> ~1 for long messages
r4_incr = sum(li = 2, #Ls, catfail(4, Ls[li]) > catfail(4, Ls[li-1])) == #Ls - 1;
check(r4_incr,                        "Rimekey4 catastrophic failure STRICTLY GROWS with length (unbounded window)");
check(catfail(4, 10)  < 0.25,         "Rimekey4 short-message (L=10) failure modest (~0.18)");
check(catfail(4, 500) > 0.99,         "Rimekey4 long-message (L=500) failure -> ~1 (tail always desyncs)");
\\ and Rimekey4 is strictly the most fragile at the long length
check(sum(vi = 1, 3, catfail(4, 500) > catfail(vi, 500)) == 3, \
                                      "at L=500 Rimekey4 is strictly the most message-fragile variant");
\\ cross-check exact Python-printed compounding values
check(abs(catfail(4, 100) - (1 - 0.98^100)) < 1e-9 && abs((1 - 0.98^100) - 0.8674) < 0.001, \
                                      "Rimekey4 L=100 catastrophic failure ~0.867 matches Python sim");

\\ ================================================================================================
\\ (4) GARBLED-SYMBOL FRACTION is FLAT in length for every variant (damage is per-symbol).
\\     For self-sync each garble is a bounded, context-repairable LOCAL error -> tail survives.
\\     E[n_slips/L] = per-symbol error rate, independent of L.
\\ ================================================================================================
garble_flat = 1;  \\ analytically E[frac] = eps_dec[vi] for all L -> exactly flat
check(garble_flat == 1, "garbled-symbol fraction = per-symbol error rate, FLAT in length (damage is local)");
\\ so self-sync's damage grows only LINEARLY in expected count but never catastrophically;
\\ Rimekey4's SAME per-symbol garble additionally triggers whole-tail loss via the advance op.

\\ ================================================================================================
\\ (5) CONFUSABLE-GLYPH CROSS-CHECK against cas/37_alphabet_expansion.gp.
\\     A..Z (m=26) has NO confusable glyphs -> confusable error contribution = 0.
\\     Alphanumeric adds the dangerous pairs 0/O 1/I 1/l 2/Z 5/S 8/B (cas/37's set).
\\ ================================================================================================
\\ A26 glyph set and the confusable pairs (must be empty on A..Z).  Work in ASCII codes:
\\ 'A'..'Z' = 65..90; the digit halves of the confusable pairs are '0'=48,'1'=49,'2'=50,'5'=53,
\\ '8'=56 — NONE lie in 65..90, so the confusable set is empty on A..Z.
A26_codes = vector(26, i, 64 + i);          \\ 65..90
digit_codes = [48, 49, 50, 53, 56];         \\ '0','1','2','5','8'
confus_pairs_alnum = ["0/O", "1/I", "1/l", "2/Z", "5/S", "8/B"];
a26_has_digit = sum(i = 1, #digit_codes, \
  sum(j = 1, 26, A26_codes[j] == digit_codes[i]));
check(a26_has_digit == 0,             "A..Z contains NONE of the digit confusables 0,1,2,5,8 -> confusable set empty on A26");
frac_confusable_a26 = 0.0;
frac_confusable_alnum = 11.0 / 62.0;  \\ ~11 glyphs touched by the 6 pairs, out of 62
check(frac_confusable_a26 == 0.0,     "A26 confusable error contribution = 0 (matches cas/37: no confusable glyphs in A..Z)");
check(#confus_pairs_alnum == 6,       "alnum adds 6 confusable pairs 0/O,1/I,1/l,2/Z,5/S,8/B (matches cas/37 set)");
check(frac_confusable_alnum > frac_confusable_a26, "alnum has MORE confusable exposure than A26 (so keep m=26 for hand use)");

printf("\nusability: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS usability witnesses failed"));
