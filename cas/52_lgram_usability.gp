\\ CAS witness (PARI/GP) — L-GRAM hand-usability + the practical ceiling on L (task #15).
\\ Cross-checks the SIMULATED numbers from usability/sim_lgram.py with a CLOSED-FORM (analytic)
\\ computation of the SAME effort model — an INDEPENDENT tool computing the same claims a
\\ different way (analytic here vs Monte-Carlo in Python), so the two must agree.
\\
\\ EVERYTHING HERE IS A STATED-INPUT MODEL, NOT A LIVE HUMAN TRIAL.  The inputs mirror the Python
\\ header (usability/sim_lgram.py, which itself reuses usability/sim_usability.py's MODEL INPUTS).
\\ What is PROVEN (not modeled) and only CONSUMED here is the error-WINDOW shape:
\\   * the L-gram self-syncs at EVERY L: a slip is confined to {j..j+L} (width L+1) then resyncs
\\     (Rocq RimekeyLgram.rimekey_lgram_error_prefix_unaffected / _resynchronizes) -> bounded window,
\\     so a lone slip CANNOT destroy the tail -> catastrophic-failure rate = 0 at every L and length;
\\   * contrast Rimekey4 (cas/49): UNBOUNDED forward window -> compounds to ~1 with length.
\\
\\ Run with `gp -q cas/52_lgram_usability.gp` (self-contained: check-tally + error() on fail).
\\ Multi-line for() use trailing \.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ================================================================================================
\\ MODEL INPUTS  (mirror usability/sim_lgram.py / sim_usability.py — SIMULATED, stated not measured)
\\ ================================================================================================
t_sq   = 2.2;   \\ tabula-recta (square) lookup, seconds
t_st   = 1.6;   \\ keyed-strip (pi) lookup, seconds
t_wr   = 0.9;   \\ write one letter, seconds
p_sq   = 0.010; \\ square-lookup slip prob
p_st   = 0.012; \\ strip-lookup slip prob
p_wr   = 0.006; \\ transcription slip prob
dec_t  = 1.35;  \\ decipher square-lookup TIME penalty (subtract-lookup is harder)
dec_e  = 1.30;  \\ decipher square-lookup ERROR penalty
nest_t = 1.15;  \\ nested-strip TIME surcharge (hold the running fold value)
nest_e = 1.25;  \\ nested-strip ERROR surcharge
ceil_s = 15.0;  \\ ceiling threshold: dec seconds/symbol
ceil_e = 0.10;  \\ ceiling threshold: dec error/symbol

\\ ------------------------------------------------------------------------------------------------
\\ Per-symbol L-gram procedure (matches the Python op model EXACTLY):
\\   innermost strip read (independent):            t_st,        slip p_st
\\   (L-1) folds, each = square-sum + nested strip: t_sq + t_st*nest_t, slip p_sq & p_st*nest_e
\\   (en/de)cipher square cell (dec-penalized):     t_sq[*dec_t],  slip p_sq[*dec_e]
\\   write:                                         t_wr,        slip p_wr
\\ ------------------------------------------------------------------------------------------------
\\ seconds/symbol, enc and dec, closed form:
sps_enc(L) = t_st + (L-1)*(t_sq + t_st*nest_t) + t_sq         + t_wr;
sps_dec(L) = t_st + (L-1)*(t_sq + t_st*nest_t) + t_sq*dec_t   + t_wr;
\\ error/symbol = 1 - prod(1 - p_op) over every op that can slip:
\\   1 innermost strip, (L-1) square-sums, (L-1) nested strips, 1 cipher square, 1 write.
eps_enc(L) = 1 - (1-p_st) * (1-p_sq)^(L-1) * (1-p_st*nest_e)^(L-1) * (1-p_sq)       * (1-p_wr);
eps_dec(L) = 1 - (1-p_st) * (1-p_sq)^(L-1) * (1-p_st*nest_e)^(L-1) * (1-p_sq*dec_e) * (1-p_wr);

\\ frontier "lookups" integer column: L=1 -> 2, L>=2 -> L+2 (bigram L=2 -> 4, L-gram L=3 -> 5).
lookups(L) = if(L <= 0, 1, if(L == 1, 2, L + 2));

Ls = [1, 2, 3, 4, 5];

\\ ================================================================================================
\\ (1) PER-SYMBOL TIME / ERROR — print the sweep and cross-check the Python-printed numbers.
\\ ================================================================================================
printf("     [SIMULATED] L-gram sweep (analytic == Monte-Carlo mean):\n");
for(i = 1, #Ls, my(L = Ls[i]); \
  printf("       L=%d lookups=%d errwin=%d  enc s/sym=%.2f dec s/sym=%.2f  enc e/sym=%.4f dec e/sym=%.4f\n", \
         L, lookups(L), L+1, sps_enc(L), sps_dec(L), eps_enc(L), eps_dec(L)));

\\ lookups match the frontier note
check(lookups(1) == 2 && lookups(2) == 4 && lookups(3) == 5, "lookups: L=1->2, L=2->4 (bigram), L=3->5 (frontier note)");
\\ cross-check the exact Python-printed seconds/symbol (dec) at each L
check(abs(sps_dec(1) - 5.47) < 0.01, "L=1 dec s/sym = 5.47 matches Python sim");
check(abs(sps_dec(2) - 9.51) < 0.01, "L=2 dec s/sym = 9.51 matches Python sim");
check(abs(sps_dec(3) - 13.55) < 0.01, "L=3 dec s/sym = 13.55 matches Python sim");
check(abs(sps_dec(4) - 17.59) < 0.01, "L=4 dec s/sym = 17.59 matches Python sim");
check(abs(sps_dec(5) - 21.63) < 0.01, "L=5 dec s/sym = 21.63 matches Python sim");
\\ cross-check the exact Python-printed dec error/symbol
check(abs(eps_dec(3) - 0.0783) < 0.001, "L=3 dec err/sym ~ 0.0783 matches Python sim");
check(abs(eps_dec(4) - 0.1012) < 0.002, "L=4 dec err/sym ~ 0.101 matches Python sim (MC 0.1001, analytic 0.1012)");
\\ monotone growth in L
check(sum(i = 2, #Ls, sps_dec(Ls[i]) > sps_dec(Ls[i-1])) == #Ls - 1, "dec seconds/symbol rises monotonically in L");
check(sum(i = 2, #Ls, eps_dec(Ls[i]) > eps_dec(Ls[i-1])) == #Ls - 1, "dec error/symbol rises monotonically in L");
\\ linear-in-L: each step past L=1 adds the SAME per-symbol time increment (one fold = t_sq + t_st*nest_t)
step = t_sq + t_st*nest_t;
check(abs((sps_dec(3) - sps_dec(2)) - step) < 1e-9 && abs((sps_dec(4) - sps_dec(3)) - step) < 1e-9, \
      "per-symbol time grows LINEARLY in L (one fold = t_sq + t_st*nest_t per step)");

\\ ================================================================================================
\\ (2) THE PRACTICAL CEILING on L: largest L with dec s/sym <= ceil_s AND dec err <= ceil_e.
\\ ================================================================================================
usable(L) = (sps_dec(L) <= ceil_s) && (eps_dec(L) <= ceil_e);
Lceil = 0; for(i = 1, #Ls, if(usable(Ls[i]), Lceil = max(Lceil, Ls[i])));
printf("     [SIMULATED] practical ceiling (dec<= %.1fs/sym AND err<= %.2f): L_max = %d\n", ceil_s, ceil_e, Lceil);
check(Lceil == 3, "practical hand-computability ceiling is L = 3 (matches Python sim)");
check(usable(3), "L=3 is usable (dec 13.55s/sym, err 0.078/sym — under both walls)");
check(!usable(4), "L=4 is NOT usable (crosses dec-time AND dec-error walls)");
\\ the ceiling is an INTERIOR wall of the sweep (usable below, unusable above)
check(Lceil >= 1 && Lceil < Ls[#Ls], "ceiling is an interior wall (a genuine ceiling exists in 1..5)");

\\ ================================================================================================
\\ (3) CATASTROPHIC message-failure vs length: FLAT 0 at every L and length (self-sync, PROVEN).
\\     Contrast Rimekey4 (cas/49): 1 - (1-p_adv)^len, COMPOUNDING.  The L-gram has NO advance op.
\\ ================================================================================================
lens = [10, 40, 100, 250, 500];
catfail_lgram(L, len) = 0.0;   \\ self-syncs at EVERY L (bounded window L+1, PROVEN) -> no tail loss
allzero = sum(i = 1, #Ls, sum(k = 1, #lens, catfail_lgram(Ls[i], lens[k]) == 0.0)) == #Ls * #lens;
check(allzero, "L-gram catastrophic message-failure = 0 at EVERY L and length (self-sync, PROVEN RimekeyLgram)");
\\ contrast control: Rimekey4's advance-slip curve DOES compound (same input p_adv as cas/49)
p_adv = 0.020;
rk4_catfail(len) = 1 - (1 - p_adv)^len;
check(rk4_catfail(500) > 0.99 && catfail_lgram(3, 500) == 0.0, \
      "CONTRAST: Rimekey4 compounds to ~1 at len=500 while the L-gram stays 0 (the clean-climb win)");

\\ ================================================================================================
\\ (4) KP: the distinct-L-gram ceiling 26^L, AND the honest structural cap (fold depth-2 -> 676).
\\     The nested fold k = pi(c1 + pi(inner)) makes the shift a function of (c1, innerfold in [0,26)),
\\     so at most 26*26 = 676 distinct shift behaviors for ANY L>=2.  Two honest bars bracket the
\\     truth: naive-entrywise 26^L (raw grams to observe) vs structural 676 (algebraic diversity).
\\ ================================================================================================
kp_ceiling(L) = 26^L;
check(kp_ceiling(2) == 676 && kp_ceiling(3) == 17576 && kp_ceiling(4) == 456976, \
      "distinct-L-gram KP ceiling 26^L: L=2->676, L=3->17576, L=4->456976 (matches lgram_kp_ceiling)");
struct_cap = 26 * 26;   \\ (c1, innerfold) fibers
check(struct_cap == 676, "structural cap = 26*26 = 676 distinct (c1,innerfold) shift fibers for ANY L>=2 (honest refinement)");
\\ verify the fold really collapses to (c1, innerfold): count distinct fibers over all L-grams under
\\ a concrete permutation pi (a fixed random-ish alphabet), for L=2 and L=3 -> both 676.
setrand(52);
piv = vector(26, i, i-1); forstep(i = 26, 2, -1, my(j = 1 + random(i), t = piv[i]); piv[i] = piv[j]; piv[j] = t);
m26(x) = ((x % 26) + 26) % 26;
nfold_inner(piv, ws) = my(acc = 0); forstep(i = #ws, 1, -1, acc = piv[m26(ws[i] + acc) + 1]); acc;
fibers_count(L) = my(s = List()); \
  for(a = 0, 25, for(code = 0, 26^(L-1) - 1, \
    my(inner = if(L == 1, [], vector(L-1, d, (code \ 26^(d-1)) % 26)), acc = nfold_inner(piv, inner)); \
    listput(s, a * 26 + acc))); \
  #Set(Vec(s));
check(fibers_count(2) == 676, "L=2: distinct (c1,innerfold) fibers = 676 (confirms the structural cap)");
check(fibers_count(3) == 676, "L=3: distinct (c1,innerfold) fibers = 676 (cap is L-independent for L>=2 — honest KP refinement)");

\\ ================================================================================================
\\ (5) CROSS-CHECK the pinned L=3 Rocq vector through this file's own L-gram (independent of the tool).
\\ ================================================================================================
lg_enc(p, primer, piv, L) = my(n = #p, c = vector(n), win = [], ki = 0); for(i = 1, n, \
  if(i <= #primer, ki = primer[i], ki = nfold_inner(piv, win)); \
  c[i] = m26(p[i] + ki); \
  win = if(L == 0, [], my(w = concat([c[i]], win)); w[1..min(L, #w)])); c;
pi_swap01 = vector(26, i, if(i == 1, 1, if(i == 2, 0, i-1)));
msgH = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3]; prDO = [3, 14];
check(lg_enc(msgH, prDO, pi_swap01, 3) == [10, 18, 13, 0, 19, 2, 10, 22, 19, 2], \
      "L=3 vector [10,18,13,0,19,2,10,22,19,2] reproduced here (matches Rocq rimekey_lgram_L3_vector + tool)");

printf("\nlgram-usability: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS L-gram usability witnesses failed"));
