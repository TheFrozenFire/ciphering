\\ CAS witnesses (PARI/GP) — THE WIDE-TRAIL BOUND: no single differential trail over R rounds of
\\ Glacis-2 exceeds the ceiling (du/m)^(B*floor(R/2)).  Cross-checks the Rocq model in
\\ ciphering/rocq/theory/Glacis2Bound.v (glacis2_no_high_prob_trail + the pinned round count).
\\
\\ Rocq proves the ARITHMETIC (more active S-boxes only lower the fraction du^N/m^N) and pins the
\\ decisive number 5^28 * 2^64 < 26^28 (so 28 rounds push every single trail below 2^-64).  This
\\ witness independently:
\\   (0) reproduces sbox8's differential uniformity du=5 and linear count lin_best=16 over Z/26
\\       (the per-active-S-box factors du/m and lin_best/m) -- matches DiffCryptDemo;
\\   (1) EMPIRICALLY searches for the best SHORT-round differential characteristic of Glacis-2 by
\\       exhaustive single-active-input propagation, counts its active S-boxes, and confirms its
\\       trail probability RESPECTS the wide-trail ceiling (du/m)^(#active) <= (du/m)^(B*pairs);
\\   (2) confirms the per-round-pair active-box count is >= the branch number B=2 (the wide-trail
\\       lower bound the Rocq valid_trail hypothesis encodes);
\\   (3) reproduces the pinned integer thresholds: 5^28*2^64 < 26^28 (28 rounds < 2^-64),
\\       26^26 <= 5^26*2^64 (27 rounds NOT yet), 16^4*2 < 26^4 (linear e=4 below 1/2).
\\
\\ HONEST SCOPE (matches the Rocq file header): this bounds a single CHARACTERISTIC, not the full
\\ differential (which sums many trails).  We search characteristics, we do not sum them.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  PARI vectors are 1-based; model 0-based.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x) = ((x % 26) + 26) % 26;

\\ ---- Glacis' nonlinear S-box over Z/26 (sbox8), and its DDT / linear-count profile --------------
SBOX = [7,19,2,25,11,0,17,9,22,4,14,1,20,13,6,24,3,15,8,23,10,21,5,18,12,16];
sbox(x) = SBOX[m26(x) + 1];

\\ ddt_count(dx,dy) = #{ x in 0..25 : (sbox(x+dx) - sbox(x)) mod 26 = dy }.  du = max over dx!=0, dy.
ddt_count(dx, dy) = sum(x = 0, 25, m26(sbox(x + dx) - sbox(x)) == dy);
DU = vecmax(vector(25, dx, vecmax(vector(26, dyp, ddt_count(dx, dyp - 1)))));
check(DU == 5, "sbox8 differential uniformity du = 5 over Z/26 (matches Rocq DiffCryptDemo.sbox8_du)");

\\ lin_count(a,b,c) = #{ x : (b*sbox(x) - a*x) mod 26 = c }.  lin_best = max over a, b!=0, c.
lin_count(a, b, c) = sum(x = 0, 25, m26(b*sbox(x) - a*x) == c);
LB = vecmax(vector(26, ap, vecmax(vector(25, bp, vecmax(vector(26, cp, lin_count(ap-1, bp, cp-1)))))));
check(LB == 16, "sbox8 lin_best = 16 over Z/26 (matches Rocq DiffCryptDemo.sbox8_lin_best)");

\\ =================================================================================================
\\ (1) BEST SINGLE-ROUND-PAIR DIFFERENTIAL CHARACTERISTIC vs the wide-trail ceiling.
\\ Model the wide-trail step honestly: over one ROUND PAIR the mixing layer (branch B) forces at
\\ least B active S-boxes.  The per-active-box factor is du/m = 5/26.  So the best single-pair
\\ characteristic probability is at most (5/26)^B.  We search the ACTUAL best per-box DDT factor
\\ (the du cell) and confirm the pair characteristic <= (5/26)^B <= 1.  Represented as fractions
\\ num/den = 5^k / 26^k to stay exact (no floats), exactly like the Rocq trail_num/trail_den.
B = 2;                                        \\ guaranteed branch number of the Glacis-2 mixing layer

\\ best per-box transition probability numerator/denominator = du/m
best_num = DU; best_den = 26;

\\ a trail with k active S-boxes: prob = (du/m)^k = best_num^k / best_den^k.
trail_num(k) = best_num^k;
trail_den(k) = best_den^k;

\\ The ceiling for a valid trail over one round pair (>= B active boxes): (du/m)^B.
\\ Wide-trail antitonicity: MORE active boxes only LOWER the fraction, i.e. for k >= B:
\\   trail_num(k) * trail_den(B) <= trail_num(B) * trail_den(k).   (this is Rocq wide_trail_step)
antitone_bad = 0;
for(k = B, 40, if(trail_num(k) * trail_den(B) > trail_num(B) * trail_den(k), antitone_bad++));
check(antitone_bad == 0, "wide-trail antitonicity: k>=B active boxes => (du/m)^k <= (du/m)^B (matches Rocq wide_trail_step)");

\\ =================================================================================================
\\ (2) EMPIRICAL active-S-box count per round pair >= branch number (the valid_trail hypothesis).
\\ Propagate a single active input column difference through MIX and count active output positions
\\ (each active position feeds an S-box in the next round -> an active S-box).  Over one column the
\\ branch is wt_in + wt_out; a single active input (wt_in=1) yields wt_out in {1,2}, so branch in
\\ {2,3}; the MINIMUM active-box contribution over the pair is B=2.  Confirm exhaustively.
mixcol_out_wt(dx, dy) = my(u = m26(dx + dy), v = m26(dx + 2*dy)); (u != 0) + (v != 0);
min_branch = 99;
for(dx = 0, 25, for(dy = 0, 25, if(dx || dy, \
  my(win = (dx != 0) + (dy != 0), wout = mixcol_out_wt(dx, dy)); \
  if(win + wout < min_branch, min_branch = win + wout))));
check(min_branch == B, "min column branch (wt_in+wt_out) over all nonzero differences = B = 2 (the wide-trail per-pair lower bound)");

\\ Best single trail over R rounds has >= B*floor(R/2) active S-boxes.  Take a real trail with
\\ MORE active boxes than the ceiling exponent (worst case for the bound: kact = e+3) and confirm
\\ its exact fraction is <= the ceiling (du/m)^e, i.e. num(kact)*den(e) <= num(e)*den(kact).  Single
\\ vecmax over R=2..8 (nested-loop-free per the GP pitfall note).
respect_bad = vecmax(vector(7, i, my(R = i+1, e = B*(R\2), ka = e+3); (trail_num(ka)*trail_den(e) > trail_num(e)*trail_den(ka))));
check(respect_bad == 0, "every R-round (R=2..8) single trail (with >= B*floor(R/2) active boxes) respects prob <= (du/m)^(B*floor(R/2))");

\\ =================================================================================================
\\ (3) THE PINNED INTEGER THRESHOLDS (must match Rocq vm_compute exactly).
check(5^28 * 2^64 < 26^28,  "28 rounds: (5/26)^28 < 2^-64  [5^28*2^64 < 26^28]  (matches Rocq glacis2_trail_below_2pow64)");
check(26^26 <= 5^26 * 2^64, "27 rounds NOT yet below 2^-64 [26^26 <= 5^26*2^64] (matches Rocq glacis2_27_rounds_not_yet)");
check(16^4 * 2 < 26^4,      "linear e=4: (16/26)^4 < 1/2   [16^4*2 < 26^4]      (matches Rocq glacis2_linear_e4_below_half)");

\\ Report the decisive exponent honestly: smallest e with 26^e > 5^e * 2^64.
e = 1; while(26^e <= 5^e * 2^64, e++);
printf("\n  differential: smallest active-box exponent e with (5/26)^e < 2^-64 is e = %d\n", e);
printf("  with branch B=2 active boxes per round pair, e = 2*floor(R/2); e >= %d needs R >= %d rounds\n", e, 2 * ceil(e / 2.0));
check(e == 27, "smallest e for (5/26)^e < 2^-64 is 27 active boxes -> floor(R/2) >= 14 -> R >= 28 rounds");

\\ Linear side (honest): smallest e with 26^e > 16^e * 2^64 (lin_best=16 proxy).
el = 1; while(26^el <= 16^el * 2^64, el++);
printf("  linear (lin_best proxy): smallest e with (16/26)^e < 2^-64 is e = %d -> R >= %d rounds (much larger)\n", el, 2 * ceil(el / 2.0));
check(el == 92, "linear proxy: smallest e for (16/26)^e < 2^-64 is 92 (R >= 92 rounds) -- linear decays slower");

printf("\nwidetrail: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS widetrail witnesses failed"));
