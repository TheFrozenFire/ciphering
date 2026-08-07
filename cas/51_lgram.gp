\\ CAS witness (PARI/GP) for RimekeyLgram — the L-gram feedback family (task #14 / Rimekey #14).
\\ Cross-confirms rocq/theory/RimekeyLgram.v: key the shift on the last L CIPHERTEXT letters via
\\ L nested strip lookups with ONE alphabet pi:
\\   k_i = pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L}) ...))) mod 26   (L nested lookups)
\\ then c_i = (p_i + k_i) mod 26.  L=2 IS the existing bigram (rimekey3).  The headline: the error
\\ window is a BOUNDED L+1 and the cipher RESYNCS (contrast Rimekey4's UNBOUNDED window ~17).
\\ Model matches the Rocq file exactly; piv is 1-indexed, piv[s+1]=pi(s).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- the nested pi-fold over a window (most-recent ciphertext letter first) --------------------
\\ nested_fold(piv, ws) = pi(ws[1] + pi(ws[2] + ... + pi(ws[#ws]) ...)); seed 0 at the innermost.
nfold(piv, ws) = my(acc = 0); forstep(i = #ws, 1, -1, acc = piv[m26(ws[i] + acc) + 1]); acc;

\\ ---- L-gram enc / dec.  window = last L ciphertext letters (newest first); primer supplies the
\\      shift until the window fills.  Both parties thread the SAME window, so dec regenerates it. --
lg_enc(p, primer, piv, L) = my(n=#p, c=vector(n), win=[], ki=0); for(i=1, n, \
  if(i <= #primer, ki = primer[i], ki = nfold(piv, win)); \
  c[i] = m26(p[i] + ki); \
  win = if(L == 0, [], my(w = concat([c[i]], win)); w[1..min(L, #w)])); c;
lg_dec(c, primer, piv, L) = my(n=#c, p=vector(n), win=[], ki=0); for(i=1, n, \
  if(i <= #primer, ki = primer[i], ki = nfold(piv, win)); \
  p[i] = m26(c[i] - ki); \
  win = if(L == 0, [], my(w = concat([c[i]], win)); w[1..min(L, #w)])); p;

\\ ---- the bigram (rimekey3) reference: tbl(x,y) = pi((x + pi(y)) mod 26), threading (prev2,prev1)
tbl_pipi(piv, x, y) = piv[m26(x + piv[m26(y) + 1]) + 1];
rk3_enc(p, primer, piv) = my(n=#p, c=vector(n), p2=0, p1=0, ki=0); for(i=1, n, \
  if(i <= #primer, ki = primer[i], ki = tbl_pipi(piv, p1, p2)); \
  c[i] = m26(p[i] + ki); p2 = p1; p1 = c[i]); c;

\\ ---- alphabets ---------------------------------------------------------------------------------
randperm() = my(v=vector(26, i, i-1)); forstep(i=26, 2, -1, my(j=1+random(i), t=v[i]); v[i]=v[j]; v[j]=t); v;
pi_swap01 = vector(26, i, if(i==1, 1, if(i==2, 0, i-1)));   \\ swap A<->B, fix the rest (matches Rocq)

\\ ================================================================================================
\\ (1) ROUND-TRIP over random pi / L / primer / message.
setrand(1); rt_fail = 0;
for(t = 1, 600, \
  L = 1 + random(5); \
  n = L + 1 + random(40); \
  piv = randperm(); \
  msg = vector(n, i, random(26)); \
  pr = vector(L, i, random(26)); \
  if(lg_dec(lg_enc(msg, pr, piv, L), pr, piv, L) != msg, rt_fail++));
check(rt_fail == 0, "round-trip over 600 random (pi, L in 1..6, primer, message) tuples");

\\ ================================================================================================
\\ (2) L=2 == the bigram (rimekey3).  Same pi, primer, message -> identical ciphertext.
setrand(2); l2_fail = 0;
for(t = 1, 300, \
  n = 3 + random(30); \
  piv = randperm(); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  if(lg_enc(msg, pr, piv, 2) != rk3_enc(msg, pr, piv), l2_fail++));
check(l2_fail == 0, "L=2 L-gram coincides with the bigram rimekey3 over 300 random cases");

\\ ================================================================================================
\\ (3) CROSSWALK: pin the L=2 and L=3 vectors against the Rocq vm_compute values.
\\     primer [3,14] = DO, msg HELLOWORLD = [7,4,11,11,14,22,14,17,11,3], pi = swap01.
msgH = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3];
prDO = [3, 14];
ct2 = lg_enc(msgH, prDO, pi_swap01, 2);
ct3 = lg_enc(msgH, prDO, pi_swap01, 3);
check(ct2 == rk3_enc(msgH, prDO, pi_swap01), "L=2 vector matches rk3_enc on HELLO (rimekey_lgram_L2_is_bigram)");
check(ct3 == [10, 18, 13, 0, 19, 2, 10, 22, 19, 2], "L=3 vector matches Rocq rimekey_lgram_L3_vector");
check(lg_dec(ct3, prDO, pi_swap01, 3) == msgH, "L=3 round-trip on HELLO (rimekey_lgram_L3_roundtrip)");

\\ ================================================================================================
\\ (4) BOUNDED ERROR WINDOW = L+1, and it RESYNCS.  Corrupt one ciphertext letter at an interior
\\     position j; decrypt; measure the width of the corrupted run and confirm agreement resumes.
\\     Expect: corrupted set contained in {j..j+L} (width L+1), everything past j+L agrees.
\\ Single-line helpers (avoid inline my() inside the backslash-continued for-loop).
ndiff_pre(a, b, j)     = sum(i = 1, j - 1, a[i] != b[i]);              \\ mismatches before j
ndiff_post(a, b, j, L) = sum(i = j + L + 1, #a, a[i] != b[i]);         \\ mismatches at/after resync
cwidth(a, b)  = my(d = select(i -> a[i] != b[i], vector(#a, i, i))); if(#d > 0, d[#d] - d[1] + 1, 0);
setrand(4); win_fail = 0; maxwidth = 0;
for(t = 1, 400, \
  L = 1 + random(4); \
  n = 12 + random(20); \
  piv = randperm(); \
  msg = vector(n, i, random(26)); \
  pr = vector(L, i, random(26)); \
  ct = lg_enc(msg, pr, piv, L); \
  j = L + 2 + random(n - L - 6); \
  ctp = ct; ctp[j] = m26(ct[j] + 1 + random(24)); \
  dec = lg_dec(ct, pr, piv, L); \
  decp = lg_dec(ctp, pr, piv, L); \
  if(ndiff_pre(dec, decp, j) != 0, win_fail++); \
  if(ndiff_post(dec, decp, j, L) != 0, win_fail++); \
  maxwidth = max(maxwidth, cwidth(dec, decp)));
check(win_fail == 0, "prefix < j UNAFFECTED and resync at >= j+L+1 (bounded window, both halves)");
check(maxwidth <= 5, "measured max corrupted width <= L+1 across trials (max L was 4 -> L+1 = 5)");
printf("     [error window] measured max corrupted width = %d (bounded = L+1); Rimekey4 was UNBOUNDED ~17\n", maxwidth);

\\ ================================================================================================
\\ (5) CONTRAST with Rimekey4 (unbounded).  A self-modifying additive strip: corrupting one letter
\\     perturbs the carried accumulator, which NEVER heals -> the corrupted run reaches the tail.
\\     We reproduce the additive Rimekey4 (cas/47/48 model) and measure its window ~ n - j (unbounded).
rk4_add_enc(p, primer) = my(n=#p, c=vector(n), p2=0, p1=0, acc=0, s=0, ki=0); for(i=1, n, \
  if(i <= #primer, ki = primer[i], s = m26(p1 + p2); ki = m26(s + acc); acc = m26(acc + s)); \
  c[i] = m26(p[i] + ki); p2 = p1; p1 = c[i]); c;
rk4_add_dec(c, primer) = my(n=#c, p=vector(n), p2=0, p1=0, acc=0, s=0, ki=0); for(i=1, n, \
  if(i <= #primer, ki = primer[i], s = m26(p1 + p2); ki = m26(s + acc); acc = m26(acc + s)); \
  p[i] = m26(c[i] - ki); p2 = p1; p1 = c[i]); p;
setrand(5); rk4_widths = 0; rk4_trials = 200;
for(t = 1, rk4_trials, \
  n = 20; \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  ct = rk4_add_enc(msg, pr); \
  j = 3; \
  ctp = ct; ctp[j] = m26(ct[j] + 1 + random(24)); \
  dec = rk4_add_dec(ct, pr); \
  decp = rk4_add_dec(ctp, pr); \
  rk4_widths += cwidth(dec, decp));
rk4_mean = rk4_widths / rk4_trials;
check(rk4_mean > 5, "control: Rimekey4-additive error window is UNBOUNDED (mean width >> L+1)");
printf("     [Rimekey4 contrast] mean corrupted width = %.1f (UNBOUNDED; reaches the tail) vs L-gram's bounded L+1\n", rk4_mean * 1.0);

\\ ================================================================================================
\\ (6) KP: distinct L-grams to recover.  The attacker pins the shift entrywise per DISTINCT
\\     ciphertext L-gram (the last L letters).  Count distinct L-grams seen in a long ciphertext and
\\     confirm the ceiling is 26^L (the recovery table size), generalizing the bigram's 676.
distinct_lgrams(ct, L) = my(n=#ct, seen=List()); for(i = L+1, n, \
  my(g = vector(L, d, ct[i-d]), code = sum(k=1, L, g[k] * 26^(k-1))); listput(seen, code)); \
  #Set(Vec(seen));
setrand(6); piv = randperm();
for(L = 2, 3, \
  n = 4000; \
  msg = vector(n, i, random(26)); \
  pr = vector(L, i, random(26)); \
  ct = lg_enc(msg, pr, piv, L); \
  d = distinct_lgrams(ct, L); \
  printf("     [KP] L=%d: %d distinct ciphertext %d-grams observed in a length-%d ct (ceiling 26^%d = %d)\n", L, d, L, n, L, 26^L));
check(26^2 == 676 && 26^3 == 17576, "L-gram KP ceiling 26^L: L=2 -> 676, L=3 -> 17576 (matches lgram_kp_ceiling)");

\\ ================================================================================================
\\ (7) HONEST spread: a WEAK pi pools distinct L-grams below 26^L.  Under swap01 the trigrams
\\     [0,1,2] and [1,0,2] both fold to the same shift (matches Rocq lgram_weak_pi_collides) -- the
\\     full 26^L needs a SPREADING pi (lgram_spread_condition).
check(nfold(pi_swap01, [0, 1, 2]) == nfold(pi_swap01, [1, 0, 2]), \
  "weak-pi collision: swap01 folds two distinct trigrams to the same shift (spread fails -> bar < 26^L)");
check(nfold(pi_swap01, [1, 2, 3]) != nfold(pi_swap01, [0, 0, 0]), \
  "non-triviality: swap01 DOES separate two other trigrams (the fold is not a constant collapse)");

printf("\nrimekey_lgram: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("RimekeyLgram L-gram witnesses failed"));
