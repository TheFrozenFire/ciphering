\\ CAS witness (PARI/GP) for Rimekey4Attack — the nonlinear (swap) Rimekey4 UNWINDS (task #16 /
\\ Rimekey #16).  Cross-confirms rocq/theory/Rimekey4Attack.v: the swap update advances the strip by
\\ a transposition of cells (s, s+1) keyed on the PUBLIC feedback s (NOT the secret read-off k), so
\\ the WHOLE transposition schedule is ciphertext-derived.  An attacker replays it keyless and each
\\ crib reads one entry of the fixed STARTING alphabet at a public index => cribs pool ENTRYWISE into
\\ the 26-entry starting table (ceiling 26, coupon-collector mean ~101 letters), the SAME bar as
\\ Rimekey2 — NOT the 677 placeholder.  Model matches Rimekey4.v exactly (alph 1-indexed: alph[x+1]).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- exact mirror of the swap family (id-alph start optional; general keyed start alph0) --------
\\ alph is a length-26 vector of residues; lookup(alph, s) = alph[s+1]; swap cells at (s, s+1) mod 26.
lookup(alph, s) = alph[m26(s) + 1];
adv_swap(s, alph) = my(a = alph, i = m26(s) + 1, j = m26(s + 1) + 1, t); \
  t = a[i]; a[i] = a[j]; a[j] = t; a;

\\ enc: prev2/prev1 start 0; primer supplies s=k until exhausted, then s=(prev1+prev2), k=lookup.
rk4_swap_enc(p, primer, alph0) = my(n = #p, c = vector(n), alph = alph0, p2 = 0, p1 = 0, s, k, pr = primer); \
  for(i = 1, n, \
    if(#pr >= i, s = pr[i]; k = pr[i], \
       s = m26(p1 + p2); k = lookup(alph, s)); \
    c[i] = m26(p[i] + k); \
    if(#pr < i, alph = adv_swap(s, alph)); \
    p2 = p1; p1 = c[i]); \
  c;

\\ ---- the ATTACK: replay the PUBLIC transposition schedule from ciphertext + primer ALONE, tracking
\\ perm[x] = original starting-table index whose value sits at current index x (1-indexed).  At each
\\ interior crib, alph_i[s] = alph0[ perm[s] ], and the crib gives (c_i - p_i) mod 26 = alph_i[s].
\\ So recovered[ perm[s] ] = (c_i - p_i) mod 26 — one entry of the STARTING alphabet, public index.
attack_recover(p, c, primer, plen) = my(n = #c, perm = vector(26, x, x - 1), p2 = 0, p1 = 0, s, rec = vector(26, x, -1), oi); \
  for(i = 1, n, \
    if(i <= plen, s = primer[i], \
       s = m26(p1 + p2); \
       oi = perm[m26(s) + 1]; \
       rec[oi + 1] = m26(c[i] - p[i]); \
       my(a = m26(s) + 1, b = m26(s + 1) + 1, t); t = perm[a]; perm[a] = perm[b]; perm[b] = t); \
    p2 = p1; p1 = c[i]); \
  rec;

\\ ---- cribs-to-full-recovery: how many interior letters until all 26 starting entries covered -----
cribs_to_full(p, c, primer, plen) = my(n = #c, perm = vector(26, x, x - 1), p2 = 0, p1 = 0, s, cov = vector(26, x, 0), got = 0, cribs = 0, a, b, t, oi); \
  for(i = 1, n, \
    if(i <= plen, s = primer[i], \
       cribs++; \
       s = m26(p1 + p2); \
       oi = perm[m26(s) + 1]; \
       if(cov[oi + 1] == 0, cov[oi + 1] = 1; got++); \
       a = m26(s) + 1; b = m26(s + 1) + 1; t = perm[a]; perm[a] = perm[b]; perm[b] = t; \
       if(got == 26 && cribs_to_full_ans == 0, cribs_to_full_ans = cribs)); \
    p2 = p1; p1 = c[i]); \
  cribs_to_full_ans;

\\ ================================ PROBES ========================================================

\\ (1) Test-vector crosswalk with Rimekey4.rk4_swap_test_vector_ct (primer DO=[3,14], HELLO, id start).
idalph = vector(26, x, x - 1);
primerDO = [3, 14];
HELLO = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3];
ctH = rk4_swap_enc(HELLO, primerDO, idalph);
check(ctH == [10, 18, 13, 16, 16, 1, 5, 24, 15, 16], "swap ct HELLO matches Rocq rk4_swap_test_vector_ct");

\\ (2) The crib at the first interior position (i=3, 0-based 2) reads the starting-table entry at the
\\ public feedback s2 = (c[2]+c[1]) mod 26 — matches Rocq rk4_swap_crib_reads_alph0_entry.
s2 = m26(ctH[2] + ctH[1]);
check(m26(ctH[3] - HELLO[3]) == lookup(idalph, s2), "crib reads starting-alph entry at public s2 (Rocq crib lemma)");

\\ (3) SCALE: random keyed starting alphabet + random primer + random message.  The keyless attack
\\ replay recovers EVERY covered entry of the true starting alphabet.  0 mismatches over trials.
setrand(20260807);
mism = 0; trials = 2000; L = 200;
for(t = 1, trials, \
  alph0 = vector(26, x, x - 1); alph0 = vecextract(alph0, Vecsmall(numtoperm(26, random(26!)))); \
  primer = [random(26), random(26)]; \
  msg = vector(L, x, random(26)); \
  ct = rk4_swap_enc(msg, primer, alph0); \
  rec = attack_recover(msg, ct, primer, 2); \
  for(x = 1, 26, if(rec[x] >= 0 && rec[x] != alph0[x], mism++)); \
  );
check(mism == 0, "keyless replay recovers true starting alphabet entrywise (0 mismatches / 2000 trials)");

\\ (4) Coupon-collector cribs-to-FULL-recovery: mean and ceiling.  Ceiling is 26 distinct entries;
\\ the mean number of LETTERS to cover all 26 is ~101 (coupon collector on 26), NOT 677.
setrand(424242);
tot = 0; cnt = 0; worst = 0; Lc = 800;
for(t = 1, 1500, \
  alph0 = vecextract(vector(26, x, x - 1), Vecsmall(numtoperm(26, random(26!)))); \
  primer = [random(26), random(26)]; \
  msg = vector(Lc, x, random(26)); \
  ct = rk4_swap_enc(msg, primer, alph0); \
  cribs_to_full_ans = 0; \
  nfull = cribs_to_full(msg, ct, primer, 2); \
  if(nfull > 0, tot += nfull; cnt++; if(nfull > worst, worst = nfull)); \
  );
meanc = tot / cnt;
printf("  cribs-to-full-recovery: mean = %.1f letters, worst = %d, ceiling(distinct entries) = 26\n", meanc * 1.0, worst);
check(meanc > 60 && meanc < 160, "coupon-collector mean cribs-to-full-recovery ~101 letters (NOT 677)");
check(worst < 677, "worst-case cribs-to-full-recovery well below the 677 placeholder");

\\ (5) HONEST CONTRAST: recovered starting alphabet -> full keyless decryption reproduces plaintext.
setrand(9);
decfail = 0;
for(t = 1, 500, \
  alph0 = vecextract(vector(26, x, x - 1), Vecsmall(numtoperm(26, random(26!)))); \
  primer = [random(26), random(26)]; \
  msg = vector(300, x, random(26)); \
  ct = rk4_swap_enc(msg, primer, alph0); \
  alph = alph0; p2 = 0; p1 = 0; rec = vector(#ct); \
  for(i = 1, #ct, \
    if(i <= 2, s = primer[i]; k = primer[i], s = m26(p1 + p2); k = lookup(alph, s)); \
    rec[i] = m26(ct[i] - k); \
    if(i > 2, alph = adv_swap(s, alph)); \
    p2 = p1; p1 = ct[i]); \
  if(rec != msg, decfail++); \
  );
check(decfail == 0, "keyless-schedule replay with recovered starting alphabet = plaintext (0 fails / 500)");

printf("\n%d ok, %d fail\n", ok, fail);
if(fail > 0, error("cas/53_rimekey4_attack: FAILURES above"));
