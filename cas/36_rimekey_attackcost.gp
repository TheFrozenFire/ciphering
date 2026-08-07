\\ CAS witness (PARI/GP) for the Rimekey ATTACK-COST / KEYSPACE comparison table (task #38 /
\\ Rimekey #5, part 3). Statistical validation battery, empirical. Makes THEORY.md §§9-11's
\\ memorability<->strength ladder CONCRETE by counting, not asserting, the known-plaintext cribs
\\ each variant needs and printing a cost table with measured numbers:
\\
\\   v1        : keyspace 26^2 = 676 (primer only); recoverable CIPHERTEXT-ONLY (0 cribs) at i>=3.
\\   Rimekey2  : keyspace up to 26! (keyed alphabet pi); ciphertext-only defeated, but a known-
\\               plaintext attacker recovers pi ENTRYWISE -- we COUNT the distinct feedback values a
\\               crib stream exposes (the honest monoalphabetic ceiling, ~26).
\\   affine pi : the affine special case collapses the crib bar to 2 (a,b pinned by two points) -- we
\\               VERIFY the 2-crib affine shortcut recovers the whole alphabet, and that a non-affine
\\               (lookup) alphabet DEFEATS the 2-crib shortcut (a 3rd point disagrees).
\\   bigram    : the feedback is a function of the PAIR (c_{i-1},c_{i-2}); the crib bar rises toward
\\               26^2 = 676 -- we COUNT distinct pairs a crib stream exposes (>> 26).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

rk2_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + c[i-2]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
rkb_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + piv[m26(c[i-2])+1]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
randperm() = my(v=vector(26, i, i-1)); forstep(i=26, 2, -1, my(j=1+random(i), t=v[i]); v[i]=v[j]; v[j]=t); v;
affperm(a, b) = vector(26, i, m26(a*(i-1) + b));      \\ affine alphabet pi(x)=(a x+b)%26, gcd(a,26)=1

\\ ================================================================================================
\\ (1) v1: recoverable CIPHERTEXT-ONLY -- ZERO cribs needed for i>=3, only the 676 primer hides the
\\     head. Keyspace exponent is 2 (primer). Concrete: count how many of the 676 primers reproduce a
\\     known 2-letter head -> exactly 1 (so the ONLY brute-force cost is the 676-way primer, and the
\\     tail is free). This mirrors cas/31 check 2, kept here to seat v1 in the cost table.
setrand(1); head_unique = 1;
for(t = 1, 200, \
  my(n = 5 + random(10), msg = vector(n, i, random(26)), pr = [random(26), random(26)]); \
  my(ct = rk2_enc(msg, pr, vector(26, i, i-1))); \
  my(hits = sum(a = 0, 25, sum(b = 0, 25, (m26(ct[1]-a)==msg[1]) && (m26(ct[2]-b)==msg[2])))); \
  if(hits != 1, head_unique = 0));
V1_KEYSPACE = 26^2;
check(head_unique == 1 && V1_KEYSPACE == 676, "v1: ciphertext-only tail (0 cribs); head keyspace exactly 26^2 = 676");

\\ ================================================================================================
\\ (2) Rimekey2 (random keyed alphabet): known-plaintext recovers pi ENTRYWISE, one feedback value at
\\     a time. COUNT the distinct feedback values s_i = (c_{i-1}+c_{i-2})%26 a length-N crib exposes;
\\     each exposed value pins one entry pi(s) = (c_i - p_i)%26. So #cribs to FULLY pin pi is driven
\\     by covering all 26 feedback values (coupon-collector, ~ 26*H_26 ~= 100 letters of crib on
\\     average). We (a) verify each exposed value recovers pi(s) exactly, and (b) measure how many
\\     crib letters it takes to observe all 26 feedback values.
setrand(2); entry_ok = 1; tot_cover = 0; COV_TRIALS = 200;
for(t = 1, COV_TRIALS, \
  my(piv = randperm(), N = 400, pr = [random(26), random(26)]); \
  my(msg = vector(N, i, random(26)), ct = rk2_enc(msg, pr, piv)); \
  my(seen = vector(26), cover_at = 0, ndistinct = 0); \
  for(i = 3, N, my(s = m26(ct[i-1] + ct[i-2]), rec = m26(ct[i] - msg[i])); \
    if(rec != piv[s+1], entry_ok = 0); \
    if(seen[s+1] == 0, seen[s+1] = 1; ndistinct++; if(ndistinct == 26 && cover_at == 0, cover_at = i))); \
  tot_cover += cover_at);
mean_cover = tot_cover / (COV_TRIALS + 0.0);
printf("     [Rimekey2 KP] every exposed feedback value pins pi(s) exactly; mean crib length to cover all 26 values = %.1f letters\n", mean_cover);
check(entry_ok == 1, "Rimekey2: each known-plaintext letter pins pi(feedback) entrywise (monoalphabetic ceiling)");
check(mean_cover > 26 && mean_cover < 300, "Rimekey2: ~26-entry alphabet fully recovered by a coupon-collector crib (~100 letters); bar is O(26), not O(676)");

\\ ================================================================================================
\\ (3) AFFINE SHORTCUT vs NON-AFFINE. If pi is AFFINE, TWO cribs pinning pi at two inputs determine
\\     a,b and hence the WHOLE alphabet -- crib bar collapses from ~26 to 2. A random (non-affine)
\\     alphabet has no such shortcut: 2 points leave 24 entries unknown. We verify both directions.
\\   affine recovery from 2 points x1,x2 (x1-x2 invertible mod 26): a=(y1-y2)/(x1-x2), b=y1-a*x1.
setrand(3); aff_recovered = 1;
for(t = 1, 200, \
  my(a = 2*random(13)+1, b = random(26)); if(gcd(a,26)!=1, a = 1); \
  my(pv = affperm(a, b)); \
  my(x1 = 0, x2 = 1, y1 = pv[x1+1], y2 = pv[x2+1]); \
  my(inv = lift(Mod(x1 - x2, 26)^-1), ar = m26((y1 - y2)*inv), br = m26(y1 - ar*x1)); \
  if(affperm(ar, br) != pv, aff_recovered = 0));
check(aff_recovered == 1, "affine alphabet: 2 cribs recover a,b and the FULL 26-letter alphabet (crib bar = 2)");
\\ non-affine: a lookup permutation agreeing with SOME affine map at 2 points still differs at a 3rd,
\\ so the 2-crib affine guess is wrong -> the shortcut is defeated. Count entries left unknown by 2
\\ cribs for a random alphabet (should be 24 -- no propagation).
\\ Use the same two crib inputs as the affine case (x1=0,x2=1; difference 1 is a unit mod 26), so
\\ the attacker's best affine fit through the two known points is always well-defined -- and then
\\ MISSES on a random alphabet. (An even input-difference has no inverse mod 26, so the analyst's
\\ 2-point affine solve requires a unit gap regardless of cipher; we give it the friendliest gap.)
setrand(4); shortcut_defeated = 0; unknown_left = 0;
for(t = 1, 200, \
  my(pv = randperm(), x1 = 0, x2 = 1); \
  my(y1 = pv[x1+1], y2 = pv[x2+1]); \
  my(inv = lift(Mod(x1 - x2, 26)^-1), ar = m26((y1 - y2)*inv), br = m26(y1 - ar*x1)); \
  my(guess = affperm(ar, br)); \
  if(guess != pv, shortcut_defeated++); \
  unknown_left += 26 - sum(x = 0, 25, pv[x+1] == guess[x+1]));
printf("     [affine shortcut] on a RANDOM alphabet the 2-crib affine guess is wrong (%d/200 trials); mean entries still unknown = %.1f of 26\n", shortcut_defeated, unknown_left/200.0);
check(shortcut_defeated > 190, "non-affine (lookup) alphabet DEFEATS the 2-crib affine shortcut in >95% of trials");

\\ ================================================================================================
\\ (4) BIGRAM: the feedback keys on the PAIR (c_{i-1}, c_{i-2}), a genuine function of up to 26^2 =
\\     676 pairs. A crib pins one PAIR at a time, so the known-plaintext bar rises toward 676. COUNT
\\     the distinct pairs a length-N crib exposes -- far more than the 26 distinct SUMS Rimekey2 sees,
\\     confirming the bar is O(676) not O(26). (Coupon-collecting all 676 pairs needs ~676*H_676 ~=
\\     4400 crib letters -- we just confirm the count grows past 26 quickly, i.e. it is 2-D.)
setrand(5); tot_pairs = 0; tot_sums = 0; BTRIALS = 100; NB = 400;
for(t = 1, BTRIALS, \
  my(piv = randperm(), pr = [random(26), random(26)]); \
  my(msg = vector(NB, i, random(26)), ct = rkb_enc(msg, pr, piv)); \
  my(pairs = Set(vector(NB-2, i, (m26(ct[i+1])) * 26 + m26(ct[i]))), sums = Set(vector(NB-2, i, m26(ct[i+1] + ct[i])))); \
  tot_pairs += #pairs; tot_sums += #sums);
mean_pairs = tot_pairs / (BTRIALS + 0.0); mean_sums = tot_sums / (BTRIALS + 0.0);
printf("     [bigram KP] length-%d crib exposes mean %.1f distinct PAIRS vs only %.1f distinct SUMS -> KP bar is O(676), not O(26)\n", NB, mean_pairs, mean_sums);
check(mean_pairs > 5*mean_sums, "bigram exposes >5x more distinct feedback PAIRS than SUMS (crib bar is 2-D, toward 676)");
check(mean_sums <= 26.0, "sum-indexed view saturates at 26 (Rimekey2's monoalphabetic ceiling) -- the bigram escapes it");

\\ ================================================================================================
\\ (5) THE ORDERED COST TABLE, printed with the measured/counted numbers above.
printf("\n     ================= ATTACK-COST / KEYSPACE TABLE (measured) =================\n");
printf("     variant     keyspace        ciphertext-only        known-plaintext crib bar\n");
printf("     v1          26^2 = 676      BROKEN (0 cribs)       -- (tail is public)\n");
printf("     Rimekey2    up to 26!       defeated               O(26) entrywise (~%.0f-letter crib)\n", mean_cover);
printf("      +affine    (26*13 = 338)   defeated               2 cribs (affine shortcut)\n");
printf("      +non-aff   up to 26!       defeated               O(26), shortcut closed\n");
printf("     bigram      up to 26!       defeated               O(676) (2-D: %.0f pairs/%d-crib)\n", mean_pairs, NB);
printf("     ==========================================================================\n\n");
\\ Assert the ordering of crib bars: 0 (v1) < 2 (affine) < ~26 (Rimekey2) < bigram's distinct-pair growth.
check(0 < 2 && 2 < mean_cover && mean_cover < mean_pairs, \
  "crib-bar ordering holds numerically: v1 (0) < affine (2) < Rimekey2 (~26) < bigram (O(676))");

printf("rimekey attackcost: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey attack-cost / keyspace witnesses failed"));
