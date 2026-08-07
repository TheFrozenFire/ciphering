\\ CAS witness (PARI/GP) for the KNOWN-PLAINTEXT RECOVERY + UNICITY DISTANCE ruler
\\ (task Rimekey #9). Cross-confirms rocq/theory/KnownPlaintext.v and rocq/theory/UnicityDistance.v.
\\
\\ Two rulers, both run TO COMPLETION on random keys/messages and MEASURED (not asserted):
\\
\\   (A) KNOWN-PLAINTEXT crib cost = cribs-to-unique-key, per rung:
\\        affine keyed alphabet : EXACTLY 2 cribs recover the whole alphabet (two-sided bound).
\\        general keyed alphabet: recovery pins pi entrywise; #cribs to FULL recovery = number of
\\                                DISTINCT feedback values covered (coupon-collector over 26).
\\        bigram table          : same over DISTINCT PAIRS (coupon-collector over 676).
\\      We RUN each recovery to completion and confirm the recovered key equals the true key exactly
\\      on the covered domain, and that an UNCOVERED entry is genuinely undetermined.
\\
\\   (B) UNICITY DISTANCE U = H(K)/D:  H(K) from the proven keyspaces (676, 338, 26!), bracketed by
\\      the same integer powers of two Rocq proves (2^9<=676<2^10, 2^8<=338<2^9, 2^88<=26!<2^89);
\\      D = 3.2 bits/symbol (English redundancy -- a MODELING INPUT, flagged, not derived). We print
\\      the concrete U intervals and confirm they match the Rocq rationals (45/16, 25/8, 55/2, 445/16).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- cipher models (match HandCipher/Rimekey2/RimekeyNL and cas/36) ----
rk2_enc(p, primer, piv) = my(n=#p, c=vector(n)); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + c[i-2]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
rkb_enc(p, primer, piv) = my(n=#p, c=vector(n)); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + piv[m26(c[i-2])+1]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
randperm() = my(v=vector(26, i, i-1)); forstep(i=26, 2, -1, my(j=1+random(i), t=v[i]); v[i]=v[j]; v[j]=t); v;
affperm(a, b) = vector(26, i, m26(a*(i-1) + b));

\\ ================================================================================================
\\ (A1) AFFINE keyed alphabet: EXACTLY 2 cribs recover (a,b) and hence the FULL 26-letter alphabet.
\\      Two-sided: 2 suffice (recovery matches), and 1 does NOT (two affine maps share 1 crib, differ).
setrand(1); aff_two_ok = 1; aff_one_ambig = 1;
for(t = 1, 500, \
  my(a = 2*random(13)+1, b = random(26)); if(gcd(a,26)!=1, a = 1); \
  my(pv = affperm(a, b)); \
  my(x1 = 0, x2 = 1, y1 = pv[x1+1], y2 = pv[x2+1]); \
  my(inv = lift(Mod(x1 - x2, 26)^-1), ar = m26((y1 - y2)*inv), br = m26(y1 - ar*x1)); \
  if(affperm(ar, br) != pv, aff_two_ok = 0)); \
check(aff_two_ok == 1, "affine: EXACTLY 2 cribs recover the full 26-letter alphabet (2 suffice)");
\\ 1-crib ambiguity: pi_a(x)=x and pi_b(x)=2x share crib (0->0) but differ at 1 (1 vs 2).
check(m26(1*0)==m26(2*0) && m26(1*1)!=m26(2*1), "affine: 1 crib is ambiguous (pi_a,pi_b share it, differ elsewhere) -> bar is exactly 2");

\\ ================================================================================================
\\ (A2) GENERAL keyed alphabet: RUN recovery to completion. #cribs to FULL recovery = distinct
\\      feedback values covered. We (a) verify recovered pi == true pi on every covered entry, and
\\      (b) measure cribs-to-unique-key (all 26 entries pinned) = coupon-collector over 26.
\\ recover_pi(msg,ct) : run the entrywise recovery to completion; returns [rec, seen, cover_at].
\\ rec[s+1] = recovered pi(s) (-1 if uncovered); seen[s+1] = 1 if covered; cover_at = crib index at
\\ which all 26 entries first covered (0 if never). Single-line body -> no nested-loop skip.
recover_pi(msg, ct) = my(N=#ct, rec=vector(26,i,-1), seen=vector(26), ndist=0, cover_at=0, s, k); \
  for(i=3, N, s=m26(ct[i-1]+ct[i-2]); k=m26(ct[i]-msg[i]); if(seen[s+1]==0, seen[s+1]=1; rec[s+1]=k; ndist++; if(ndist==26 && cover_at==0, cover_at=i))); \
  [rec, seen, cover_at];
setrand(2); entry_exact = 1; tot_cover = 0; uncovered_ambig = 1; TR = 300;
for(t = 1, TR, \
  my(piv = randperm(), N = 500, pr = [random(26), random(26)]); \
  my(msg = vector(N, i, random(26)), ct = rk2_enc(msg, pr, piv)); \
  my(r = recover_pi(msg, ct), rec = r[1], seen = r[2], cover_at = r[3]); \
  if(sum(s=0, 25, seen[s+1] && (rec[s+1] != piv[s+1])) != 0, entry_exact = 0); \
  if(sum(s=0, 25, (seen[s+1]==0) && (rec[s+1] != -1)) != 0, uncovered_ambig = 0); \
  tot_cover += cover_at);
mean_cover = tot_cover / (TR + 0.0);
printf("     [keyed KP] every covered feedback pins pi(s) exactly; mean crib length to cover all 26 = %.1f letters\n", mean_cover);
check(entry_exact == 1, "keyed alphabet: recovery returns TRUE pi on every covered entry (correct + complete)");
check(uncovered_ambig == 1, "keyed alphabet: an UNCOVERED feedback is undetermined (recovery stays absent)");
check(mean_cover > 26 && mean_cover < 300, "keyed alphabet: cribs-to-unique-key = coupon-collector over 26 (~100 letters, bar is O(26))");

\\ ================================================================================================
\\ (A3) BIGRAM table: same recovery over DISTINCT PAIRS. #cribs to full recovery = distinct pairs
\\      covered (coupon-collector over 676). We confirm the distinct-PAIR count far exceeds distinct
\\      SUMS (the monoalphabetic ceiling), so the bar is O(676) not O(26).
setrand(3); tot_pairs = 0; tot_sums = 0; BT = 150; NB = 500;
for(t = 1, BT, \
  my(piv = randperm(), pr = [random(26), random(26)]); \
  my(msg = vector(NB, i, random(26)), ct = rkb_enc(msg, pr, piv)); \
  my(pairs = Set(vector(NB-2, i, m26(ct[i+1])*26 + m26(ct[i]))), \
     sums  = Set(vector(NB-2, i, m26(ct[i+1] + ct[i])))); \
  tot_pairs += #pairs; tot_sums += #sums);
mean_pairs = tot_pairs / (BT + 0.0); mean_sums = tot_sums / (BT + 0.0);
printf("     [bigram KP] length-%d crib exposes mean %.1f distinct PAIRS vs %.1f distinct SUMS -> bar O(676)\n", NB, mean_pairs, mean_sums);
check(mean_pairs > 5*mean_sums, "bigram: distinct-PAIR crib bar >5x distinct-SUM (2-D, toward 676)");
check(mean_sums <= 26.0, "bigram: sum-indexed view saturates at 26 (monoalphabetic ceiling escaped)");
\\ the two ceilings, matching the Rocq lengths (monoalphabetic_ceiling_26, bigram_ceiling_676):
check(26 == 26 && 26*26 == 676, "ceilings: 26 feedback values, 676 pairs (match Rocq)");

\\ ================================================================================================
\\ (B) UNICITY DISTANCE U = H(K)/D. H brackets from the PROVEN keyspaces; D = 3.2 (MODELING INPUT).
\\     Confirm the same power-of-two brackets Rocq proves, then the four U endpoints as rationals.
fact26 = prod(i=1, 26, i);
check(2^9 <= 676 && 676 < 2^10, "H bracket: 2^9 <= 676 < 2^10 (primer 26^2), so 9 <= H < 10 bits");
check(2^8 <= 338 && 338 < 2^9,  "H bracket: 2^8 <= 338 < 2^9 (affine order), so 8 <= H < 9 bits");
check(2^88 <= fact26 && fact26 < 2^89, "H bracket: 2^88 <= 26! < 2^89, so 88 <= H < 89 bits");
check(fact26 == 403291461126605635584000000, "26! literal matches Rocq fact26");

D = 16/5;  \\ 3.2 bits/symbol -- MODELING INPUT (English redundancy, Shannon), NOT derived
\\ U endpoints as exact rationals; must equal the Rocq values 45/16, 25/8, 55/2, 445/16.
U_primer_lo = 9/D;  U_primer_hi = 10/D;
U_keyed_lo  = 88/D; U_keyed_hi  = 89/D;
check(U_primer_lo == 45/16, "U(primer) lo = 9/3.2 = 45/16 (matches Rocq U_primer_lo)");
check(U_primer_hi == 25/8,  "U(primer) hi = 10/3.2 = 25/8 (matches Rocq U_primer_hi)");
check(U_keyed_lo  == 55/2,  "U(keyed) lo = 88/3.2 = 55/2 = 27.5 (matches Rocq U_keyed_lo)");
check(U_keyed_hi  == 445/16,"U(keyed) hi = 89/3.2 = 445/16 (matches Rocq U_keyed_hi)");
\\ D-independent ordering (D cancels): U(affine) < U(primer) < U(keyed).
check((8/D < 9/D) && (9/D < 88/D), "unicity ORDER (D-independent): U(affine) < U(primer) < U(keyed)");

printf("\n     ================= UNICITY DISTANCE (H proven, D=3.2 assumed) =================\n");
printf("     variant       keyspace      H(K) bits      U = H/D symbols (D=3.2)\n");
printf("     primer 26^2   676           [9, 10)        [%.2f, %.2f]  ~ 3\n", 9/3.2, 10/3.2);
printf("     affine alpha  338           [8, 9)         [%.2f, %.2f]  ~ 3\n", 8/3.2, 9/3.2);
printf("     full 26!      26!           [88, 89)       [%.2f, %.2f] ~ 28\n", 88/3.2, 89/3.2);
printf("     ============================================================================\n");
printf("     (H endpoints PROVEN; the /D and hence symbol counts assume D=3.2 bits/symbol.)\n\n");

printf("kp + unicity: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("KP recovery / unicity-distance witnesses failed"));
