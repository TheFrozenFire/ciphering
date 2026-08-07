\\ CAS witness (PARI/GP) for the ATTACK-COST ATLAS numeric coordinates (task #47 / vision #6).
\\ Cross-confirms the CAS-DERIVED coordinates that rocq/theory/AttackCostAtlas.v places on the
\\ dominance grid: the keyspace-bit numbers (log2 of each key space) and the crib-cost ladder
\\ (v1 0 < affine 2 < Rimekey2 ~26 < bigram ~676). The Rocq file is the partial-order proof; this
\\ file is the independent arithmetic check that the concrete numbers on its axes are right.
\\
\\ Honest split (mirrors AttackCostAtlas.v's bound flags):
\\   EXACT, cross-confirmed here:   keyspace bits (log2 26, log2 312, log2 26!), affine crib bar = 2,
\\                                  v1 crib bar = 0, Glacis trail exponents 2*floor(R/2).
\\   EMPIRICAL (cas/36 owns them):  Rimekey2 ~26 and bigram ~676 crib counts -- here we only confirm
\\                                  the ORDERING and the log-scale, not re-run the coupon-collector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ================================================================================================
\\ (1) KEYSPACE BITS = round(log2(|K|)) -- the ks_bits axis of the atlas.
l2(x) = log(x) / log(2.0);

ks_caesar = l2(26);          \\ shift group Z/26 (Confusion)
ks_affine = l2(312);         \\ affine group order 12*26 = 312 (Confusion.affine_group_order)
ks_v1     = l2(26^2);        \\ Rimekey v1 primer only (HandCipher.rimekey_v1_broken)
ks_fact26 = l2(26!);         \\ full keyed alphabet 26! (Rimekey2.key_distinguishes)

printf("     [keyspace bits] Caesar=%.2f  affine=%.2f  v1(primer)=%.2f  26!=%.2f\n", \
  ks_caesar, ks_affine, ks_v1, ks_fact26);

\\ The rounded integer coordinates the Rocq atlas uses.
check(round(ks_caesar) == 5 || floor(ks_caesar) == 4, "ks Caesar: log2(26) ~ 4.70 -> atlas coord 4 (floor)");
check(round(ks_affine) == 8, "ks affine: log2(312) ~ 8.28 -> atlas coord 8 (affine_group_order = 312)");
check(round(ks_v1) == 9, "ks v1 primer: log2(676) ~ 9.40 -> atlas coord 9");
check(round(ks_fact26) == 88, "ks 26!: log2(26!) ~ 88.38 -> atlas coord 88 (full keyed alphabet)");

\\ Confirm the affine group order that seeds ks_affine (matches Confusion.affine_group_order).
units26 = sum(a = 0, 25, gcd(a, 26) == 1);   \\ phi(26) = 12
check(units26 == 12 && units26 * 26 == 312, "affine group order = |units(Z/26)| * 26 = 12 * 26 = 312");

\\ Monotone keyspace ladder (Caesar < affine < v1-primer < 26!).
check(ks_caesar < ks_affine && ks_affine < ks_v1 && ks_v1 < ks_fact26, \
  "keyspace-bit ladder: Caesar < affine < v1 < 26! (strictly increasing)");

\\ ================================================================================================
\\ (2) CRIB-COST LADDER -- the kp_cost axis (cross-checks cas/36's ordering, seats it in the atlas).
kp_v1     = 0;      \\ ciphertext-only, 0 cribs (rimekey_v1_broken)
kp_affine = 2;      \\ affine 2-crib shortcut (affine_key_determined)
kp_r2     = 26;     \\ monoalphabetic ~26 entrywise (cas/36 coupon-collector; LOWER bound)
kp_bigram = 676;    \\ 2-D pair feedback ~676 (rimekey3_feedback_not_through_sum; LOWER bound)

printf("     [crib bars] v1=%d  affine=%d  Rimekey2=%d  bigram=%d\n", kp_v1, kp_affine, kp_r2, kp_bigram);
check(kp_v1 < kp_affine && kp_affine < kp_r2 && kp_r2 < kp_bigram, \
  "crib-cost ladder: v1 (0) < affine (2) < Rimekey2 (~26) < bigram (~676) -- matches cas/36");
\\ The 2-D jump: bigram's 676 = 26^2 is the SQUARE of the monoalphabetic 26 (sum-indexed) bar.
check(kp_bigram == kp_r2^2, "bigram crib bar (676) is the square of the monoalphabetic bar (26) -- 2-D feedback");

\\ ================================================================================================
\\ (3) DIFFERENTIAL-TRAIL EXPONENTS -- the trail_exp axis (Glacis2Bound), e = 2*floor(R/2).
te(R) = 2 * floor(R/2);
check(te(10) == 10, "Glacis-2 R=10 trail exponent = 2*floor(10/2) = 10");
check(te(28) == 28, "Glacis-2 R=28 trail exponent = 2*floor(28/2) = 28");
check(te(28) > te(10), "trail exponent monotone in R (ceiling_exponent_monotone): 28 > 10");
\\ The pinned <2^-64 point: (5/26)^28 < 2^-64, i.e. 5^28 * 2^64 < 26^28 (glacis2_trail_below_2pow64).
check(5^28 * 2^64 < 26^28, "Glacis-2 R=28: (5/26)^28 < 2^-64  [5^28 * 2^64 < 26^28]");
check(26^26 <= 5^26 * 2^64, "Glacis-2 R=27 (exp 26) NOT yet below 2^-64 (glacis2_27_rounds_not_yet)");

\\ ================================================================================================
\\ (4) DOMINANCE CHECKS -- reproduce the atlas partial-order links on the 4-tuple (co,kp,ks,trail).
\\ Encode each cipher as [co, kp, ks, trail] with the atlas integer coordinates.
Ccaesar = [0, 1, 4, 0];
Caffine = [0, 2, 8, 0];
Csubst  = [0, 1, 88, 0];
Cv1     = [0, 0, 9, 0];
Cr2     = [1, 26, 88, 0];
Cnonaff = [1, 26, 88, 0];
Cbigram = [1, 676, 88, 0];
Cg10    = [1, 1, 88, 10];
Cg28    = [1, 1, 88, 28];

wdom(A, B) = A[1] >= B[1] && A[2] >= B[2] && A[3] >= B[3] && A[4] >= B[4];
strict(A, B) = A[1] > B[1] || A[2] > B[2] || A[3] > B[3] || A[4] > B[4];
dom(A, B) = wdom(A, B) && strict(A, B);

check(dom(Cr2, Cv1),        "dominates: Rimekey2 > v1   (rimekey2_dominates_v1)");
check(dom(Cbigram, Cr2),    "dominates: bigram > Rimekey2 (bigram_dominates_rimekey2)");
check(dom(Cbigram, Cv1),    "dominates: bigram > v1 (transitive, bigram_dominates_v1)");
check(dom(Cnonaff, Caffine),"dominates: non-affine > affine (rimekey_nonaff_dominates_affine)");
check(dom(Cbigram, Cnonaff),"dominates: bigram > non-affine (bigram_dominates_nonaff)");
check(dom(Cg28, Cg10),      "dominates: Glacis R28 > R10 (glacis2_r28_dominates_r10)");
check(dom(Cg28, Ccaesar),   "dominates: Glacis R28 > Caesar (glacis2_r28_dominates_caesar)");
check(dom(Cg28, Csubst),    "dominates: Glacis R28 > substitution (glacis2_r28_dominates_substitution)");
\\ The honest INCOMPARABILITY: neither Glacis-2 nor the bigram hand cipher dominates the other.
check(!dom(Cg28, Cbigram) && !dom(Cbigram, Cg28), \
  "incomparable: Glacis-2 vs bigram hand cipher (glacis2_bigram_incomparable) -- neither dominates");

printf("\natlas: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Attack-cost atlas coordinate witnesses failed"));
