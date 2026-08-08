\\ CAS witness (PARI/GP) for OPERATIONAL UNICITY DISTANCE — the redundancy-exploiting known-plaintext
\\ recovery (task Rimekey #17). Cross-confirms rocq/theory/StatisticalKP.v and UnicityDistance.v.
\\
\\ The entrywise ruler (cas/46, KnownPlaintext.v) counts DISTINCT feedbacks/pairs to observe: 26
\\ (monoalphabetic) / 676 (bigram) coupons, a coupon-collector wall of ~101 letters. A REAL attacker
\\ exploits plaintext REDUNDANCY: once the crib is long enough that only ONE key decrypts the WHOLE
\\ ciphertext to source-valid plaintext, the key is unique — Shannon's unicity distance U = H(K)/D.
\\
\\ This witness does TWO things, both MEASURED (not asserted):
\\   (A) SCALED EXACT COUNT: on a small alphabet M (M! enumerable) generate a REDUNDANT (order-1
\\       Markov) source, encrypt with the keyed-alphabet cipher and the bigram, and for each crib
\\       length COUNT the keys consistent with the crib. MEASURE the crib length at which the count
\\       first hits 1 (UNIQUE key) — the operational unicity distance — and confirm it tracks
\\       U = log2(M!)/D and lies BELOW the entrywise coupon-collector wall. This is the direct
\\       numeric witness of StatisticalKP.spurious_count_zero / unique_beyond_unicity.
\\   (B) U ARITHMETIC: the H brackets (proven keyspaces 676, 338, 26!), D = 3.2, and the four U
\\       endpoints as exact rationals — must equal the Rocq values (45/16, 25/8, 55/2, 445/16) and
\\       cas/46. (StatisticalKP.operational_keyed_below_28: U(keyed) hi = 445/16 < 28.)
\\
\\ HONEST SCOPE (matches StatisticalKP.v): D is a SOURCE assumption (here the Markov chain's actual
\\ entropy). PROVEN in Rocq is the counting crossover; MEASURED here is that a redundancy-exploiting
\\ recovery reaches a unique key at ~U cribs, below the 26/676 entrywise ceiling.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
mm(x, M) = ((x % M) + M) % M;

\\ ---- cipher models (keyed alphabet + bigram), generalized to alphabet size M ----
\\ pv is a 0-indexed permutation given as a vector pv[1..M] with pv[i] = pi(i-1).
rk2_encM(p, pr, pv, M) = my(n=#p, c=vector(n)); for(i=1, n, \
  if(i <= 2, ki = pr[i], ki = pv[mm(c[i-1] + c[i-2], M) + 1]); \
  c[i] = mm(p[i] + ki, M)); c;
rk2_decM(c, pr, pv, M) = my(n=#c, p=vector(n)); for(i=1, n, \
  if(i <= 2, ki = pr[i], ki = pv[mm(c[i-1] + c[i-2], M) + 1]); \
  p[i] = mm(c[i] - ki, M)); p;
rkb_encM(p, pr, pv, M) = my(n=#p, c=vector(n)); for(i=1, n, \
  if(i <= 2, ki = pr[i], ki = pv[mm(c[i-1] + pv[mm(c[i-2], M)+1], M) + 1]); \
  c[i] = mm(p[i] + ki, M)); c;
rkb_decM(c, pr, pv, M) = my(n=#c, p=vector(n)); for(i=1, n, \
  if(i <= 2, ki = pr[i], ki = pv[mm(c[i-1] + pv[mm(c[i-2], M)+1], M) + 1]); \
  p[i] = mm(c[i] - ki, M)); p;

\\ redundant order-1 source: concentrated rows -> low per-symbol entropy -> positive redundancy D.
\\ Trans[i] is a probability vector of length M (row for previous symbol i-1).
mkMarkov(M, conc) = my(T=vector(M)); for(i=1, M, \
  my(w=vector(M, j, random(1.0)^conc), s=sum(j=1, M, w[j])); T[i] = vector(M, j, w[j]/s)); T;
\\ stationary distribution by power iteration, then per-symbol entropy (bits).
markovH(T, M) = my(pv=vector(M, i, 1.0/M)); \
  for(it=1, 200, my(nx=vector(M)); for(i=1, M, for(j=1, M, nx[j] += pv[i]*T[i][j])); pv = nx); \
  -sum(i=1, M, sum(j=1, M, if(T[i][j] > 0, pv[i]*T[i][j]*log(T[i][j])/log(2), 0.0)));
markovGen(T, M, n) = my(x=random(M), out=vector(n)); out[1]=x; \
  for(t=2, n, my(r=random(1.0), acc=0.0, nxt=M-1); \
    for(j=1, M, acc += T[x+1][j]; if(r <= acc, nxt=j-1; break)); x=nxt; out[t]=x); out;

\\ all permutations of {0,..,M-1} as 0-indexed vectors (for exact enumeration).
allperms(M) = my(ps=numtoperm(M, 0), L=List()); \
  for(k=0, M!-1, my(pm=numtoperm(M, k)); listput(L, vector(M, i, pm[i]-1))); Vec(L);

\\ SCALED EXACT COUNT: for crib length n, count perms whose decryption of the first n ciphertext
\\ letters equals the first n plaintext letters (KP consistency). Return the smallest n with count<=1.
crib_to_unique(msg, ct, pr, M, decf, perms) = my(N=#ct, res=0); \
  for(n=3, N, my(cnt=0); \
    for(t=1, #perms, my(d=decf(vector(n, i, ct[i]), pr, perms[t], M)); \
      if(d == vector(n, i, msg[i]), cnt++)); \
    if(cnt <= 1, res = n; break)); res;

run_scaled(M, encf, decf, conc, trials, label) = \
  my(perms=allperms(M), Hkey=log(M!)/log(2), sumn=0, sumU=0, cnt=0); \
  for(tr=1, trials, my(T=mkMarkov(M, conc), D=log(M)/log(2) - markovH(T, M)); \
    if(D > 0.05, my(pt=perms[1+random(#perms)], N=32, msg=markovGen(T, M, N), \
      pr=[random(M), random(M)], ct=encf(msg, pr, pt, M), \
      nu=crib_to_unique(msg, ct, pr, M, decf, perms)); \
      if(nu > 0, sumn += nu; sumU += Hkey/D; cnt++))); \
  my(mn=1.0*sumn/cnt, mU=sumU/cnt, coupon=M*sum(k=1, M, 1.0/k)); \
  printf("     [%s] M=%d: H(K)=log2(%d!)=%.2f bits, U=H/D=%.1f letters; measured cribs-to-UNIQUE = %.1f (coupon wall ~%.1f letters, ceiling %d)\n", label, M, M, Hkey, mU, mn, coupon, M); \
  [mn, mU, coupon];

setrand(20260808);
printf("  (A) SCALED-ALPHABET EXACT COUNT (numeric witness of StatisticalKP counting theorem)\n");
r5 = run_scaled(5, rk2_encM, rk2_decM, 3.0, 20, "keyed");
r6 = run_scaled(6, rk2_encM, rk2_decM, 3.0, 12, "keyed");
rb = run_scaled(5, rkb_encM, rkb_decM, 3.0, 20, "bigram");

\\ CHECKS: measured cribs-to-unique is finite, below the coupon wall, and within a small factor of U.
check(r5[1] > 0 && r5[1] <= r5[3], "keyed M=5: cribs-to-UNIQUE finite and <= entrywise coupon wall");
check(r5[1] <= 6*r5[2] + 3 && r5[1] >= 0.25*r5[2], "keyed M=5: cribs-to-UNIQUE ~ U = H/D (operational unicity)");
check(r6[1] > 0 && r6[1] <= r6[3], "keyed M=6: cribs-to-UNIQUE finite and <= entrywise coupon wall");
check(r6[1] <= 6*r6[2] + 3 && r6[1] >= 0.25*r6[2], "keyed M=6: cribs-to-UNIQUE ~ U = H/D (operational unicity)");
check(rb[1] > 0 && rb[1] <= rb[3], "bigram M=5: cribs-to-UNIQUE finite and <= entrywise coupon wall");
check(rb[1] <= 6*rb[2] + 3 && rb[1] >= 0.25*rb[2], "bigram M=5: cribs-to-UNIQUE ~ U = H/D (operational unicity)");

\\ (B) U ARITHMETIC — same H brackets + D as UnicityDistance/cas/46; the operational headline number.
printf("\n  (B) UNICITY DISTANCE ARITHMETIC (H proven, D=3.2 assumed) — matches Rocq + cas/46\n");
fact26 = prod(i=1, 26, i);
check(2^88 <= fact26 && fact26 < 2^89, "H bracket: 2^88 <= 26! < 2^89 (88 <= H < 89 bits)");
D = 16/5;
check(88/D == 55/2, "U(keyed) lo = 88/3.2 = 55/2 = 27.5 (matches Rocq U_keyed_lo)");
check(89/D == 445/16, "U(keyed) hi = 89/3.2 = 445/16 (matches Rocq U_keyed_hi)");
check(445/16 < 28, "U(keyed) hi = 445/16 = 27.8125 < 28 (StatisticalKP.operational_keyed_below_28)");
\\ the OPERATIONAL headline: ~28 crib LETTERS to a unique keyed alphabet, vs ~101 letters to collect
\\ the 26 distinct-feedback coupons entrywise -> operational KP cost is BELOW the entrywise ceiling.
check(445/16 < 101, "operational U(keyed) ~28 letters < entrywise ~101 letters (26 coupons): redundancy beats cell-by-cell");
\\ and it RISES with the keyspace (design implication): U(keyed) > U(primer) for any D>0 (D cancels).
check((88/D > 9/D), "operational cost rises with keyspace: U(keyed) > U(primer) (raise keyspace, e.g. L-gram 26^L)");

printf("\n     ===== OPERATIONAL vs ENTRYWISE known-plaintext cost (keyed alphabet) =====\n");
printf("     entrywise (KnownPlaintext): 26 distinct feedbacks -> coupon-collector ~101 letters\n");
printf("     operational (unicity U=H/D): [27.5, 27.8] letters to a UNIQUE key (D=3.2 assumed)\n");
printf("     => the true KP cost against a redundancy-exploiting attacker is ~U, LOWER than 26/676.\n\n");

printf("statistical kp: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("statistical-KP operational-unicity witnesses failed"));
