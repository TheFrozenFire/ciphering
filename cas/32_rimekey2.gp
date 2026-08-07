\\ CAS witness (PARI/GP) for Rimekey2 — the KEYED-feedback fix (task #35 / Rimekey #2).
\\ Cross-confirms rocq/theory/Rimekey2.v: routing the ciphertext feedback through a SECRET
\\ keyed alphabet pi defeats the v1 ciphertext-only break (cas/31_rimekey_break.gp), while
\\ preserving round-trip. Model matches the Rocq file exactly:
\\   k_i = primer_i for i<2, else pi((c_{i-1}+c_{i-2}) mod 26);  c_i = (p_i + k_i) mod 26.
\\ pi is a permutation of 0..25 (a keyword-mixed alphabet); piv is 1-indexed, piv[s+1]=pi(s).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- keyed enc / dec (feedback sum looked up in the SECRET alphabet piv) ----------------------
rk2_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + c[i-2]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
rk2_dec(c, primer, piv) = my(n=#c, p=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + c[i-2]) + 1]); \
  p[i] = m26(c[i] - ki)); p;

\\ ---- the v1 KEYLESS attack (cas/31): assumes public feedback k=(c_{i-1}+c_{i-2}) mod 26 -------
attack_v1(c) = my(n=#c, p=vector(n, i, -1)); for(i=3, n, p[i] = m26(c[i] - c[i-1] - c[i-2])); p;

\\ ---- a random keyed alphabet (permutation of 0..25) -------------------------------------------
randperm() = my(v=vector(26, i, i-1)); forstep(i=26, 2, -1, my(j=1+random(i), t=v[i]); v[i]=v[j]; v[j]=t); v;
pi_id = vector(26, i, i-1);            \\ identity alphabet -> reduces to Rimekey v1
pi_swap01 = vector(26, i, if(i==1, 1, if(i==2, 0, i-1)));   \\ swap A<->B, fix the rest

\\ ================================================================================================
\\ (1) ROUND-TRIP over random keyed alphabets, primers, messages.
setrand(1); rt_fail = 0;
for(t = 1, 500, \
  n = 3 + random(40); \
  piv = randperm(); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  if(rk2_dec(rk2_enc(msg, pr, piv), pr, piv) != msg, rt_fail++));
check(rt_fail == 0, "round-trip over 500 random (keyed-alphabet, primer, message) triples");

\\ ================================================================================================
\\ (2) CONTROL: the identity alphabet collapses Rimekey2 to v1, so the keyless attack still wins
\\     (matches rimekey2_id_is_v1 + cas/31). Confirms the harness reproduces the v1 break.
setrand(2); id_recovered = 1;
for(t = 1, 200, \
  n = 5 + random(20); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  ct = rk2_enc(msg, pr, pi_id); \
  rec = attack_v1(ct); \
  for(i = 3, n, if(rec[i] != msg[i], id_recovered = 0)));
check(id_recovered == 1, "control: identity alphabet = v1, keyless attack recovers all i>=3");

\\ ================================================================================================
\\ (3) THE FIX: with a random SECRET keyed alphabet the keyless attack fails badly. Measure the
\\     mean fraction of interior positions it gets WRONG (expected ~25/26 since it errs wherever
\\     pi(s)!=s). Assert it is large -- the ciphertext-only recovery is destroyed.
setrand(3); tot_frac = 0.0; trials = 500;
for(t = 1, trials, \
  n = 8 + random(20); \
  piv = randperm(); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  ct = rk2_enc(msg, pr, piv); \
  rec = attack_v1(ct); \
  wrong = sum(i = 3, n, rec[i] != msg[i]); \
  tot_frac += wrong / (n - 2));
mean_wrong = tot_frac / trials;
check(mean_wrong > 0.5, "keyless attack now misses a majority of interior positions (break defeated)");
printf("     [attack failure] mean corrupted fraction over sample = %.3f (v1 was 0.000)\n", mean_wrong);

\\ ================================================================================================
\\ (4) CROSSWALK with rimekey2_defeats_keyless_attack: pi_swap01, primer [0,0], msg [0,0,5,7,9].
\\     Position 3 (0-indexed 2) has feedback 0 -> swap sends 0|->1 -> c_3 = 6, but the keyless
\\     attacker (assuming shift 0) recovers 6 != 5 = the true plaintext letter.
msg_cex = [0, 0, 5, 7, 9];
ct_cex = rk2_enc(msg_cex, [0, 0], pi_swap01);
rec_cex = attack_v1(ct_cex);
check(ct_cex[3] == 6, "swap01 crosswalk: c_3 = (5 + pi(0)) = 6 (secret shift applied)");
check(rec_cex[3] != msg_cex[3], "keyless attack mis-recovers position 3 (matches Rocq rimekey2_defeats_keyless_attack)");

\\ ================================================================================================
\\ (5) KEYSPACE: two keyed alphabets differing at feedback value 0 separate on the shortest probe
\\     (all-zero primer/plaintext), so the key's action is observable per feedback value
\\     (matches rimekey2_key_distinguishes_at_zero). This is also why ~26 known-plaintext letters
\\     sweeping the feedback recover pi entrywise -- the honest monoalphabetic ceiling (task #36).
piA = pi_id;                                  \\ pi(0) = 0
piB = pi_swap01;                              \\ pi(0) = 1
check(rk2_enc([0,0,0], [0,0], piA) != rk2_enc([0,0,0], [0,0], piB), \
  "distinct keyed alphabets (differ at 0) give distinct ciphertexts on the zero probe");

printf("\nrimekey2: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey2 keyed-feedback witnesses failed"));
