\\ CAS witnesses (PARI/GP) — GROMARK cipher (GROnsfeld with Mixed Alphabet and Running Key).
\\ Cross-checks the Rocq theorems in ciphering/rocq/Gromark.v.  The focus is the PRNG KEYSTREAM
\\ GENERATOR: a lagged-Fibonacci sequence mod 10 unrolled from a numeric primer.
\\
\\ Ground truth (the object being modeled), verified against the ACA definition:
\\   primer: L digits 0..9 (L >= 2 for a well-defined lag-L / lag-(L-1) tap; ACA canonical L = 5).
\\   running key (0-based):  k[i] = primer[i]                      for i < L
\\                           k[i] = (k[i-L] + k[i-L+1]) mod 10     for i >= L
\\     "the 1st plus 2nd give the (L+1)-th, the 2nd plus 3rd give the (L+2)-th, ...".
\\   cipher: Gronsfeld shift over the IDENTITY alphabet mod 26 (the mixed-alphabet layer is a
\\           separate, composable Sym(26) permutation — see cas/09_substitution.gp — not modeled here).
\\     encrypt:  c_i = (msg_i + k[i]) mod 26        decrypt:  msg_i = (c_i - k[i]) mod 26
\\   These mirror Gromark.gromark_ks / gromark_enc / gromark_dec / gromark_keystream_recurrence.
\\
\\ Attested ACA worked examples used below:
\\   WRIGHT -> primer 643125 -> running key 6431250743757... (cryptogram.org / Young Tyros)
\\   primer 32941 -> 3294151356... (k[9] = k[4]+k[5] = 1+5 = 6)
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). The residue sign is pinned by m10/m26.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- residues (sign-agnostic least nonneg) -----------------------------------------------------
m10(x) = ((x % 10) + 10) % 10;
m26(x) = ((x % 26) + 26) % 26;

\\ ---- the lagged-Fibonacci keystream generator (mirrors Gromark.gromark_ks) ----------------------
\\ 1-based PARI vectors: k[j] for j=1..L is the primer; for j>L, k[j] = (k[j-L] + k[j-L+1]) mod 10.
gromark_ks(primer, n) = \
  my(L = #primer, k = vector(n)); \
  for(j = 1, n, \
    if(j <= L, \
      k[j] = m10(primer[j]), \
      k[j] = m10(k[j - L] + k[j - L + 1])) \
  ); \
  k;

\\ ---- the Gronsfeld cipher over the identity alphabet -------------------------------------------
gr_enc(msg, primer) = my(k = gromark_ks(primer, #msg)); vector(#msg, i, m26(msg[i] + k[i]));
gr_dec(ct,  primer) = my(k = gromark_ks(primer, #ct));  vector(#ct,  i, m26(ct[i]  - k[i]));

\\ ================================================================================================
\\ (1) KEYSTREAM TEST VECTORS — the attested ACA running keys, pinned in Rocq by vm_compute
\\     (gromark_ks_WRIGHT, gromark_ks_test_vector).
check(gromark_ks([6,4,3,1,2,5], 13) == [6,4,3,1,2,5,0,7,4,3,7,5,7], "WRIGHT/643125 -> 6431250743757");
check(gromark_ks([3,2,9,4,1], 10)    == [3,2,9,4,1,5,1,3,5,6],       "primer 32941 -> 3294151356");

\\ (1b) the Gronsfeld encipher test vector (Rocq gromark_test_vector):
\\      HELLOWORLD under primer 32941 -> KGUPPBPUQJ.
P = [7,4,11,11,14,22,14,17,11,3];       \\ HELLOWORLD
C = [10,6,20,15,15,1,15,20,16,9];       \\ KGUPPBPUQJ
check(gr_enc(P, [3,2,9,4,1]) == C,      "test vector: enc(HELLOWORLD, 32941) = KGUPPBPUQJ");
check(gr_dec(C, [3,2,9,4,1]) == P,      "test vector round-trip: dec = HELLOWORLD");

\\ ================================================================================================
\\ (2) PRNG CORRECTNESS — the generated keystream obeys its lagged-Fibonacci law for every i >= L.
\\     Mirrors Rocq gromark_keystream_recurrence.  Sampled over many primers and lengths.
setrand(1);
rec_fail = 0;
for(t = 1, 600, \
  L = 2 + random(8); \
  n = L + random(60); \
  pr = vector(L, i, random(10)); \
  k  = gromark_ks(pr, n); \
  for(i = L + 1, n, if(k[i] != m10(k[i - L] + k[i - L + 1]), rec_fail++)) \
);
check(rec_fail == 0, "keystream obeys k[i] = (k[i-L] + k[i-L+1]) mod 10 for all i >= L (600 primers)");

\\ (2b) the primer prefix is reproduced verbatim (k[j] = primer[j] for j <= L).
setrand(2);
pre_fail = 0;
for(t = 1, 300, \
  L = 2 + random(8); \
  n = L + random(40); \
  pr = vector(L, i, random(10)); \
  k  = gromark_ks(pr, n); \
  for(j = 1, L, if(k[j] != m10(pr[j]), pre_fail++)) \
);
check(pre_fail == 0, "running key begins with the primer (k[j] = primer[j], j <= L)");

\\ ================================================================================================
\\ (3) ROUND-TRIP (correctness) — decrypt inverts encrypt.  Mirrors Rocq gromark_roundtrip.
setrand(3);
rt_fail = 0;
for(t = 1, 600, \
  L = 2 + random(8); \
  n = 1 + random(60); \
  pr = vector(L, i, random(10)); \
  msg = vector(n, i, random(26)); \
  if(gr_dec(gr_enc(msg, pr), pr) != msg, rt_fail++) \
);
check(rt_fail == 0, "round-trip holds on 600 random (msg, primer) pairs");

\\ ================================================================================================
\\ (4) DETERMINISM / SEED-DEPENDENCE — the keystream is a pure function of the primer (a PRNG seed):
\\     same primer => same stream; and (the interesting cryptanalytic edge) a one-digit change in
\\     the primer diffuses into the tail, so distinct primers almost always give distinct streams.
setrand(4);
det_ok = 1; diff_seen = 0; trials = 0;
for(t = 1, 300, \
  L = 2 + random(6); \
  n = L + 5 + random(20); \
  pr = vector(L, i, random(10)); \
  if(gromark_ks(pr, n) != gromark_ks(pr, n), det_ok = 0); \
  pr2 = pr; j = 1 + random(L); pr2[j] = m10(pr2[j] + 1 + random(9)); \
  if(pr2 != pr, trials++; if(gromark_ks(pr2, n) != gromark_ks(pr, n), diff_seen++)) \
);
check(det_ok == 1,               "determinism: same primer always yields the same keystream");
check(diff_seen == trials,       "seed-sensitivity: every perturbed primer yields a different stream");

\\ ================================================================================================
\\ (5) NOT PERIODIC AT THE PRIMER LENGTH — unlike Vigenere (period L), the Gromark stream does not
\\     repeat with period L in general; witness that k does not satisfy k[i] = k[i-L] for the sample.
setrand(5);
nonper = 0;
for(t = 1, 200, \
  L = 2 + random(6); \
  n = 3 * L + random(20); \
  pr = vector(L, i, 1 + random(9)); \
  k  = gromark_ks(pr, n); \
  is_per = 1; \
  for(i = L + 1, n, if(k[i] != k[i - L], is_per = 0; break)); \
  if(is_per == 0, nonper++) \
);
check(nonper >= 190, "keystream is generally NOT period-L (unlike Vigenere): >=190/200 samples aperiodic");

printf("\ngromark: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS gromark witnesses failed"));
