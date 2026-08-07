\\ CAS witnesses (PARI/GP) — QUAGMIRE I-IV (keyed-alphabet Vigenere).
\\ Cross-checks the Rocq model in ciphering/rocq/Quagmire.v: a Quagmire cipher is a periodic
\\ Vigenere SHIFT schedule CONJUGATED by keyed alphabet(s) sigma (and tau).  It composes the two
\\ ciphers this repo already has — Vigenere.v's modular shift and Substitution.v's alphabet
\\ permutation.  The four ACA variants differ only in which side carries a keyed alphabet:
\\   Q1  keyed PLAINTEXT alphabet, straight ciphertext:  c = (sigma^{-1}(p) + s) mod 26
\\   Q2  straight plaintext, keyed CIPHERTEXT alphabet:  c = sigma((p + s) mod 26)
\\   Q3  SAME keyed alphabet both sides (sigma o shift o sigma^{-1}):
\\                                                       c = sigma((sigma^{-1}(p) + s) mod 26)
\\   Q4  TWO keyed alphabets (sigma pt, tau ct):         c = tau((sigma^{-1}(p) + s) mod 26)
\\ These mirror Quagmire.quag{1,2,3,4}_enc_sym / _dec_sym in the Rocq model EXACTLY.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Index arithmetic stays 0-based; we add 1
\\ only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x) = ((x % 26) + 26) % 26;

\\ ---- text <-> residue vectors ------------------------------------------------------------------
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- keyed-alphabet layer (mirrors Substitution.subst_symbol / keyed_alphabet) ------------------
\\ sg is a 0-based length-26 permutation list; sub_sym(sg, x) = sg[x] reads position -> letter.
sub_sym(sg, x)  = sg[x + 1];
inv_alpha(sg)   = my(inv = vector(26)); \
  for(k = 1, 26, inv[sg[k] + 1] = k - 1); \
  inv;                                       \\ inv_alpha(sg)[letter] = position (sigma^{-1})
is_perm26(sg)   = (#sg == 26) && (#Set(sg) == 26) && (vecmin(sg) == 0) && (vecmax(sg) == 25);

keyed_alphabet(kw) = my(seen = vector(26), out = List()); \
  for(i = 1, #kw, \
    if(seen[kw[i] + 1] == 0, seen[kw[i] + 1] = 1; listput(out, kw[i]))); \
  for(c = 0, 25, \
    if(seen[c + 1] == 0, seen[c + 1] = 1; listput(out, c))); \
  Vec(out);

\\ ---- the four Quagmire symbol maps (sched is a 0-based-indexed vector of shifts, period #sched) --
sched_at(sch, i) = sch[(i % #sch) + 1];      \\ i is a 0-based position

q1_enc(sg, sch, msg) = my(iv = inv_alpha(sg)); \
  vector(#msg, i, m26(iv[msg[i] + 1] + sched_at(sch, i - 1)));
q1_dec(sg, sch, ct)  = \
  vector(#ct,  i, sub_sym(sg, m26(ct[i]  - sched_at(sch, i - 1))));

q2_enc(sg, sch, msg) = \
  vector(#msg, i, sub_sym(sg, m26(msg[i] + sched_at(sch, i - 1))));
q2_dec(sg, sch, ct)  = my(iv = inv_alpha(sg)); \
  vector(#ct,  i, m26(iv[ct[i] + 1] - sched_at(sch, i - 1)));

q3_enc(sg, sch, msg) = my(iv = inv_alpha(sg)); \
  vector(#msg, i, sub_sym(sg, m26(iv[msg[i] + 1] + sched_at(sch, i - 1))));
q3_dec(sg, sch, ct)  = my(iv = inv_alpha(sg)); \
  vector(#ct,  i, sub_sym(sg, m26(iv[ct[i] + 1]  - sched_at(sch, i - 1))));

q4_enc(sg, tu, sch, msg) = my(iv = inv_alpha(sg)); \
  vector(#msg, i, sub_sym(tu, m26(iv[msg[i] + 1] + sched_at(sch, i - 1))));
q4_dec(sg, tu, sch, ct)  = my(tv = inv_alpha(tu)); \
  vector(#ct,  i, sub_sym(sg, m26(tv[ct[i] + 1]  - sched_at(sch, i - 1))));

\\ ================================================================================================
\\ (1) THE ACA QUAGMIRE-I TEST VECTOR — keyword SPRINGFEV(ER), indicator FLOWER (period 6),
\\     plaintext "thequa" -> ciphertext "QPMGQR".  Mirrors Rocq `quag1_test_vector` (vm_compute).
KW    = txt2vec("SPRINGFEVER");
SIGMA = keyed_alphabet(KW);
check(SIGMA == [18,15,17,8,13,6,5,4,21, 0,1,2,3,7,9,10,11,12,14,16,19,20,22,23,24,25], \
      "SPRINGFEVER keyed alphabet matches Rocq sigma_SPRING_value");
check(is_perm26(SIGMA),                 "SPRINGFEVER keyed alphabet is a permutation of {0,..,25}");

\\ FLOWER = 5,11,14,22,4,17; sigma^{-1}(A) = position of A(0) in SIGMA = 9; re-based sched = f - 9.
IND   = txt2vec("FLOWER");
posA  = inv_alpha(SIGMA)[0 + 1];
check(posA == 9,                        "sigma^{-1}(A) = 9 (position of A in the keyed alphabet)");
SCH   = vector(6, i, m26(IND[i] - posA));
check(SCH == [22, 2, 5, 13, 21, 8],     "re-based FLOWER schedule = [22,2,5,13,21,8]");

P = [19, 7, 4, 16, 20, 0];   \\ t h e q u a  (lowercase pt, as in the ACA worked example)
C = txt2vec("QPMGQR");
check(q1_enc(SIGMA, SCH, P) == C,       "ACA test vector: Q1 enc(thequa) = QPMGQR");
check(vec2txt(q1_enc(SIGMA, SCH, P)) == "QPMGQR", "ACA test vector prints QPMGQR");
check(q1_dec(SIGMA, SCH, C) == P,       "ACA test vector round-trip: Q1 dec(QPMGQR) = thequa");

\\ ================================================================================================
\\ (2) ROUND-TRIP (correctness) for ALL FOUR variants over random keyed alphabets, schedules and
\\     messages.  Mirrors Rocq `quag{1,2,3,4}_roundtrip`.
rand_perm26() = my(pp = vecsort(vector(26, i, [random(1000000), i - 1]), , 0)); \
  vector(26, i, pp[i][2]);

rt1 = 0; rt2 = 0; rt3 = 0; rt4 = 0;
for(t = 1, 400, \
  sg = rand_perm26(); tu = rand_perm26(); \
  L  = 1 + random(8); sch = vector(L, i, random(26)); \
  n  = 1 + random(40); msg = vector(n, i, random(26)); \
  if(q1_dec(sg, sch, q1_enc(sg, sch, msg)) != msg, rt1++); \
  if(q2_dec(sg, sch, q2_enc(sg, sch, msg)) != msg, rt2++); \
  if(q3_dec(sg, sch, q3_enc(sg, sch, msg)) != msg, rt3++); \
  if(q4_dec(sg, tu, sch, q4_enc(sg, tu, sch, msg)) != msg, rt4++) \
);
check(rt1 == 0,  "Q1 round-trip holds on 400 random (alphabet, schedule, message) triples");
check(rt2 == 0,  "Q2 round-trip holds on 400 random triples");
check(rt3 == 0,  "Q3 round-trip holds on 400 random triples");
check(rt4 == 0,  "Q4 round-trip holds on 400 random (sigma, tau, schedule, message) tuples");

\\ ================================================================================================
\\ (3) STRUCTURAL RELATIONS between the variants (mirrors the Rocq structural theorems).
\\     Q3 = Q4 with tau = sigma  (conjugation by a single alphabet).
\\     Q1 = Q4 with tau = identity;  Q2 = Q4 with sigma = identity.
ID = vector(26, i, i - 1);
sr1 = 0; sr2 = 0; sr3 = 0;
for(t = 1, 300, \
  sg = rand_perm26(); \
  L  = 1 + random(8); sch = vector(L, i, random(26)); \
  n  = 1 + random(30); msg = vector(n, i, random(26)); \
  if(q4_enc(sg, sg, sch, msg) != q3_enc(sg, sch, msg), sr1++); \
  if(q4_enc(sg, ID, sch, msg) != q1_enc(sg, sch, msg), sr2++); \
  if(q4_enc(ID, sg, sch, msg) != q2_enc(sg, sch, msg), sr3++) \
);
check(sr1 == 0,  "Q3 = Q4|tau=sigma (same keyed alphabet both sides) on 300 cases");
check(sr2 == 0,  "Q1 = Q4|tau=identity (straight ciphertext alphabet) on 300 cases");
check(sr3 == 0,  "Q2 = Q4|sigma=identity (straight plaintext alphabet) on 300 cases");

\\ ================================================================================================
\\ (4) QUAGMIRE III IS A CONJUGATION OF THE SHIFT CIPHER: sigma o E_k o sigma^{-1}.
\\     (a) With sigma = identity, Q3 collapses to a plain Vigenere shift (mirrors Rocq
\\         `quag3_id_is_shift`).
\\     (b) Conjugation preserves the shift's CYCLE STRUCTURE: a shift by k on 26 letters is a
\\         product of gcd(k,26) cycles each of length 26/gcd(k,26); conjugating by any sigma
\\         yields a permutation with the SAME cycle type (only the labels move).  We check the
\\         multiset of cycle lengths of x -> sigma((sigma^{-1}(x) + k) mod 26) equals that of the
\\         bare shift x -> (x + k) mod 26.
cyclens(perm) = my(seen = vector(26), lens = List()); \
  for(s = 0, 25, \
    if(seen[s + 1] == 0, \
      my(len = 0, cur = s); \
      while(seen[cur + 1] == 0, seen[cur + 1] = 1; len++; cur = perm[cur + 1]); \
      listput(lens, len))); \
  vecsort(Vec(lens));

\\ (a) sigma = identity collapse
id_fail = 0;
for(t = 1, 200, \
  L  = 1 + random(8); sch = vector(L, i, random(26)); \
  n  = 1 + random(30); msg = vector(n, i, random(26)); \
  shifted = vector(n, i, m26(msg[i] + sched_at(sch, i - 1))); \
  if(q3_enc(ID, sch, msg) != shifted, id_fail++) \
);
check(id_fail == 0,  "Q3 with identity alphabet = bare Vigenere shift on 200 cases");

\\ (b) conjugation preserves cycle type
cc_fail = 0;
for(t = 1, 300, \
  sg = rand_perm26(); iv = inv_alpha(sg); \
  k  = random(26); \
  bareshift = vector(26, i, m26((i - 1) + k)); \
  conjshift = vector(26, i, sub_sym(sg, m26(iv[i] + k))); \
  if(cyclens(conjshift) != cyclens(bareshift), cc_fail++) \
);
check(cc_fail == 0,  "conjugation sigma.E_k.sigma^{-1} preserves the shift's cycle type on 300 cases");

\\ ================================================================================================
\\ (5) HONEST WEAKNESS (intent-derived): Quagmire is still PERIODIC.  A conjugated shift schedule of
\\     period L repeats every L positions, so columns i and i+L share one substitution alphabet.
\\     Hence a Quagmire of period L reaches at most 26^L * 26! distinct (schedule, alphabet)
\\     ciphertext behaviours where the shift is concerned — the same Kasiski/period weakness as
\\     plain Vigenere survives the conjugation.  We witness the periodicity directly: encrypting a
\\     CONSTANT plaintext under a Q3 alphabet yields a ciphertext with period dividing L.
per_fail = 0;
for(t = 1, 200, \
  sg = rand_perm26(); \
  L  = 1 + random(6); sch = vector(L, i, random(26)); \
  c  = random(26); n = L * (2 + random(4)); \
  msg = vector(n, i, c); \
  ct  = q3_enc(sg, sch, msg); \
  bad = 0; \
  for(i = 1, n - L, if(ct[i] != ct[i + L], bad = 1)); \
  if(bad, per_fail++) \
);
check(per_fail == 0,  "Q3 ciphertext of a constant message has period dividing the key length (200 cases)");

printf("\nquagmire: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS quagmire witnesses failed"));
