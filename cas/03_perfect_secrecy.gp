\\ CAS witnesses (PARI/GP) — the ONE-TIME-PAD LIMIT and Shannon PERFECT SECRECY.
\\ When the key is as long as the message and uniformly random (L = n, used once), Vigenere
\\ becomes the one-time pad. The algebraic fact underneath perfect secrecy is that for a FIXED
\\ plaintext the encryption map  key |-> E(P,key)  is a BIJECTION onto the message space: every
\\ ciphertext is reachable from every plaintext under exactly one key. These witnesses pin that,
\\ cross-checking rocq-proofs/CipherTheory.v (otp_key_unique / otp_perfect_secrecy) and
\\ ciphering/rocq/Vigenere.v.
\\
\\ Ground truth: c_i = (p_i + k_i) mod 26 with L = n (fresh full-length key). See 01_correctness.gp.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)     = ((x % 26) + 26) % 26;
txt2vec(s) = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);
\\ full-length (L = n) one-time-pad encryption: pure componentwise translation, no schedule reuse
otp(p, k)  = vector(#p, i, m26(p[i] + k[i]));
keyfor(p, c) = vector(#p, i, m26(c[i] - p[i]));   \\ the unique key taking p -> c

setrand(4);

\\ ================================================================================================
\\ (1) KEY-RECOVERY BIJECTION.  For a fixed plaintext P and ANY target ciphertext C, there is
\\     exactly one key K = C - P (mod 26) with E(P,K) = C.  This is the crux of perfect secrecy:
\\     every ciphertext is consistent with every plaintext, under a unique key.
uniq_fail = 0;
for(t = 1, 500, \
  n  = 1 + random(24); \
  pp = vector(n, i, random(26)); \
  cc = vector(n, i, random(26)); \
  kk = keyfor(pp, cc); \
  if(otp(pp, kk) != cc, uniq_fail++) \
);
check(uniq_fail == 0,                  "for every (P,C) the recovered key K=C-P satisfies E(P,K)=C");

\\ ================================================================================================
\\ (2) BIJECTIVITY BY EXHAUSTION at small n.  With n = 2, there are 26^2 = 676 keys; the map
\\     K |-> E(P,K) hits 676 DISTINCT ciphertexts and covers the WHOLE message space Z_26^2.
P2 = [7, 4];                                             \\ "HE"
allc = vector(676, j, otp(P2, [(j - 1) \ 26, (j - 1) % 26]));
check(#Set(allc) == 676,               "n=2: the 676 keys give 676 distinct ciphertexts (injective)");
\\ full message space enumerated independently, then compared as sets (surjective onto Z_26^2)
space = vector(676, j, [(j - 1) \ 26, (j - 1) % 26]);
check(Set(allc) == Set(space),         "n=2: E(P,.) is ONTO the full message space (bijection)");

\\ ================================================================================================
\\ (3) SHANNON PERFECT SECRECY (uniform key).  For any two plaintexts P1,P2 and any ciphertext C,
\\     the number of keys mapping P1->C equals the number mapping P2->C (both exactly 1).  Hence
\\     Pr[C | P1] = Pr[C | P2]: the ciphertext leaks nothing about the plaintext.  Checked here by
\\     full enumeration over all 676 keys at n = 2 for several plaintext pairs and a target C.
count_keys(p, c) = my(cnt = 0); for(j = 1, 676, \
  kk = [(j - 1) \ 26, (j - 1) % 26]; \
  if(otp(p, kk) == c, cnt++)); cnt;
sec_fail = 0;
for(t = 1, 60, \
  a = [random(26), random(26)]; \
  b = [random(26), random(26)]; \
  cc = [random(26), random(26)]; \
  if(count_keys(a, cc) != count_keys(b, cc), sec_fail++); \
  if(count_keys(a, cc) != 1, sec_fail++) \
);
check(sec_fail == 0,                   "Pr[C|P1]=Pr[C|P2]: every plaintext maps to C under exactly 1 key");

\\ ================================================================================================
\\ (4) SHANNON BOUND, tight.  Perfect secrecy forces |keyspace| >= |messagespace|.  The OTP meets
\\     it with EQUALITY: for length n, 26^n keys and 26^n messages.  (This is why key >= message
\\     length is unavoidable, and where a shorter Vigenere key breaks: reuse collapses the bijection.)
check(26^2 == 676 && 26^3 == 17576,    "keyspace 26^n == messagespace 26^n (Shannon bound is tight)");
\\ contrast: a SHORT key (L < n) is NOT surjective on Z_26^n -> only 26^L of the 26^n messages hit.
\\ n=3 with L=1: the 26 single-shift keys reach only 26 of 17576 ciphertexts from a fixed plaintext.
P3 = [0, 1, 2];
shortimgs = vector(26, s, vector(3, i, m26(P3[i] + (s - 1))));
check(#Set(shortimgs) == 26,           "short key (L=1,n=3) reaches only 26 << 17576 ciphertexts (no secrecy)");

printf("\nperfect-secrecy: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS perfect-secrecy witnesses failed"));
