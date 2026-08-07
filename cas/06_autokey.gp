\\ CAS witnesses (PARI/GP) — AUTOKEY cipher (plaintext autokey, self-propagating keystream).
\\ Cross-checks the Rocq theorems in ciphering/rocq/Autokey.v.
\\
\\ Ground truth (the object being modeled):
\\   alphabet A..Z <-> 0..25, modulus m = 26, primer key of length L >= 1.
\\   keystream:  ks = key ++ msg              (concatenation; the plaintext feeds itself)
\\   encrypt:    c_i = (msg_i + ks_i) mod 26  (i 0-based; ks_i = key_i for i<L, else msg_{i-L})
\\   decrypt:    SEQUENTIAL — recover msg_i = (c_i - ks_i) mod 26, where ks_i is key_i for i<L
\\               and the already-recovered msg_{i-L} for i>=L.
\\ These mirror Autokey.autokey_enc / autokey_dec (and autokey_spec = ak_spec_ks (key++msg) msg).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). The residue sign is pinned by m26.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation: text <-> residue vectors over Z_26 -----------------------------------------
m26(x)      = ((x % 26) + 26) % 26;                 \\ least nonneg residue, sign-agnostic
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- the cipher, mirroring the Rocq definitions ------------------------------------------------
\\ keystream is literally key concatenated with the plaintext:
enc(msg, key) = my(ks = concat(key, msg)); vector(#msg, i, m26(msg[i] + ks[i]));

\\ decryption is SEQUENTIAL: it reconstructs the keystream as it recovers plaintext.
\\ ks starts as the primer key; each recovered symbol is appended, so ks[i] is available when
\\ position i is decrypted (ks has length L + (i-1) >= i after i-1 recoveries).
dec(ct, key) = \
  my(L = #key, ks = key, msg = vector(#ct)); \
  for(i = 1, #ct, \
    msg[i] = m26(ct[i] - ks[i]); \
    ks = concat(ks, [msg[i]]) \
  ); \
  msg;

\\ ================================================================================================
\\ (1) THE TEST VECTOR — the same case pinned in Rocq by vm_compute (autokey_test_vector).
\\     ATTACKATDAWN under primer LEMON -> LXFOPKTMDCGN.  Note LXFOP (first 5) matches Vigenere/LEMON
\\     (the primer segment); the tails diverge because the shifts become the plaintext itself.
P  = txt2vec("ATTACKATDAWN");
K  = txt2vec("LEMON");
C  = txt2vec("LXFOPKTMDCGN");
check(enc(P, K) == C,                       "test vector: enc(ATTACKATDAWN, LEMON) = LXFOPKTMDCGN");
check(vec2txt(enc(P, K)) == "LXFOPKTMDCGN", "test vector prints the expected ciphertext string");
check(enc(P, K)[1..5] == txt2vec("LXFOP"),  "primer segment coincides with Vigenere/LEMON (LXFOP)");
check(C == vector(#P, i, m26(P[i] + concat(K, P)[i])), "enc matches concatenated-keystream spec");

\\ ================================================================================================
\\ (2) ROUND-TRIP (correctness) — sequential decrypt inverts encrypt.  Mirrors Rocq autokey_roundtrip.
check(dec(enc(P, K), K) == P,               "round-trip on the test vector: dec(enc(P,K),K) = P");

\\ ---- round-trip over a reproducible random sample (setrand => deterministic in CI) --------------
setrand(1);
rt_fail = 0;
for(t = 1, 500, \
  n  = 1 + random(40); \
  L  = 1 + random(12); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(26)); \
  if(dec(enc(pp, kk), kk) != pp, rt_fail++) \
);
check(rt_fail == 0,                         "round-trip holds on 500 random (msg,key) pairs");

\\ ================================================================================================
\\ (3) THE KEYSTREAM IS key ++ msg — the defining self-propagating property.  For every position i,
\\     the shift used is exactly (key ++ msg)_i: key for i<L, the plaintext for i>=L.  Mirrors Rocq
\\     ak_enc_fifo_is_true_keystream / autokey_spec.
setrand(2);
ks_fail = 0;
for(t = 1, 300, \
  n  = 1 + random(30); \
  L  = 1 + random(10); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(26)); \
  ks = concat(kk, pp); \
  if(enc(pp, kk) != vector(n, i, m26(pp[i] + ks[i])), ks_fail++) \
);
check(ks_fail == 0,                         "keystream = key++msg: enc_i = msg_i + (key++msg)_i");

\\ ================================================================================================
\\ (4) SELF-PROPAGATION beyond the primer — for i>L the shift is the recovered plaintext msg_{i-L},
\\     not a periodic key symbol.  This distinguishes autokey from Vigenere.  Witness: encrypting a
\\     message longer than the key, the shift at position i (i>L) equals msg_{i-L}.
setrand(3);
sp_fail = 0;
for(t = 1, 300, \
  L  = 1 + random(8); \
  n  = L + 1 + random(20); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(26)); \
  cc = enc(pp, kk); \
  for(i = L + 1, n, if(m26(cc[i] - pp[i]) != pp[i - L], sp_fail++)) \
);
check(sp_fail == 0,                         "self-propagation: shift at i>L equals plaintext msg_{i-L}");

printf("\nautokey: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS autokey witnesses failed"));
