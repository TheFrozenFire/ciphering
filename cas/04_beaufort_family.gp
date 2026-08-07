\\ CAS witnesses (PARI/GP) — the BEAUFORT FAMILY (Beaufort / Variant / Gronsfeld).
\\ Cross-checks ciphering/rocq/Beaufort.v and the reusable framework in
\\ rocq-proofs/CipherTheory.v.  The family exposes the RECIPROCAL face of the Vigenere
\\ translation structure: Beaufort is an involution (enc = dec), Variant is Vigenere with
\\ encrypt/decrypt swapped, and Gronsfeld is Vigenere on a decimal-digit sub-keyspace.
\\
\\ Ground truth (alphabet A..Z <-> 0..25, modulus m = 26, key schedule k_{i mod L}, i 0-based):
\\   Beaufort:   c_i = (k_{i mod L} - p_i) mod 26        (INVOLUTION: enc(enc(p)) = p)
\\   Variant:    c_i = (p_i - k_{i mod L}) mod 26        (= Vigenere decryption)
\\   Gronsfeld:  c_i = (p_i + k_{i mod L}) mod 26, k in 0..9  (Vigenere, digit key)
\\ These mirror beau_enc / var_enc / gron_enc in the Rocq model exactly.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation: text <-> residue vectors over Z_26 -----------------------------------------
m26(x)      = ((x % 26) + 26) % 26;                 \\ least nonneg residue, sign-agnostic
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- the three ciphers, mirroring the Rocq definitions (schedule k_{i mod L}) -------------------
beau(p, k)    = my(L = #k); vector(#p, i, m26(k[(i - 1) % L + 1] - p[i]));  \\ enc = dec
var_enc(p, k) = my(L = #k); vector(#p, i, m26(p[i] - k[(i - 1) % L + 1]));
var_dec(c, k) = my(L = #k); vector(#c, i, m26(c[i] + k[(i - 1) % L + 1]));
gron(p, k)    = my(L = #k); vector(#p, i, m26(p[i] + k[(i - 1) % L + 1]));  \\ digit key
gron_dec(c,k) = my(L = #k); vector(#c, i, m26(c[i] - k[(i - 1) % L + 1]));

P = txt2vec("ATTACKATDAWN");
K = txt2vec("LEMON");
G = [3, 1, 4, 1, 5];        \\ Gronsfeld decimal key 31415

\\ ================================================================================================
\\ (1) TEST VECTORS — the fixed points, mirroring the Rocq vm_compute theorems.
check(beau(P, K)    == txt2vec("LLTOLBETLNPR"), "beaufort  test vector: beau(ATTACKATDAWN, LEMON) = LLTOLBETLNPR");
check(var_enc(P, K) == txt2vec("PPHMPZWHPNLJ"), "variant   test vector: var_enc(...) = PPHMPZWHPNLJ");
check(gron(P, G)    == txt2vec("DUXBHNBXEFZO"), "gronsfeld test vector: gron(..., 31415) = DUXBHNBXEFZO");
check(vec2txt(beau(P, K)) == "LLTOLBETLNPR",    "beaufort  test vector prints the expected string");

\\ ================================================================================================
\\ (2) BEAUFORT IS AN INVOLUTION — enc(enc(p)) = p, i.e. encrypt = decrypt.  This is the
\\     reciprocal property (mirrors Rocq beau_involution / beau_roundtrip).
check(beau(beau(P, K), K) == P,                 "beaufort involution on the test vector: beau(beau(P,K),K) = P");
setrand(1);
bi_fail = 0;
for(t = 1, 500, \
  n  = 1 + random(40); \
  L  = 1 + random(12); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(26)); \
  if(beau(beau(pp, kk), kk) != pp, bi_fail++) \
);
check(bi_fail == 0,                             "beaufort involution on 500 random (msg,key) pairs");

\\ ---- Beaufort = "negate the plaintext, then Vigenere-shift by k" (mirrors beau_is_neg_then_shift)
setrand(2);
ns_fail = 0;
for(t = 1, 300, \
  n  = 1 + random(40); \
  L  = 1 + random(12); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(26)); \
  negthenshift = vector(n, i, m26(-pp[i] + kk[(i - 1) % L + 1])); \
  if(beau(pp, kk) != negthenshift, ns_fail++) \
);
check(ns_fail == 0,                             "beaufort = (negate p) then shift-by-k on 300 random pairs");

\\ ================================================================================================
\\ (3) VARIANT = VIGENERE WITH ENC/DEC SWAPPED.  var_enc = Vigenere DEC, var_dec = Vigenere ENC.
\\     Roundtrip var_dec . var_enc = id (mirrors Rocq var_roundtrip).
check(var_dec(var_enc(P, K), K) == P,           "variant round-trip on the test vector: var_dec(var_enc(P,K),K) = P");
setrand(3);
vr_fail = 0; sw_fail = 0;
vig_enc(p, k) = my(L = #k); vector(#p, i, m26(p[i] + k[(i - 1) % L + 1]));
vig_dec(c, k) = my(L = #k); vector(#c, i, m26(c[i] - k[(i - 1) % L + 1]));
for(t = 1, 500, \
  n  = 1 + random(40); \
  L  = 1 + random(12); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(26)); \
  if(var_dec(var_enc(pp, kk), kk) != pp, vr_fail++); \
  if(var_enc(pp, kk) != vig_dec(pp, kk) || var_dec(pp, kk) != vig_enc(pp, kk), sw_fail++) \
);
check(vr_fail == 0,                             "variant round-trip on 500 random pairs");
check(sw_fail == 0,                             "variant enc = Vigenere dec  and  variant dec = Vigenere enc");

\\ ================================================================================================
\\ (4) GRONSFELD = VIGENERE ON A DECIMAL-DIGIT KEY.  Roundtrip (mirrors gron_roundtrip), and the
\\     KEYSPACE COLLAPSE: every scheduled shift lands in 0..9, so 10^L reachable keys, not 26^L.
check(gron_dec(gron(P, G), G) == P,             "gronsfeld round-trip on the test vector");
setrand(4);
gr_fail = 0; ks_fail = 0;
for(t = 1, 500, \
  n  = 1 + random(40); \
  L  = 1 + random(12); \
  pp = vector(n, i, random(26)); \
  kk = vector(L, i, random(10)); \
  if(gron_dec(gron(pp, kk), kk) != pp, gr_fail++); \
  for(j = 1, L, if(kk[j] < 0 || kk[j] > 9, ks_fail++)) \
);
check(gr_fail == 0,                             "gronsfeld round-trip on 500 random digit-key pairs");
check(ks_fail == 0,                             "gronsfeld keyspace: every key digit stays in 0..9 (10^L << 26^L)");
\\ Gronsfeld agrees with plain Vigenere whenever the Vigenere key happens to be all-digits ->
\\ Gronsfeld is exactly the restriction of Vigenere to the digit sub-keyspace.
check(gron(P, G) == vig_enc(P, G),              "gronsfeld = Vigenere restricted to a digit key");

printf("\nbeaufort-family: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS beaufort-family witnesses failed"));
