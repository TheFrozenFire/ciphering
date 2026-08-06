\\ CAS witnesses (PARI/GP) — Vigenere cipher CORRECTNESS.
\\ Cross-checks the Rocq theorems in ciphering/rocq/Vigenere.v and the abstract
\\ correctness law in rocq-proofs/CipherTheory.v: a cipher is a keyed bijection, so
\\ decrypt . encrypt = id (round-trip), and the classic textbook test vector holds.
\\
\\ Ground truth (the object being modeled):
\\   alphabet A..Z <-> 0..25, modulus m = 26.
\\   encrypt:  c_i = (p_i + k_{i mod L}) mod 26     (L = key length, i 0-based)
\\   decrypt:  p_i = (c_i - k_{i mod L}) mod 26
\\ These mirror Vigenere.enc / Vigenere.dec in the Rocq model exactly.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). `%` sign convention is
\\ pinned explicitly with m26 so nothing depends on the build's residue sign.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation: text <-> residue vectors over Z_26 -----------------------------------------
m26(x)      = ((x % 26) + 26) % 26;                 \\ least nonneg residue, sign-agnostic
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- the cipher, mirroring the Rocq definitions (key schedule k_{i mod L}) ----------------------
enc(p, k) = my(L = #k); vector(#p, i, m26(p[i] + k[(i - 1) % L + 1]));
dec(c, k) = my(L = #k); vector(#c, i, m26(c[i] - k[(i - 1) % L + 1]));

\\ ================================================================================================
\\ (1) THE CLASSIC TEST VECTOR — the fixed point every Vigenere implementation is checked against.
\\     Mirrors Rocq's `test_vector` (proved by vm_compute; reflexivity).
P  = txt2vec("ATTACKATDAWN");
K  = txt2vec("LEMON");
C  = txt2vec("LXFOPVEFRNHR");
check(enc(P, K) == C,               "test vector: enc(ATTACKATDAWN, LEMON) = LXFOPVEFRNHR");
check(vec2txt(enc(P, K)) == "LXFOPVEFRNHR", "test vector prints the expected ciphertext string");

\\ ================================================================================================
\\ (2) ROUND-TRIP (correctness) — decrypt . encrypt = id.  Mirrors Rocq `roundtrip`.
check(dec(enc(P, K), K) == P,       "round-trip on the test vector: dec(enc(P,K),K) = P");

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
check(rt_fail == 0,                 "round-trip holds on 500 random (msg,key) pairs");

\\ ================================================================================================
\\ (3) ENCRYPTION IS INJECTIVE IN THE PLAINTEXT for a fixed key (a bijection on each position) —
\\     the structural reason decryption is well-defined.  Mirrors Rocq `enc_injective`.
setrand(2);
inj_fail = 0;
for(t = 1, 300, \
  L  = 1 + random(8); \
  kk = vector(L, i, random(26)); \
  p1 = vector(6, i, random(26)); \
  p2 = vector(6, i, random(26)); \
  if((enc(p1, kk) == enc(p2, kk)) != (p1 == p2), inj_fail++) \
);
check(inj_fail == 0,                "enc(.,k) injective: equal ciphertexts <=> equal plaintexts");

printf("\ncorrectness: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS correctness witnesses failed"));
