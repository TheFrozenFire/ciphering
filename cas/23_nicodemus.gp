\\ CAS witnesses (PARI/GP) — NICODEMUS: a two-round substitution-permutation network (SPN).
\\ Cross-checks the Rocq model in ciphering/rocq/Nicodemus.v: the COMPOSITION of a Vigenere
\\ substitution (confusion) and a columnar transposition (diffusion).  Encryption is
\\   nicodemus_enc = columnar_enc . vig_enc     (substitute first, THEN transpose)
\\ and decryption REVERSES the order:
\\   nicodemus_dec = vig_dec . columnar_dec     (undo transpose, THEN undo substitute)
\\ mirroring Nicodemus.nicodemus_enc / nicodemus_dec exactly.
\\
\\ Ground truth (the two objects being composed):
\\   Vigenere (substitution, Z_26):   c_i = (p_i + k_{i mod L}) mod 26   — relabels letters.
\\   Columnar (transposition, Sym(n)): ct[j] = pt[idx[j]] for the columnar read-out index list
\\     idx = concat_{t=0..W-1} [ key[t] + r*W | r = 0..rows-1 ]           — moves positions.
\\   Nicodemus applies Vigenere then Columnar.  n = rows*W (complete columnar).
\\
\\ The witness proves: (1) the fixed test vector matches Rocq's nico_test_vector; (2) round-trip
\\ dec.enc = id on many random cases; (3) THE SPN POINT — the ciphertext is NOT a permutation of
\\ the plaintext (unlike pure transposition) AND the frequency profile is disturbed (unlike pure
\\ substitution): a constant plaintext becomes a multi-letter ciphertext.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation ------------------------------------------------------------------------------
m26(x)      = ((x % 26) + 26) % 26;
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- Vigenere substitution layer (mirrors Vigenere.vig_enc / vig_dec) ---------------------------
vig_enc(p, k) = my(L = #k); vector(#p, i, m26(p[i] + k[(i - 1) % L + 1]));
vig_dec(c, k) = my(L = #k); vector(#c, i, m26(c[i] - k[(i - 1) % L + 1]));

\\ ---- columnar transposition layer (mirrors Columnar.columnar_indices / _enc / _dec) -------------
col_idx(key, W, rows) = my(idx = List());  \
  for(t = 0, W - 1, \
    for(r = 0, rows - 1, \
      listput(idx, key[t + 1] + r * W))); \
  Vec(idx);
inv_idx(idx) = my(n = #idx, inv = vector(n)); \
  for(j = 1, n, inv[idx[j] + 1] = j - 1); \
  inv;
gather(src, idx) = vector(#idx, j, src[idx[j] + 1]);
col_enc(pt, key, W, rows) = gather(pt, col_idx(key, W, rows));
col_dec(ct, key, W, rows) = gather(ct, inv_idx(col_idx(key, W, rows)));

\\ ---- the composite: substitute THEN transpose; decrypt reverses the order -----------------------
nico_enc(msg, vkey, key, W, rows) = col_enc(vig_enc(msg, vkey), key, W, rows);
nico_dec(ct,  vkey, key, W, rows) = vig_dec(col_dec(ct, key, W, rows), vkey);

is_perm(key, W) = (#key == W) && (#Set(key) == W) && (vecmin(key) == 0) && (vecmax(key) == W - 1);
kw2key(s) = my(v = Vecsmall(s), W = #v, ord = vecsort(vector(W, c, [v[c], c]), , 0)); \
  vector(W, t, ord[t][2] - 1);

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — Vigenere key LEMON, columnar keyword ZEBRAS (W=6, rows=4), plaintext
\\     = 24 copies of 'A'.  Mirrors Rocq's `nico_test_vector` / `nico_test_vector_roundtrip`.
VKEY = txt2vec("LEMON");
KEY  = kw2key("ZEBRAS");
check(KEY == [4, 2, 1, 3, 5, 0],   "ZEBRAS gives physical-column read order [4,2,1,3,5,0]");
check(is_perm(KEY, 6),             "ZEBRAS key is a permutation of the 6 columns");

MSG = vector(24, i, 0);            \\ AAAAAAAAAAAAAAAAAAAAAAAA
CT  = nico_enc(MSG, VKEY, KEY, 6, 4);
EXP = [13,11,4,12,12,14,13,11,4,12,14,13,14,13,11,4,11,4,12,14,11,4,12,14];
check(CT == EXP,                   "test vector: nicodemus_enc(24xA, LEMON, ZEBRAS) matches Rocq nico_test_vector");
check(nico_dec(CT, VKEY, KEY, 6, 4) == MSG, "test vector round-trip: dec(enc(P)) = P");

\\ =================================================================================================
\\ (2) ROUND-TRIP (correctness = composition of two correct ciphers).  Mirrors `nicodemus_roundtrip`.
setrand(1);
rt_fail = 0;
for(t = 1, 500, \
  W    = 1 + random(8); \
  rows = 1 + random(8); \
  Lk   = 1 + random(6); \
  perm = vecsort(vector(W, i, [random(10000), i - 1]), , 0); \
  key  = vector(W, i, perm[i][2]); \
  vkey = vector(Lk, i, random(26)); \
  n    = rows * W; \
  msg  = vector(n, i, random(26)); \
  if(!is_perm(key, W), rt_fail++, \
     if(nico_dec(nico_enc(msg, vkey, key, W, rows), vkey, key, W, rows) != msg, rt_fail++)) \
);
check(rt_fail == 0,                "round-trip holds on 500 random (vig key, columnar key, message) triples");

\\ =================================================================================================
\\ (3a) NOT A PERMUTATION OF THE PLAINTEXT (unlike pure transposition).  The substitution layer
\\      changes WHICH letters appear, so the ciphertext multiset differs from the plaintext's.
\\      The all-'A' plaintext is the sharpest witness: sorted(ct) != sorted(msg).  Contrast the
\\      Rocq theorem columnar_is_permutation (pure columnar ALWAYS preserves the multiset).
check(vecsort(CT) != vecsort(MSG), "ciphertext is NOT a permutation of the plaintext (substitution changed the multiset)");
check(!setsearch(Set(MSG), 11) && setsearch(Set(CT), 11), "witness: letter 'L'(=11) is in the ciphertext but not in the plaintext");

\\ (3b) FREQUENCY PROFILE DISTURBED (unlike pure substitution).  A pure substitution of a CONSTANT
\\      string is still constant (one spike); pure transposition of a constant is still constant.
\\      Only the COMPOSITION spreads a single-spike histogram across several letters.
distinct_ct = #Set(CT);
distinct_msg = #Set(MSG);
check(distinct_msg == 1,           "plaintext histogram is a single spike (only 'A' occurs)");
check(distinct_ct  >= 2,           "ciphertext histogram is spread across >= 2 distinct letters (profile disturbed)");
check(distinct_ct  == 5,           "in fact the 24xA ciphertext uses 5 distinct letters {E,L,M,N,O}");

\\ (3c) The SPN really needs BOTH rounds — each alone leaves the constant string constant.
check(#Set(vig_enc(MSG, VKEY)) == 5,        "Vigenere alone on 24xA already spreads to 5 letters (confusion), but ...");
check(#Set(col_enc(MSG, KEY, 6, 4)) == 1,   "... columnar alone on 24xA stays a single spike (transposition can't spread a constant)");

printf("\nnicodemus: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS nicodemus witnesses failed"));
