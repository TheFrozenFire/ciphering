\\ CAS witnesses (PARI/GP) — COMPLETE COLUMNAR TRANSPOSITION.
\\ Cross-checks the Rocq model in ciphering/rocq/Columnar.v: a transposition cipher is a
\\ pure PERMUTATION OF POSITIONS (an element of Sym(n)) — the letters are unchanged, only
\\ their positions move.  So (unlike Vigenere/Beaufort) there is NO modulus and NO residue
\\ arithmetic here; everything is index gymnastics on {0,..,n-1}.
\\
\\ Ground truth (the object being modeled):
\\   Width W, key = a permutation of the columns {0,..,W-1} giving the READ-OUT ORDER of the
\\   physical columns.  Message length n = rows*W (complete columnar).  Row-major layout:
\\   plaintext position (r,c) = r*W + c.  Read columns in key order, each top to bottom:
\\   the letter emitted at output position t*rows + r is the plaintext at key[t] + r*W.
\\   So encryption is the GATHER  ct[j] = pt[idx[j]]  through the index list
\\       idx = concat over t=0..W-1 of [ key[t] + r*W | r = 0..rows-1 ].
\\   Decryption gathers through the inverse index list.  These mirror
\\   Columnar.columnar_enc / columnar_dec / columnar_indices in the Rocq model EXACTLY.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  We keep the MODEL 0-based inside
\\ the index arithmetic and only add 1 when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- text <-> residue vectors (letters are opaque; residues are just a convenient encoding) -----
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- the columnar index list (0-based positions), mirroring Columnar.columnar_indices ----------
\\ key is a 0-based read-order list (length W); returns a length W*rows list of source positions.
col_idx(key, W, rows) = my(idx = List());  \
  for(t = 0, W - 1, \
    for(r = 0, rows - 1, \
      listput(idx, key[t + 1] + r * W))); \
  Vec(idx);

\\ ---- inverse of an index list (0-based): inv[idx[j]] = j -----------------------------------------
inv_idx(idx) = my(n = #idx, inv = vector(n)); \
  for(j = 1, n, inv[idx[j] + 1] = j - 1); \
  inv;

\\ ---- encrypt / decrypt as gathers, mirroring Columnar.columnar_enc / columnar_dec ---------------
\\ pt, ct are 0-based-content vectors; indices inside are 0-based, +1 to read the PARI vector.
gather(src, idx) = vector(#idx, j, src[idx[j] + 1]);
col_enc(pt, key, W, rows) = gather(pt, col_idx(key, W, rows));
col_dec(ct, key, W, rows) = gather(ct, inv_idx(col_idx(key, W, rows)));

\\ ---- is a 0-based list a permutation of {0,..,W-1}? ----------------------------------------------
is_perm(key, W) = (#key == W) && (#Set(key) == W) && (vecmin(key) == 0) && (vecmax(key) == W - 1);

\\ keyword -> 0-based physical-column read order (columns sorted by keyword letter, ties by index).
kw2key(s) = my(v = Vecsmall(s), W = #v, ord = vecsort(vector(W, c, [v[c], c]), , 0)); \
  vector(W, t, ord[t][2] - 1);

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — keyword ZEBRAS, message WEAREDISCOVEREDFLEEATONC (24 letters, W=6,
\\     rows=4).  Mirrors Rocq's `columnar_test_vector` (proved by vm_compute; reflexivity).
KW   = "ZEBRAS";
KEY  = kw2key(KW);
check(KEY == [4, 2, 1, 3, 5, 0],    "ZEBRAS gives physical-column read order [4,2,1,3,5,0]");
check(is_perm(KEY, 6),              "ZEBRAS key is a permutation of the 6 columns");

P  = txt2vec("WEAREDISCOVEREDFLEEATONC");
C  = txt2vec("EVLNACDTESEAROFODEECWIRE");
check(col_enc(P, KEY, 6, 4) == C,   "test vector: enc(WEAREDISCOVEREDFLEEATONC, ZEBRAS) = EVLNACDTESEAROFODEECWIRE");
check(vec2txt(col_enc(P, KEY, 6, 4)) == "EVLNACDTESEAROFODEECWIRE", "test vector prints the expected ciphertext string");
check(col_dec(C, KEY, 6, 4) == P,   "test vector round-trip: dec(enc(P)) = P");

\\ =================================================================================================
\\ (2) ROUND-TRIP (correctness) — dec . enc = id over many random (key permutation, message).
\\     Mirrors Rocq `columnar_roundtrip`.  Message length is always a multiple of W.
setrand(1);
rt_fail = 0;
for(t = 1, 500, \
  W    = 1 + random(8); \
  rows = 1 + random(8); \
  perm = vecsort(vector(W, i, [random(10000), i - 1]), , 0); \
  key  = vector(W, i, perm[i][2]); \
  n    = rows * W; \
  msg  = vector(n, i, random(26)); \
  if(!is_perm(key, W), rt_fail++, \
     if(col_dec(col_enc(msg, key, W, rows), key, W, rows) != msg, rt_fail++)) \
);
check(rt_fail == 0,                 "round-trip holds on 500 random (key permutation, message) pairs, n = rows*W");

\\ =================================================================================================
\\ (3) LETTER MULTISET IS PRESERVED — a transposition only moves letters, so the ciphertext is a
\\     PERMUTATION of the plaintext (same multiset).  Mirrors Rocq `columnar_is_permutation`.
setrand(2);
ms_fail = 0;
for(t = 1, 500, \
  W    = 1 + random(8); \
  rows = 1 + random(8); \
  perm = vecsort(vector(W, i, [random(10000), i - 1]), , 0); \
  key  = vector(W, i, perm[i][2]); \
  n    = rows * W; \
  msg  = vector(n, i, random(26)); \
  ct   = col_enc(msg, key, W, rows); \
  if(vecsort(ct) != vecsort(msg), ms_fail++) \
);
check(ms_fail == 0,                 "ciphertext is a permutation of plaintext (same multiset) on 500 random cases");

\\ =================================================================================================
\\ (4) THE INDEX LIST IS A PERMUTATION OF {0,..,n-1} — the structural core (Rocq `columnar_key_perm`):
\\     the read-out order visits every position exactly once, which is WHY decryption is well defined.
setrand(3);
idx_fail = 0;
for(t = 1, 300, \
  W    = 1 + random(8); \
  rows = 1 + random(8); \
  perm = vecsort(vector(W, i, [random(10000), i - 1]), , 0); \
  key  = vector(W, i, perm[i][2]); \
  n    = rows * W; \
  idx  = col_idx(key, W, rows); \
  if(vecsort(idx) != vector(n, i, i - 1), idx_fail++) \
);
check(idx_fail == 0,                "columnar index list is a permutation of {0,..,n-1} on 300 random cases");

printf("\ncolumnar: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS columnar witnesses failed"));
