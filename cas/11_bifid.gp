\\ CAS witnesses (PARI/GP) — BIFID, a FRACTIONATION / DIFFUSION cipher (full-length model).
\\ Cross-checks the Rocq model in ciphering/rocq/Bifid.v.
\\
\\ Ground truth (the object being modeled):
\\   5x5 Polybius square, I/J merged, 25 letters.  Canonical square = row-major identity:
\\   letter value v in 0..24 sits at (row, col) = (v \ 5, v % 5), and (r,c) -> 5*r + c.
\\   FULL-LENGTH bifid (period = whole message length n):
\\     (1) each letter v -> two coords (r, c);
\\     (2) the "split" sequence is ALL rows in order, THEN all cols in order:
\\           S = [r_0,..,r_{n-1}, c_0,..,c_{n-1}]  (length 2n);
\\     (3) read S off in PAIRS -> output letter j has coords (S[2j], S[2j+1]) = value 5*S[2j]+S[2j+1].
\\   Decryption reverses steps (1)-(3).
\\
\\ This mirrors Bifid.split_letter/join_coords/to_coords/from_coords/split_idx/bifid_enc/bifid_dec
\\ EXACTLY.  We implement it BOTH ways and cross-check them:
\\   (A) directly (rows-then-cols, re-pair), and
\\   (B) via the position-permutation index list split_idx (the Rocq route: gather the natural-order
\\       2n-coordinate list through split_idx, then re-pair), plus its inverse for decryption.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Model arithmetic stays 0-based; we add 1
\\ only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- text <-> residue vectors on the 25-letter (I/J merged) alphabet ------------------------------
\\ Encoding: A..H = 0..7, then I and J both -> 8, K..Z -> 9..24 (the classic I/J merge).
let2val(ch) = my(x = ch - 65); if(x >= 9, x - 1, if(x == 9, 8, x));  \\ 'A'=65; J(=9)->8, K..->9..
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, let2val(v[i]));

\\ ---- the square as a coordinate bijection (mirrors split_letter / join_coords) --------------------
split_letter(v) = [v \ 5, v % 5];       \\ [row, col]
join_coords(r, c) = 5 * r + c;

\\ ---- to_coords: natural-order coord list [r0,c0,r1,c1,...] (mirrors Bifid.to_coords) --------------
to_coords(msg) = my(L = List()); \
  for(i = 1, #msg, my(rc = split_letter(msg[i])); listput(L, rc[1]); listput(L, rc[2])); \
  Vec(L);

\\ ---- from_coords: read a coord list in PAIRS, recombining (mirrors Bifid.from_coords) -------------
from_coords(cs) = my(n = #cs \ 2); vector(n, j, join_coords(cs[2*j - 1], cs[2*j]));

\\ =================================================================================================
\\ (A) DIRECT bifid: rows-then-cols split, then re-pair.
bifid_enc_direct(msg) = my(n = #msg, rows = vector(n), cols = vector(n)); \
  for(i = 1, n, my(rc = split_letter(msg[i])); rows[i] = rc[1]; cols[i] = rc[2]); \
  from_coords(concat(rows, cols));

\\ Decryption (direct): the ciphertext's 2n coords, read in the split order, are exactly
\\ [r0,..,r_{n-1}, c0,..,c_{n-1}]; so the first n coords are the plaintext rows, the last n the cols.
bifid_dec_direct(ct) = my(n = #ct, cc = to_coords(ct)); \
  vector(n, i, join_coords(cc[i], cc[n + i]));

\\ =================================================================================================
\\ (B) PERMUTATION route: split_idx is a fixed permutation of the 2n coordinate slots.
\\     output position p (0-based) draws from natural-order coord position:
\\        p < n        -> 2*p         (row of input letter p)
\\        n <= p < 2n  -> 2*(p-n)+1   (col of input letter p-n)
\\     Mirrors Bifid.split_idx (0-based).
split_idx(n) = vector(2*n, k, my(p = k - 1); if(p < n, 2*p, 2*(p - n) + 1));

inv_idx(idx) = my(m = #idx, inv = vector(m)); \
  for(j = 1, m, inv[idx[j] + 1] = j - 1); \
  inv;

gather(src, idx) = vector(#idx, j, src[idx[j] + 1]);    \\ idx 0-based, +1 to read PARI vector

bifid_enc_perm(msg) = my(n = #msg); from_coords(gather(to_coords(msg), split_idx(n)));
bifid_dec_perm(ct)  = my(n = #ct);  from_coords(gather(to_coords(ct), inv_idx(split_idx(n))));

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — message "HELLO" on the canonical square.  Mirrors Rocq
\\     `bifid_test_vector` (proved by vm_compute; reflexivity).
MSG = [7, 4, 10, 10, 13];        \\ H E L L O  (values on the canonical I/J-merged square)
CT  = [5, 12, 12, 20, 3];        \\ expected ciphertext values (matches Rocq ct_HELLO)
check(bifid_enc_direct(MSG) == CT,       "test vector: enc(HELLO) = [5,12,12,20,3]  (direct)");
check(bifid_enc_perm(MSG)   == CT,       "test vector: enc(HELLO) = [5,12,12,20,3]  (permutation route)");
check(bifid_dec_direct(CT)  == MSG,      "test vector round-trip: dec(enc(HELLO)) = HELLO  (direct)");
check(bifid_dec_perm(CT)    == MSG,      "test vector round-trip: dec(enc(HELLO)) = HELLO  (permutation route)");
check(txt2vec("HELLO") == MSG,           "HELLO encodes to [7,4,10,10,13] on the I/J-merged alphabet");

\\ =================================================================================================
\\ (2) ROUND-TRIP (correctness) — dec . enc = id over many random messages.  Mirrors Rocq
\\     `bifid_roundtrip`.  Letters are residues 0..24 (all in range).
setrand(1);
rt_fail = 0;
for(t = 1, 800, \
  n   = 1 + random(20); \
  msg = vector(n, i, random(25)); \
  if(bifid_dec_direct(bifid_enc_direct(msg)) != msg, rt_fail++) \
);
check(rt_fail == 0,               "round-trip (direct) holds on 800 random messages, letters 0..24");

\\ =================================================================================================
\\ (3) THE TWO IMPLEMENTATIONS AGREE — the direct rows-then-cols construction and the
\\     position-permutation (split_idx) route compute the same cipher.  This is the cross-check that
\\     the Rocq permutation MODEL equals the plain description of bifid.
setrand(2);
agree_fail = 0;
for(t = 1, 800, \
  n   = 1 + random(20); \
  msg = vector(n, i, random(25)); \
  if(bifid_enc_direct(msg) != bifid_enc_perm(msg), agree_fail++, \
     if(bifid_dec_direct(bifid_enc_direct(msg)) != bifid_dec_perm(bifid_enc_perm(msg)), agree_fail++)) \
);
check(agree_fail == 0,            "direct and permutation-route implementations agree on 800 random messages");

\\ =================================================================================================
\\ (4) split_idx IS A PERMUTATION of {0,..,2n-1} — the structural core (Rocq `split_idx_is_perm`):
\\     the reshuffle visits every coordinate slot exactly once, WHY decryption is well defined.
setrand(3);
idx_fail = 0;
for(t = 1, 400, \
  n   = 1 + random(20); \
  idx = split_idx(n); \
  if(vecsort(idx) != vector(2*n, i, i - 1), idx_fail++) \
);
check(idx_fail == 0,              "split_idx(n) is a permutation of {0,..,2n-1} on 400 random n");

\\ =================================================================================================
\\ (5) DIFFUSION — changing ONE plaintext letter changes (up to) TWO ciphertext letters.  This is
\\     the defining FRACTIONATION behaviour: each output letter's row and col come from different
\\     input letters, so one input touches two outputs.  (For a substitution it would change exactly
\\     one output letter; for a pure transposition it would change exactly one, at a moved position.)
\\     We check: a single-letter change alters at least 1 and at most 2 ciphertext letters, and for a
\\     "generic" interior position (not the very first/last) it changes EXACTLY two often enough that
\\     the mean is strictly above one — behaviour impossible for substitution/transposition.
setrand(4);
diff_fail = 0; twocount = 0; trials = 0;
for(t = 1, 1000, \
  n   = 4 + random(16); \
  msg = vector(n, i, random(25)); \
  pos = 1 + random(n); \
  new = random(25); \
  if(new == msg[pos], new = (new + 1) % 25); \
  msg2 = msg; msg2[pos] = new; \
  c1 = bifid_enc_direct(msg); c2 = bifid_enc_direct(msg2); \
  d  = sum(i = 1, n, (c1[i] != c2[i])); \
  if(d < 1 || d > 2, diff_fail++); \
  twocount += (d == 2); trials++ \
);
check(diff_fail == 0,             "one plaintext change alters between 1 and 2 ciphertext letters on 1000 cases");
check(twocount > 0,               "at least sometimes it alters exactly TWO (fractionation diffuses; substitution/transposition never do)");

\\ =================================================================================================
\\ (6) NOT A TRANSPOSITION — bifid does NOT merely permute the plaintext letters (its ciphertext is
\\     generally a DIFFERENT multiset), distinguishing fractionation from the transposition class.
setrand(5);
found_diff_multiset = 0;
for(t = 1, 500, \
  n   = 3 + random(10); \
  msg = vector(n, i, random(25)); \
  ct  = bifid_enc_direct(msg); \
  if(vecsort(ct) != vecsort(msg), found_diff_multiset++) \
);
check(found_diff_multiset > 0,    "ciphertext multiset differs from plaintext on some cases (bifid is NOT a transposition)");

printf("\nbifid: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS bifid witnesses failed"));
