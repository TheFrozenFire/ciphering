\\ CAS witnesses (PARI/GP) — RAIL FENCE + COLUMN ROUTE.
\\ Cross-checks the Rocq model in ciphering/rocq/Railfence.v: these are the GEOMETRY-STRUCTURED
\\ members of the transposition class.  Like columnar (cas/07) and grille (cas/15), a transposition
\\ is a pure PERMUTATION OF POSITIONS (an element of Sym(n)) — letters are unchanged, only positions
\\ move, so there is NO modulus and NO residue arithmetic on the letters; everything is index
\\ gymnastics on {0,..,n-1}.  What makes THESE valid is that a fixed TRAVERSAL GEOMETRY partitions
\\ the positions: each is visited exactly once.  Neither cipher has a key; the permutation is a pure
\\ function of (R, n) [rail fence] or (W, n) [column route].
\\
\\ Ground truth (the object being modeled), mirroring Railfence.v EXACTLY:
\\   Rail fence: write the message zigzag down R rails and back up (period 2*(R-1)); position i is
\\   on rail  p = i % (2*(R-1)),  rail = p if p < R else 2*(R-1) - p   [ = Railfence.rail_of ].
\\   Read rail 0 top-to-bottom, then rail 1, ..: the read-out index list is the stable partition of
\\   {0,..,n-1} by rail  [ = Railfence.buckets (rail_of R) R n = railfence_indices ].  Encryption is
\\   the GATHER ct[j] = pt[idx[j]]; decryption gathers through the inverse index list.
\\
\\   Column route: write row-major into a W-column grid (position i -> column i%W) and read column
\\   by column.  Index list = partition of {0,..,n-1} by column  [ = Railfence.route_col_indices ].
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Index arithmetic is kept 0-based; we only
\\ add 1 when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- text <-> residue vectors (letters are opaque; residues are just a convenient encoding) ------
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- which rail a position sits on (0-based), mirroring Railfence.rail_of ------------------------
rail_of(R, i) = if(R <= 1, 0, my(cyc = 2*(R - 1), p = i % cyc); if(p < R, p, cyc - p));

\\ ---- buckets: stable partition of {0,..,n-1} by a key f into buckets 0..B-1 ----------------------
\\ mirrors Railfence.buckets f B n = flat_map over k of (positions with f(i)=k, increasing).
buckets(f, B, n) = my(idx = List()); \
  for(k = 0, B - 1, for(i = 0, n - 1, if(f(i) == k, listput(idx, i)))); \
  Vec(idx);

\\ ---- the two read-out index lists (0-based), mirroring Railfence.railfence_indices / route_col_indices
railfence_idx(R, n) = buckets((i -> rail_of(R, i)), R, n);
route_col_idx(W, n) = buckets((i -> i % W), W, n);

\\ ---- inverse of an index list (0-based): inv[idx[j]] = j -----------------------------------------
inv_idx(idx) = my(m = #idx, inv = vector(m)); \
  for(j = 1, m, inv[idx[j] + 1] = j - 1); \
  inv;

\\ ---- encrypt / decrypt as gathers ---------------------------------------------------------------
gather(src, idx) = vector(#idx, j, src[idx[j] + 1]);
railfence_enc(pt, R, n) = gather(pt, railfence_idx(R, n));
railfence_dec(ct, R, n) = gather(ct, inv_idx(railfence_idx(R, n)));
route_col_enc(pt, W, n) = gather(pt, route_col_idx(W, n));
route_col_dec(ct, W, n) = gather(ct, inv_idx(route_col_idx(W, n)));

\\ ---- is a 0-based list a permutation of {0,..,m-1}? ----------------------------------------------
is_perm_of(v, m) = (#v == m) && (vecsort(v) == vector(m, i, i - 1));

\\ =================================================================================================
\\ (1) THE FIXED RAIL-FENCE TEST VECTOR — the textbook example: WEAREDISCOVEREDFLEEATONCE
\\     (25 letters), R = 3 rails, gives WECRLTEERDSOEEFEAOCAIVDEN.  Mirrors Rocq's `railfence3_*`.
IDX3 = railfence_idx(3, 25);
check(IDX3 == [0,4,8,12,16,20,24, 1,3,5,7,9,11,13,15,17,19,21,23, 2,6,10,14,18,22], \
      "3-rail read-out on n=25 = [0,4,..,24, 1,3,..,23, 2,6,..,22] (matches railfence3_indices_value)");
check(is_perm_of(IDX3, 25), \
      "3-rail index list is a permutation of {0,..,24} (matches railfence3_key_is_perm)");

P = txt2vec("WEAREDISCOVEREDFLEEATONCE");
C = txt2vec("WECRLTEERDSOEEFEAOCAIVDEN");
check(railfence_enc(P, 3, 25) == C, \
      "test vector: enc(WEAREDISCOVEREDFLEEATONCE, 3 rails) = WECRLTEERDSOEEFEAOCAIVDEN");
check(vec2txt(railfence_enc(P, 3, 25)) == "WECRLTEERDSOEEFEAOCAIVDEN", \
      "test vector prints the expected ciphertext string");
check(railfence_dec(C, 3, 25) == P, "test vector round-trip: dec(enc(P)) = P (railfence3_test_vector_roundtrip)");

\\ =================================================================================================
\\ (2) EVERY POSITION LANDS ON A RAIL < R (the key-in-range fact, Rocq `rail_of_bound`) — this is
\\     WHY the partition covers exactly R buckets.
rb_fail = 0;
for(R = 1, 12, for(i = 0, 200, if(!(rail_of(R, i) < R), rb_fail++)));
check(rb_fail == 0, "rail_of(R,i) < R for R = 1..12, i = 0..200 (rail_of_bound)");

\\ =================================================================================================
\\ (3) THE INDEX LIST IS A PERMUTATION OF {0,..,n-1} (structural core, Rocq `railfence_key_perm`):
\\     the zigzag visits every position exactly once, so decryption is well defined.
setrand(1);
idx_fail = 0;
for(t = 1, 400, \
  R = 1 + random(10); \
  n = 1 + random(60); \
  if(!is_perm_of(railfence_idx(R, n), n), idx_fail++) \
);
check(idx_fail == 0, "rail-fence index list is a permutation of {0,..,n-1} on 400 random (R, n)");

\\ =================================================================================================
\\ (4) ROUND-TRIP (correctness, Rocq `railfence_roundtrip`) — dec . enc = id over many random cases.
setrand(2);
rt_fail = 0;
for(t = 1, 400, \
  R = 1 + random(10); \
  n = 1 + random(60); \
  msg = vector(n, i, random(26)); \
  if(railfence_dec(railfence_enc(msg, R, n), R, n) != msg, rt_fail++) \
);
check(rt_fail == 0, "rail-fence round-trip holds on 400 random (R, n, message) cases");

\\ =================================================================================================
\\ (5) LETTER MULTISET IS PRESERVED — a transposition only moves letters (Rocq `railfence_is_permutation`).
setrand(3);
ms_fail = 0;
for(t = 1, 400, \
  R = 1 + random(10); \
  n = 1 + random(60); \
  msg = vector(n, i, random(26)); \
  if(vecsort(railfence_enc(msg, R, n)) != vecsort(msg), ms_fail++) \
);
check(ms_fail == 0, "rail-fence ciphertext is a permutation of plaintext (same multiset) on 400 random cases");

\\ =================================================================================================
\\ (6) SANITY: with R = 1 (or R >= n) the rail fence is the IDENTITY — a single rail (resp. the
\\     down-stroke never turns), so the read-out is 0,1,..,n-1 and enc = pt.  A non-vacuity check
\\     that our zigzag degenerates correctly at the boundaries.
check(railfence_idx(1, 10) == vector(10, i, i - 1), "R = 1 gives the identity permutation (single rail)");
check(railfence_enc(P, 1, 25) == P,                 "R = 1 leaves the message unchanged");
check(railfence_idx(25, 10) == vector(10, i, i - 1), "R >= n gives the identity (down-stroke never returns)");

\\ =================================================================================================
\\ (7) COLUMN ROUTE — write row-major into a W-column grid, read column by column (Rocq `route_col_*`).
\\     WEAREDISCOVEREDFLEEATONC (24 letters), W = 4.  Index list is the partition by column i%W.
IDXR4 = route_col_idx(4, 24);
check(IDXR4 == [0,4,8,12,16,20, 1,5,9,13,17,21, 2,6,10,14,18,22, 3,7,11,15,19,23], \
      "4-column route read-out on n=24 = column-by-column partition (matches route_col4_indices_value)");
check(is_perm_of(IDXR4, 24), \
      "4-column route index list is a permutation of {0,..,23} (matches route_col4_key_is_perm)");
PR = txt2vec("WEAREDISCOVEREDFLEEATONC");
check(route_col_dec(route_col_enc(PR, 4, 24), 4, 24) == PR, \
      "column-route round-trip: dec(enc(P)) = P (route_col4_test_vector_roundtrip)");

\\ column route is a permutation and round-trips over many random (W, n) with W | n (a full grid).
setrand(4);
cr_fail = 0;
for(t = 1, 400, \
  W    = 1 + random(8); \
  rows = 1 + random(8); \
  n    = W * rows; \
  msg  = vector(n, i, random(26)); \
  if(!is_perm_of(route_col_idx(W, n), n), cr_fail++, \
     if(route_col_dec(route_col_enc(msg, W, n), W, n) != msg, cr_fail++)) \
);
check(cr_fail == 0, "column route: index list is a permutation and round-trips on 400 random full grids");

printf("\nrailfence: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS railfence/route witnesses failed"));
