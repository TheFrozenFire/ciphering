\\ CAS witnesses (PARI/GP) — TURNING (FLEISSNER) GRILLE + SWAGMAN.
\\ Cross-checks the Rocq model in ciphering/rocq/Grille.v: these are the SYMMETRY-STRUCTURED
\\ members of the transposition class.  Like columnar (cas/07), a transposition is a pure
\\ PERMUTATION OF POSITIONS (an element of Sym(n)) — letters are unchanged, only positions move,
\\ so there is NO modulus and NO residue arithmetic; everything is index gymnastics on {0,..,n-1}.
\\ What makes THESE valid is a symmetry that PARTITIONS the grid:
\\   - grille: the cyclic group C4 (four 90-degree turns of the stencil),
\\   - swagman: a k x k Latin square.
\\
\\ Ground truth (the object being modeled), mirroring Grille.v EXACTLY:
\\   Grille on an n x n board (n even), cell (r,c) = r*n + c.  A 90-degree CW turn sends
\\   cell -> (cell%n)*n + (n-1 - cell\n)  [ = Grille.rot ].  Holes = n^2/4 cells.  The read-out
\\   index list is  holes, rot(holes), rot^2(holes), rot^3(holes)  concatenated
\\   [ = Grille.grille_indices ].  Encryption is the GATHER ct[j] = pt[idx[j]]; decryption
\\   gathers through the inverse index list.  The grille is VALID iff idx is a permutation of
\\   {0,..,n^2-1} (the four turns partition the board) — Grille.valid_grille / grille_key_perm.
\\
\\   Swagman on one k x k block, cell (r,c) = r*k + c.  With Latin square L, output cell (i,c)
\\   reads source (L[i][c], c): idx = [ L[i][c]*k + c | i,c ]  [ = Grille.swagman_indices ].
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Index arithmetic is kept 0-based; we
\\ only add 1 when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- the grille rotation on cell indices (0-based), mirroring Grille.rot -------------------------
rot(n, cell) = (cell % n) * n + (n - 1 - cell \ n);
rotk(n, k, cell) = my(x = cell); for(j = 1, k, x = rot(n, x)); x;

\\ ---- the grille read-out index list (0-based), mirroring Grille.grille_indices ------------------
\\ holes is a 0-based cell list; returns holes, rot(holes), rot^2(holes), rot^3(holes) concatenated.
grille_idx(n, holes) = concat(vector(4, k, apply(c -> rotk(n, k - 1, c), holes)));

\\ ---- inverse of an index list (0-based): inv[idx[j]] = j -----------------------------------------
inv_idx(idx) = my(m = #idx, inv = vector(m)); \
  for(j = 1, m, inv[idx[j] + 1] = j - 1); \
  inv;

\\ ---- encrypt / decrypt as gathers ---------------------------------------------------------------
gather(src, idx) = vector(#idx, j, src[idx[j] + 1]);
grille_enc(pt, n, holes) = gather(pt, grille_idx(n, holes));
grille_dec(ct, n, holes) = gather(ct, inv_idx(grille_idx(n, holes)));

\\ ---- is a 0-based list a permutation of {0,..,m-1}? ----------------------------------------------
is_perm_of(v, m) = (#v == m) && (vecsort(v) == vector(m, i, i - 1));

\\ ---- build a VALID grille: one cell from each C4-orbit of an n x n board -------------------------
grille_holes(n) = my(seen = vector(n*n), holes = List()); \
  for(c = 0, n*n - 1, if(!seen[c + 1], \
    listput(holes, c); \
    my(x = c); until(x == c, seen[x + 1] = 1; x = rot(n, x)); seen[c + 1] = 1)); \
  Vec(holes);

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — 4x4 board, holes [0,1,2,5].  Mirrors Rocq's `grille4_*`.
N4    = 4;
HOLES = [0, 1, 2, 5];
IDX4  = grille_idx(N4, HOLES);
check(IDX4 == [0, 1, 2, 5, 3, 7, 11, 6, 15, 14, 13, 10, 12, 8, 4, 9], \
      "4x4 grille read-out = [0,1,2,5, 3,7,11,6, 15,14,13,10, 12,8,4,9] (matches grille4_indices_value)");
check(is_perm_of(IDX4, 16), \
      "4x4 grille index list is a permutation of {0,..,15} (matches grille4_key_is_perm)");
check(grille_holes(N4) == HOLES, \
      "one-cell-per-C4-orbit hole picker yields [0,1,2,5]");

\\ ABCDEFGHIJKLMNOP as residues A=0..P=15 (matches msg_ABCD / ct_grille4 in Grille.v)
P4 = vector(16, i, i - 1);
C4EXP = [0, 1, 2, 5, 3, 7, 11, 6, 15, 14, 13, 10, 12, 8, 4, 9];
check(grille_enc(P4, N4, HOLES) == C4EXP,   "test vector: enc(ABC..P) = [0,1,2,5,3,7,11,6,15,14,13,10,12,8,4,9] (grille4_test_vector)");
check(grille_dec(C4EXP, N4, HOLES) == P4,   "test vector round-trip: dec(enc(P)) = P (grille4_test_vector_roundtrip)");

\\ =================================================================================================
\\ (2) THE PARTITION PROPERTY (the structural core, Rocq `grille_key_perm`) — for every even n and
\\     a one-cell-per-orbit hole set, the four turns partition the board: idx is a permutation of
\\     {0,..,n^2-1}.  This is WHY decryption is well defined.
one_partition(n) = my(holes = grille_holes(n)); \
  (#holes == n*n/4) && is_perm_of(grille_idx(n, holes), n*n);
part_fail = 0;
for(t = 1, 6, if(!one_partition(2 * t), part_fail++));
check(part_fail == 0, "for n = 2,4,6,8,10,12: #holes = n^2/4 and the 4 turns partition the n^2 cells");

\\ =================================================================================================
\\ (3) ROUND-TRIP (correctness, Rocq `grille_roundtrip`) — dec . enc = id over many random boards
\\     and random one-per-orbit hole choices (each a genuinely different valid grille).
\\ A random valid grille: pick a random cell from each C4-orbit as the hole (a helper keeps the
\\ nested orbit walk out of the driver loop — the multi-line for(...) footgun bites hardest there).
rand_grille_holes(n) = my(seen = vector(n*n), holes = List(), orbit, x); \
  for(c = 0, n*n - 1, \
    if(!seen[c + 1], \
      orbit = [c]; x = rot(n, c); \
      while(x != c, orbit = concat(orbit, [x]); x = rot(n, x)); \
      listput(holes, orbit[1 + random(#orbit)]); \
      for(i = 1, #orbit, seen[orbit[i] + 1] = 1))); \
  Vec(holes);
one_grille_rt(n) = my(holes = rand_grille_holes(n), idx = grille_idx(n, holes), \
                      msg = vector(n*n, i, random(26))); \
  is_perm_of(idx, n*n) && (grille_dec(grille_enc(msg, n, holes), n, holes) == msg);
setrand(1);
rt_fail = 0;
for(t = 1, 400, if(!one_grille_rt(2 * (1 + random(5))), rt_fail++));
check(rt_fail == 0, "grille round-trip holds on 400 random (board, one-per-orbit hole set, message) cases");

\\ =================================================================================================
\\ (4) LETTER MULTISET IS PRESERVED — a transposition only moves letters (Rocq `grille_is_permutation`).
one_multiset(n) = my(holes = grille_holes(n), msg = vector(n*n, i, random(26))); \
  vecsort(grille_enc(msg, n, holes)) == vecsort(msg);
setrand(2);
ms_fail = 0;
for(t = 1, 400, if(!one_multiset(2 * (1 + random(5))), ms_fail++));
check(ms_fail == 0, "ciphertext is a permutation of plaintext (same multiset) on 400 random grilles");

\\ =================================================================================================
\\ (5) A NON-PARTITION STENCIL IS NOT A VALID GRILLE — the constraint has teeth.  If two holes lie
\\     in the SAME C4-orbit (e.g. holes [0,3] on a 4x4, both in orbit {0,3,15,12}), the read-out
\\     collides and is NOT a permutation — so no valid transposition.  (Sanity that our check is
\\     not vacuously true.)
BADH = [0, 3, 1, 5];   \\ 0 and 3 share an orbit
check(!is_perm_of(grille_idx(4, BADH), 16), \
      "a stencil with two holes in one C4-orbit fails is_perm (constraint is non-vacuous)");

\\ =================================================================================================
\\ (6) SWAGMAN — one k x k block permuted by a Latin square (Rocq `swagman_*`).
\\     idx = [ L[i][c]*k + c | i = 0..k-1, c = 0..k-1 ], mirroring Grille.swagman_indices.
swagman_idx(k, L) = my(idx = List()); \
  for(i = 0, k - 1, for(c = 0, k - 1, listput(idx, L[i + 1][c + 1] * k + c))); \
  Vec(idx);
swagman_enc(pt, k, L) = gather(pt, swagman_idx(k, L));
swagman_dec(ct, k, L) = gather(ct, inv_idx(swagman_idx(k, L)));

\\ cyclic Latin square of order 3, matching swagman3_L in Grille.v
L3 = [[0, 1, 2], [1, 2, 0], [2, 0, 1]];
SIDX3 = swagman_idx(3, L3);
check(SIDX3 == [0, 4, 8, 3, 7, 2, 6, 1, 5], "swagman 3x3 read-out = [0,4,8,3,7,2,6,1,5] (matches swagman3_indices_value)");
check(is_perm_of(SIDX3, 9), "swagman 3x3 index list is a permutation of {0,..,8} (matches swagman3_key_is_perm)");
PS3 = vector(9, i, i - 1);
CS3 = [0, 4, 8, 3, 7, 2, 6, 1, 5];
check(swagman_enc(PS3, 3, L3) == CS3, "swagman test vector: enc(0..8) = [0,4,8,3,7,2,6,1,5] (swagman3_test_vector)");
check(swagman_dec(CS3, 3, L3) == PS3, "swagman test vector round-trip: dec(enc(P)) = P (swagman3_test_vector_roundtrip)");

\\ random Latin squares (cyclic family L[i][c] = (i + c + shift) % k) -> always a valid transposition
cyclic_latin(k, sh) = vector(k, i, vector(k, c, ((i - 1) + (c - 1) + sh) % k));
one_swagman_rt(k, sh) = my(L = cyclic_latin(k, sh), idx = swagman_idx(k, L), \
                          msg = vector(k*k, i, random(26))); \
  is_perm_of(idx, k*k) && (swagman_dec(swagman_enc(msg, k, L), k, L) == msg);
setrand(3);
sw_fail = 0;
for(t = 1, 300, my(k = 2 + random(6)); if(!one_swagman_rt(k, random(k)), sw_fail++));
check(sw_fail == 0, "swagman: cyclic-Latin-square read-out is a permutation and round-trips on 300 random (k, shift, msg)");

printf("\ngrille: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS grille/swagman witnesses failed"));
