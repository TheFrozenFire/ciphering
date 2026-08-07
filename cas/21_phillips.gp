\\ CAS witnesses (PARI/GP) — PHILLIPS cipher (period-8 polyalphabetic from ONE 5x5 keyed square).
\\ Cross-checks the Rocq model in ciphering/rocq/Phillips.v.
\\
\\ Ground truth (verified against dcode.fr's Phillips construction):
\\   ONE 5x5 keyed square (Z omitted, 25 letters A..Y) yields EIGHT related grids by row SWAPS:
\\     grid1 [0,1,2,3,4] (base); grids 2-5 = base with row0 swapped with rows 1,2,3,4;
\\     grids 6-8 = grid5 with row0 swapped with rows 1,2,3.  Row orders (0-based rows):
\\       1:[0,1,2,3,4] 2:[1,0,2,3,4] 3:[2,1,0,3,4] 4:[3,1,2,0,4]
\\       5:[4,1,2,3,0] 6:[1,4,2,3,0] 7:[2,1,4,3,0] 8:[3,1,2,4,0]
\\   Within a grid a letter at position (r,c) is enciphered to the letter at ((r+1)%5,(c+1)%5)
\\   (diagonally DOWN-and-RIGHT, wrapping at bottom row / right column); decrypt is (r-1,c-1).
\\   The message is cut into blocks of 5; block i (0-based) uses grid (i mod 8) -> period 40.
\\
\\ Alphabet A=0..Y=24 (Z=25 omitted).  Base square for keyword PHILLIPS (dups removed -> P H I L S,
\\ then A B C D E F G J K M N O Q R T U V W X Y), row-major = base below.  Mirrors Rocq base_sq,
\\ row_orders, grid, phil_alpha, sched, phil_enc/phil_dec EXACTLY.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  PARI vectors are 1-based; the model is
\\ 0-based — index arithmetic stays 0-based, +1 only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- the base square and the eight row orders (mirror Rocq base_sq / row_orders) ---------------
base = [15,7,8,11,18, 0,1,2,3,4, 5,6,9,10,12, 13,14,16,17,19, 20,21,22,23,24];
roworders = [[0,1,2,3,4],[1,0,2,3,4],[2,1,0,3,4],[3,1,2,0,4], \
             [4,1,2,3,0],[1,4,2,3,0],[2,1,4,3,0],[3,1,2,4,0]];

\\ grid s (0-based, 0..7): reorder base rows by roworders[s+1] (mirror Rocq reorder_rows / grid).
gridOf(s) = my(rp = roworders[s+1]); \
  vector(25, i, my(p = i-1, r = p\5, c = p%5); base[rp[r+1]*5 + c + 1]);

\\ ---- the down-right position step and its inverse (mirror Rocq step_dr / step_ul) ---------------
posIn(g, l) = my(k); for(k = 1, 25, if(g[k] == l, return(k-1))); -1;   \\ position of letter l in g
stepdr(p) = my(r = p\5, c = p%5); ((r+1)%5)*5 + (c+1)%5;
stepul(p) = my(r = p\5, c = p%5); ((r+4)%5)*5 + (c+4)%5;

\\ per-grid enciphering / deciphering of a single LETTER (mirror Rocq phil_alpha inverse pair).
encL(g, l) = g[stepdr(posIn(g, l)) + 1];
decL(g, l) = g[stepul(posIn(g, l)) + 1];

\\ ---- the period-8 block schedule and the full message cipher (mirror Rocq sched / phil_enc) -----
sched(n) = (n\5) % 8;                                  \\ absolute position n -> grid index
philenc(msg) = vector(#msg, i, my(n = i-1); encL(gridOf(sched(n)), msg[i]));
phildec(ct)  = vector(#ct,  i, my(n = i-1); decL(gridOf(sched(n)), ct[i]));

is_perm25(v) = (#v == 25) && (#Set(v) == 25) && (vecmin(v) == 0) && (vecmax(v) == 24);

\\ ================================================================================================
\\ (0) THE BASE SQUARE and ALL EIGHT GRIDS are permutations of 0..24.
check(is_perm25(base), "base keyed square is a permutation of {0,..,24} (25 distinct letters)");
grids_perm_fail = 0;
for(s = 0, 7, if(!is_perm25(gridOf(s)), grids_perm_fail++));
check(grids_perm_fail == 0, "all 8 derived grids are permutations of {0,..,24} (row swaps of base)");

\\ Each grid is a genuine row-PERMUTATION of the base: same 5 rows, reordered.  (Multiset of rows
\\ is preserved; only the row order changes -- the small orbit of related keyed alphabets.)
\\ compare grids row-by-row against the base's rows in the claimed order.
roworder_fail = 0;
for(s = 0, 7, my(g = gridOf(s), rp = roworders[s+1]); \
  for(r = 0, 4, for(c = 0, 4, \
    if(g[r*5 + c + 1] != base[rp[r+1]*5 + c + 1], roworder_fail++))) \
);
check(roworder_fail == 0, "each grid equals the base with rows reordered by its declared row-order");

\\ ================================================================================================
\\ (1) PER-SQUARE SUBSTITUTION IS INVERTIBLE (mirrors Rocq phillips_square_invertible).
\\     For every grid, encL is a bijection of the 25 letters that decL undoes.
sq_inv_fail = 0;
\\ the per-square alphabet map (letter -> enc) is itself a permutation of 0..24, and decL undoes it.
alpha_of(s) = vector(25, i, encL(gridOf(s), i-1));
for(s = 0, 7, \
  if(!is_perm25(alpha_of(s)), sq_inv_fail++); \
  for(l = 0, 24, if(decL(gridOf(s), encL(gridOf(s), l)) != l, sq_inv_fail++)) \
);
check(sq_inv_fail == 0, "each of the 8 per-square substitutions is a bijection decL inverts (all 25 letters)");

\\ ================================================================================================
\\ (2) TEST VECTORS — mirror the Rocq vm_compute pins exactly.
\\  grid1 = base; grid6 (index 5) = base rows [1,4,2,3,0].
check(gridOf(0) == base, "grid 1 = base square");
check(gridOf(5) == [0,1,2,3,4, 20,21,22,23,24, 5,6,9,10,12, 13,14,16,17,19, 15,7,8,11,18], \
      "grid 6 = base rows [1,4,2,3,0] (mirrors Rocq grid6_value)");
\\  P (code15) at grid1 pos0=(0,0) -> down-right (1,1)=pos6 = 'B' = code1.
check(encL(gridOf(0), 15) == 1, "single-square enc: P through grid 1 = B (mirrors phil_sym_test)");
check(decL(gridOf(0), 1)  == 15, "single-square dec: B through grid 1 = P (round-trip)");
\\  full 11-letter message crossing block boundaries (blocks 0,1,2 -> grids 0,1,2).
msgt = [15,7,8,11,11,8,15,18,0,1,2];
ctt  = [1,2,3,4,4,10,6,5,7,8,11];
check(philenc(msgt) == ctt,        "full-message enc test vector (mirrors Rocq phil_enc_test)");
check(phildec(philenc(msgt)) == msgt, "full-message round-trip (mirrors Rocq phil_roundtrip_test)");

\\ ================================================================================================
\\ (3) FULL-CIPHER ROUND-TRIP over random base squares and random messages (mirrors phillips_roundtrip).
rand_perm25() = my(pp = vecsort(vector(25, i, [random(1000000), i - 1]), , 0)); \
  vector(25, i, pp[i][2]);
\\ grid s of an ARBITRARY base square SQ (defined OUTSIDE the loop; SQ passed as an argument, so no
\\ function is DEFINED inside the for-loop -- the PARI parser rejects that under `\` continuations).
gridSQ(SQ, s)  = my(rp = roworders[s+1]); vector(25, i, my(p=i-1,r=p\5,c=p%5); SQ[rp[r+1]*5+c+1]);
encSQ(SQ, n, l) = my(g = gridSQ(SQ, sched(n))); g[stepdr(posIn(g, l)) + 1];
decSQ(SQ, n, l) = my(g = gridSQ(SQ, sched(n))); g[stepul(posIn(g, l)) + 1];

rt_fail = 0; tested = 0;
setrand(1);
for(t = 1, 300, \
  b = rand_perm25(); \
  n = 1 + random(43); msg = vector(n, i, random(25)); \
  enc = vector(n, i, encSQ(b, i-1, msg[i])); \
  dec = vector(n, i, decSQ(b, i-1, enc[i])); \
  tested++; \
  if(dec != msg, rt_fail++) \
);
check(rt_fail == 0, concat(concat("full-cipher round-trip on ", tested), " random (base square, message) pairs"));

\\ ================================================================================================
\\ (4) THE PERIOD-8 STRUCTURE (intent-derived) — Phillips sits BETWEEN monoalphabetic substitution
\\     (1 alphabet) and Quagmire (arbitrary keyed alphabets).  It uses exactly EIGHT alphabets in a
\\     fixed period-8 schedule over 5-letter blocks (period 40), and those 8 alphabets are NOT
\\     independent: they are conjugates of ONE fixed position-permutation by row-permutations of a
\\     SINGLE square (a small orbit of related keyed alphabets).  We witness the periodicity and the
\\     small alphabet count directly.

\\ (a) two positions n, n' in the SAME block-residue class (n\5 == n'\5 mod 8) use the SAME square,
\\     so a CONSTANT plaintext yields a ciphertext with period dividing 40.
per_fail = 0;
for(t = 1, 100, \
  c = random(25); n = 80 + random(40); msg = vector(n, i, c); \
  ct = philenc(msg); \
  bad = 0; for(i = 1, n - 40, if(ct[i] != ct[i + 40], bad = 1)); \
  if(bad, per_fail++) \
);
check(per_fail == 0, "constant-plaintext ciphertext has period dividing 40 (period-8 blocks x 5)");

\\ (b) there are exactly 8 distinct per-square alphabets (in general fewer if grids coincide, but for
\\     the PHILLIPS base square all 8 are distinct) -> the whole cipher draws on only 8 substitutions.
alphas = vector(8, s, vector(25, i, encL(gridOf(s-1), i-1)));
check(#Set(vector(8, s, Str(alphas[s]))) == 8, "the 8 per-square alphabets are 8 distinct substitutions (not 1, not 25!)");

\\ (c) each per-square alphabet is a CONJUGATE of the fixed down-right position permutation by the
\\     grid: it therefore has the SAME cycle type as that bare position step (labels move, structure
\\     fixed).  Bare step on 25 cells: (r,c)->(r+1,c+1) is a product of 5 disjoint 5-cycles.
cyclens(perm) = my(seen = vector(25), lens = List()); \
  for(s = 0, 24, if(seen[s+1] == 0, my(len=0, cur=s); \
    while(seen[cur+1]==0, seen[cur+1]=1; len++; cur=perm[cur+1]); listput(lens, len))); \
  vecsort(Vec(lens));
barestep = vector(25, i, stepdr(i-1));
\\ the per-square alphabet (on LETTERS, l -> encL(g,l)) equals g . step . g^{-1}, a conjugate of the
\\ bare down-right position step -- so it has the SAME cycle type (five disjoint 5-cycles).
conj_fail = 0;
for(s = 0, 7, if(cyclens(alpha_of(s)) != cyclens(barestep), conj_fail++));
check(conj_fail == 0, "each per-square map is a conjugate of the down-right step: same cycle type (5x 5-cycles)");

printf("\nphillips: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS phillips witnesses failed"));
