\\ CAS witnesses (PARI/GP) — GLACIS-2: Glacis with its branch-1 permutation REPLACED by a
\\ branch>=2 MixColumns-style LINEAR MIXING layer over Z/26.  Cross-checks the Rocq model in
\\ ciphering/rocq/theory/Glacis2.v (which instantiates the RocqProofs.CipherTheory SPN framework).
\\
\\ One Glacis-2 round is the classic keyed sandwich, with a two-part MIXING stage (MIX then PERMUTE)
\\ in place of Glacis's bare DIFFUSE permutation:
\\   round_enc(i, b) = perm( mix( sbox( addkey(i, b) ) ) )     (confusion then LINEAR mix then spread)
\\   round_dec(i, b) = addkey_inv(i, sbox_inv( mix_inv( perm_inv(b) ) ))
\\ The full cipher stacks R rounds (spn_enc / spn_dec).  Blocks are n residues in 0..25.
\\
\\ Ground truth (the layers, mirroring Glacis2.g2_addkey / g2_sbox_enc / mix / g2_perm):
\\   AddKey(i):  b[j] -> (b[j] + rk(i,j)) mod 26            (same keyed shift as Glacis)
\\   S-box:      b[j] -> sbox[b[j]]                          (same NONLINEAR alphabet permutation)
\\   MIX:        group b into consecutive 2-symbol COLUMNS (x,y); each -> A*(x,y) mod 26 with
\\               A = [[1,1],[1,2]]:  x -> (x + y) mod 26,  y -> (x + 2y) mod 26.
\\               det A = 1 (invertible mod 26; inverse A^{-1} = [[2,-1],[-1,1]]).  A single active
\\               input position spreads to BOTH outputs of its column (branch 3) EXCEPT the Z/26
\\               zero-divisor y-difference dy=13 (2*13=0 mod 26), which spreads to one (branch 2).
\\   PERMUTE:    ct[k] = b[diff[k]]  (Glacis' position permutation, spreads mixing ACROSS columns so
\\               successive rounds reach the whole block).
\\   inverses:   munshift / inv-sbox / mix_inv / gather-by-inv(diff).
\\
\\ The witness proves: (1) round-trip dec.enc = id over many random blocks / round-keys / depths;
\\ (2) the mixing matrix is invertible mod 26 and its column round-trips (branch >= 2 foundation);
\\ (3) BRANCH NUMBER of the mixing layer is 3 generically (one active input -> two active outputs),
\\ honestly noting the single dy=13 exception (branch 2), vs Glacis's permutation branch 1;
\\ (4) AVALANCHE: flip ONE input symbol and count changed OUTPUT symbols at R=1..4 -- Glacis-2
\\ avalanches (>> Glacis's fixed 1/8, approaching full diffusion) while Glacis stays 1/8.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Model arithmetic stays 0-based; we add 1
\\ only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation ------------------------------------------------------------------------------
m26(x) = ((x % 26) + 26) % 26;

\\ ---- the concrete instance (mirrors Glacis2 reusing Glacis' sbox8 / rk8; N = 8) ------------------
SBOX = [7,19,2,25,11,0,17,9,22,4,14,1,20,13,6,24,3,15,8,23,10,21,5,18,12,16];
N    = 8;
RA = 7; RB = 3; RC = 1;                  \\ the concrete rk8 schedule
rk(i, j) = m26(RA*i + RB*j + RC);

inv_idx(p) = my(n = #p, inv = vector(n)); \
  for(j = 1, n, inv[p[j] + 1] = j - 1); \
  inv;
SBOXINV = inv_idx(SBOX);
DIFF = [3,7,0,5,1,6,2,4]; DIFFINV = inv_idx(DIFF);   \\ Glacis' position permutation (spreads columns)
is_perm(p, len) = (#p == len) && (#Set(p) == len) && (vecmin(p) == 0) && (vecmax(p) == len - 1);

\\ ---- the layers and their inverses (b is a 0-based residue vector of length N, N even) -----------
addkey(i, b)     = vector(#b, j, m26(b[j] + rk(i, j - 1)));
addkey_inv(i, b) = vector(#b, j, m26(b[j] - rk(i, j - 1)));
sbox_enc(b)      = vector(#b, j, SBOX[b[j] + 1]);
sbox_dec(b)      = vector(#b, j, SBOXINV[b[j] + 1]);

\\ MIX: consecutive columns (positions 2c-1, 2c in 1-based) -> A*(x,y) mod 26.  N assumed even.
\\ mixcol(x,y) = (m26(x+y), m26(x+2y));  mixcol_inv(u,v) = (m26(2u-v), m26(-u+v)).
mix(b)     = my(o = vector(#b)); \
  for(c = 1, #b \ 2, my(x = b[2*c-1], y = b[2*c]); o[2*c-1] = m26(x + y);      o[2*c] = m26(x + 2*y)); \
  o;
mix_inv(b) = my(o = vector(#b)); \
  for(c = 1, #b \ 2, my(u = b[2*c-1], v = b[2*c]); o[2*c-1] = m26(2*u - v);    o[2*c] = m26(-u + v)); \
  o;
diffuse(b)      = vector(#b, k, b[DIFF[k] + 1]);
diffuse_inv(b)  = vector(#b, k, b[DIFFINV[k] + 1]);

\\ ---- one round and its inverse (MIX then PERMUTE; decrypt reverses both) -------------------------
round_enc(i, b) = diffuse(mix(sbox_enc(addkey(i, b))));
round_dec(i, b) = addkey_inv(i, sbox_dec(mix_inv(diffuse_inv(b))));

\\ ---- the iterated cipher: R rounds (mirrors spn_enc / spn_dec) -----------------------------------
g2_enc(R, b) = my(m = b); for(k = 0, R - 1, m = round_enc(k, m)); m;
g2_dec(R, c) = my(m = c); forstep(k = R - 1, 0, -1, m = round_dec(k, m)); m;

\\ ---- the Glacis CONTROL (permutation-only diffusion, branch 1) for the avalanche contrast --------
g_round_enc(i, b) = diffuse(sbox_enc(addkey(i, b)));
g_enc(R, b) = my(m = b); for(k = 0, R - 1, m = g_round_enc(k, m)); m;

\\ =================================================================================================
\\ (0) PRIMITIVES WELL-FORMED, and the mixing matrix is INVERTIBLE mod 26 (branch >= 2 foundation).
check(is_perm(SBOX, 26), "sbox8 is a permutation of the 26 letters");
check(gcd((1*2 - 1*1), 26) == 1, "mix matrix A=[[1,1],[1,2]] has det 1, invertible mod 26 (branch >= 2)");

\\ mixcol round-trips on all residue columns (mix_inv . mix = id, the A^{-1}A = I fact).
mixcol_fail = 0;
for(x = 0, 25, for(y = 0, 25, \
  my(u = m26(x + y), v = m26(x + 2*y)); \
  if(m26(2*u - v) != x || m26(-u + v) != y, mixcol_fail++)));
check(mixcol_fail == 0, "mixcol_inv . mixcol = id on all 26x26 residue columns (matches Rocq mixcol_roundtrip)");

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — plaintext HELLOWRD = [7,4,11,11,14,22,17,3] at depth R=4.
\\     Mirrors Rocq glacis2_8_roundtrip_test.  We recompute the ciphertext here and pin round-trip.
PT  = [7, 4, 11, 11, 14, 22, 17, 3];
CT  = g2_enc(4, PT);
printf("\n  Glacis-2 CT(HELLOWRD, R=4) = %s\n", CT);
check(g2_dec(4, CT) == PT,   "test vector round-trip: g2_dec(4, g2_enc(4, P)) = P (matches Rocq)");

\\ =================================================================================================
\\ (2) ROUND-TRIP (correctness at ANY depth = the SPN framework's spn_roundtrip).
setrand(1);
rt_fail = 0;
for(t = 1, 2000, \
  R   = random(9); \
  blk = vector(N, i, random(26)); \
  RA = random(26); RB = random(26); RC = random(26); \
  if(g2_dec(R, g2_enc(R, blk)) != blk, rt_fail++) \
);
check(rt_fail == 0, "round-trip dec.enc = id over 2000 random (block, key schedule, depth) triples");
RA = 7; RB = 3; RC = 1;          \\ restore the concrete rk8 schedule

\\ =================================================================================================
\\ (3) BRANCH NUMBER of the mixing layer = 3 (one active input col position -> two active outputs).
\\     For every column, flipping ONLY x (position 0) must change BOTH outputs; likewise flipping
\\     only y.  A pure permutation could only ever move one active position (branch 1).
branch_bad = 0; branch_both = 0; branch_trials = 0;
for(x = 0, 25, for(y = 0, 25, for(dx = 1, 25, \
  my(x2 = m26(x + dx)); \
  my(u1 = m26(x + y),  v1 = m26(x + 2*y)); \
  my(u2 = m26(x2 + y), v2 = m26(x2 + 2*y)); \
  my(d = (u1 != u2) + (v1 != v2)); \
  branch_trials++; branch_both += (d == 2); if(d < 1, branch_bad++))));
check(branch_bad == 0,  "mix: any single active input (flip x only) changes >= 1 output (branch >= 2)");
check(branch_both == branch_trials, "mix: a single active input ALWAYS changes BOTH outputs (branch = 3)");

\\ symmetric check flipping only y -- HONEST Z/26 gap.  Here d counts ACTIVE OUTPUT positions
\\ (output weight); total branch = wt_in(=1) + d.  Flipping y changes u by dy (always active, dy!=0
\\ mod 26) and v by 2*dy.  At the zero divisor dy=13 (2*13=0 mod 26) v is UNCHANGED, so d=1 (output
\\ weight 1 -> total branch 2); for every other dy, v also changes, d=2 (total branch 3).  We verify:
\\ (a) d >= 1 always (u active -> branch >= 2); (b) d < 2 happens EXACTLY when dy = 13.
branch_bad_y = 0; y_lt2_notdy13 = 0; y_eq2_atdy13 = 0;
for(x = 0, 25, for(y = 0, 25, for(dy = 1, 25, \
  my(y2 = m26(y + dy)); \
  my(u1 = m26(x + y),  v1 = m26(x + 2*y)); \
  my(u2 = m26(x + y2), v2 = m26(x + 2*y2)); \
  my(d = (u1 != u2) + (v1 != v2)); \
  if(d < 1, branch_bad_y++); \
  if(d < 2 && dy != 13, y_lt2_notdy13++); \
  if(d == 2 && dy == 13, y_eq2_atdy13++))));
check(branch_bad_y == 0, "mix: flipping only y always changes >= 1 output (branch >= 2, u active)");
check(y_lt2_notdy13 == 0 && y_eq2_atdy13 == 0, \
                        "mix: the ONLY branch-2 y-difference is dy=13 (Z/26 zero divisor); all others branch 3 (matches Rocq mixcol_dy13_only_branch_two)");

\\ =================================================================================================
\\ (4) AVALANCHE — flip ONE input symbol (position 0), count changed OUTPUT symbols, R = 1..4.
\\     Glacis-2 (mixing) spreads the change; Glacis (permutation) keeps it at exactly 1.
PT2 = PT; PT2[1] = m26(PT2[1] + 1);      \\ flip the first input symbol
printf("\n  avalanche (flip input symbol 0), changed output symbols by round:\n");
av2 = vector(4); avg = vector(4);
for(R = 1, 4, \
  my(c1 = g2_enc(R, PT), c2 = g2_enc(R, PT2)); \
  av2[R] = sum(k = 1, N, c1[k] != c2[k]); \
  my(g1 = g_enc(R, PT), g2v = g_enc(R, PT2)); \
  avg[R] = sum(k = 1, N, g1[k] != g2v[k]); \
  printf("    R=%d:  Glacis-2 = %d of 8   |   Glacis = %d of 8\n", R, av2[R], avg[R]));
check(av2[1] >= 2, "avalanche R=1: Glacis-2 changes >= 2 output symbols (mixing spreads; Glacis = 1)");
check(av2[4] > avg[4], "avalanche R=4: Glacis-2 diffuses strictly more than Glacis (1/8)");
check(avg == [1,1,1,1], "control: Glacis stays 1/8 at every depth (branch-1 permutation, no mixing)");

\\ Empirical MEAN avalanche of Glacis-2 over random blocks/keys at R=4 (approaching full diffusion).
setrand(7);
av_sum = 0; av_n = 0;
for(t = 1, 1000, \
  RA = random(26); RB = random(26); RC = random(26); \
  my(blk = vector(N, i, random(26)), pos = 1 + random(N)); \
  my(blk2 = blk); blk2[pos] = m26(blk2[pos] + 1 + random(25)); \
  my(c1 = g2_enc(4, blk), c2 = g2_enc(4, blk2)); \
  av_sum += sum(k = 1, N, c1[k] != c2[k]); av_n++);
RA = 7; RB = 3; RC = 1;
printf("\n  Glacis-2 mean avalanche at R=4 over 1000 random cases: %.3f of 8 (Glacis fixed 1.000)\n", av_sum / av_n * 1.0);
check(av_sum * 1.0 / av_n > 4.0, "Glacis-2 mean avalanche at R=4 exceeds half the block (>> Glacis' 1/8)");

printf("\nglacis2: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS glacis2 witnesses failed"));
