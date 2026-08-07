\\ CAS witnesses (PARI/GP) — GLACIS: a novel iterated substitution-permutation network (SPN).
\\ Cross-checks the Rocq model in ciphering/rocq/Glacis.v, which instantiates the reusable
\\ RocqProofs.CipherTheory SPN framework.  One Glacis round is the classic keyed sandwich
\\   round_enc(i, b) = diffuse( sbox( addkey(i, b) ) )      (confusion then diffusion)
\\ and the round inverse REVERSES the three layers:
\\   round_dec(i, b) = addkey_inv(i, sbox_inv( diffuse_inv(b) ))
\\ The full cipher stacks R rounds (spn_enc / spn_dec).  Blocks are n residues in 0..25.
\\
\\ Ground truth (the three layers, mirroring Glacis.addkey / sbox_enc / diffuse):
\\   AddKey(i):  b[j] -> (b[j] + rk(i,j)) mod 26            (StreamShift, keyed per round+position)
\\   S-box:      b[j] -> sbox[b[j]]                          (fixed NONLINEAR alphabet permutation)
\\   Diffuse:    ct[k] = b[diff[k]]                          (position permutation of {0..n-1})
\\   inverses:   munshift / inv-sbox / gather-by-inv(diff).
\\
\\ The witness proves: (1) the fixed test vector matches Rocq glacis8_test_vector; (2) round-trip
\\ dec.enc = id over many random blocks / round-keys / depths; (3) the S-box is genuinely NONLINEAR
\\ (no affine (a,b) reproduces it) — the property that keeps Glacis off Hill's linear-break; and
\\ (4) an AVALANCHE probe: flip ONE input symbol and count changed OUTPUT symbols at R=1,2,3,4.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation ------------------------------------------------------------------------------
m26(x) = ((x % 26) + 26) % 26;

\\ ---- the concrete instance (mirrors Glacis.sbox8 / diff8 / rk8) ---------------------------------
SBOX = [7,19,2,25,11,0,17,9,22,4,14,1,20,13,6,24,3,15,8,23,10,21,5,18,12,16];
DIFF = [3,7,0,5,1,6,2,4];               \\ position permutation of {0..7}
N    = 8;
\\ round key schedule: rk(i,j) = (RA*i + RB*j + RC) mod 26, driven by globals RA,RB,RC so the
\\ schedule can be varied per trial WITHOUT redefining a function inside a for-loop (a gp footgun).
RA = 7; RB = 3; RC = 1;                  \\ the concrete rk8 schedule
rk(i, j) = m26(RA*i + RB*j + RC);

\\ inverse index list for a 0-based permutation p of {0..#p-1} (mirrors inv_index) -----------------
inv_idx(p) = my(n = #p, inv = vector(n)); \
  for(j = 1, n, inv[p[j] + 1] = j - 1); \
  inv;
SBOXINV = inv_idx(SBOX);                 \\ sbox^{-1} on the alphabet
DIFFINV = inv_idx(DIFF);                 \\ inverse position permutation

is_perm(p, len) = (#p == len) && (#Set(p) == len) && (vecmin(p) == 0) && (vecmax(p) == len - 1);

\\ ---- the three layers and their inverses (b is a 0-based residue vector of length N) -------------
addkey(i, b)     = vector(#b, j, m26(b[j] + rk(i, j - 1)));
addkey_inv(i, b) = vector(#b, j, m26(b[j] - rk(i, j - 1)));
sbox_enc(b)      = vector(#b, j, SBOX[b[j] + 1]);
sbox_dec(b)      = vector(#b, j, SBOXINV[b[j] + 1]);
diffuse(b)       = vector(N, k, b[DIFF[k] + 1]);
diffuse_inv(b)   = vector(N, k, b[DIFFINV[k] + 1]);

\\ ---- one round and its inverse ------------------------------------------------------------------
round_enc(i, b) = diffuse(sbox_enc(addkey(i, b)));
round_dec(i, b) = addkey_inv(i, sbox_dec(diffuse_inv(b)));

\\ ---- the iterated cipher: R rounds (mirrors spn_enc / spn_dec) -----------------------------------
glacis_enc(R, b) = my(m = b); for(k = 0, R - 1, m = round_enc(k, m)); m;
glacis_dec(R, c) = my(m = c); forstep(k = R - 1, 0, -1, m = round_dec(k, m)); m;

\\ =================================================================================================
\\ (0) THE PRIMITIVES ARE WELL-FORMED.
check(is_perm(SBOX, 26), "sbox8 is a permutation of the 26 letters");
check(is_perm(DIFF, 8),  "diff8 is a permutation of the 8 positions");

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — plaintext HELLOWRD = [7,4,11,11,14,22,17,3] at depth R=4.
\\     Mirrors Rocq glacis8_test_vector / glacis8_roundtrip_test.
PT  = [7, 4, 11, 11, 14, 22, 17, 3];
CT  = glacis_enc(4, PT);
EXP = [20, 19, 20, 17, 20, 12, 0, 7];
check(CT == EXP,                 "test vector: glacis_enc(4, HELLOWRD) matches Rocq glacis8_test_vector");
check(glacis_dec(4, CT) == PT,   "test vector round-trip: glacis_dec(4, glacis_enc(4, P)) = P");

\\ =================================================================================================
\\ (2) ROUND-TRIP (correctness at ANY depth = the SPN framework's spn_roundtrip).
\\     Random blocks, random round-key schedules, random depths.
setrand(1);
rt_fail = 0;
for(t = 1, 2000, \
  R   = random(9); \
  blk = vector(N, i, random(26)); \
  RA = random(26); RB = random(26); RC = random(26); \
  if(glacis_dec(R, glacis_enc(R, blk)) != blk, rt_fail++) \
);
check(rt_fail == 0, "round-trip dec.enc = id over 2000 random (block, key schedule, depth) triples");
RA = 7; RB = 3; RC = 1;          \\ restore the concrete rk8 schedule for the remaining probes

\\ =================================================================================================
\\ (3) THE S-BOX IS GENUINELY NONLINEAR — no affine map (a,b) with sbox[x] = (a*x + b) mod 26.
\\     A linear/affine S-box would let the whole R-round tower collapse to one affine map an
\\     attacker could solve from a few known pairs (Hill's weakness); the scramble blocks that.
affine_reps = 0;
for(a = 0, 25, \
  for(bb = 0, 25, \
    good = 1; \
    for(x = 0, 25, if(SBOX[x + 1] != m26(a*x + bb), good = 0; break)); \
    if(good, affine_reps++))); \
check(affine_reps == 0, "sbox8 is NOT affine: no (a,b) satisfies sbox[x] = (a*x+b) mod 26");

\\ =================================================================================================
\\ (4) AVALANCHE PROBE — flip ONE input symbol (position 0) and count how many of the 8 OUTPUT
\\     symbols change, at depths R = 1,2,3,4.  With this design the diffusion layer PERMUTES
\\     POSITIONS and the S-box acts PER SYMBOL, so a one-symbol change maps to exactly one changed
\\     output symbol at every depth: there is NO value-mixing across positions (no MixColumns-style
\\     layer).  We PRINT the counts and record the honest structural fact.
PT2 = PT; PT2[1] = m26(PT2[1] + 1);      \\ flip the first input symbol
printf("\n  avalanche (flip input symbol 0), changed output symbols by round:\n");
av = vector(4);
for(R = 1, 4, \
  c1 = glacis_enc(R, PT); \
  c2 = glacis_enc(R, PT2); \
  d = sum(k = 1, N, c1[k] != c2[k]); \
  av[R] = d; \
  printf("    R=%d: %d of 8 output symbols changed\n", R, d));
check(av[1] >= 1, "avalanche: a one-symbol input change alters at least one output symbol at R=1");
\\ Honest structural finding: pure position-permutation + per-symbol S-box gives NO value spreading.
check(av == [1, 1, 1, 1], "avalanche stays 1/8 at every depth — this design has NO inter-symbol MIXING layer (honest limitation)");

printf("\nglacis: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS glacis witnesses failed"));
