\\ CAS witnesses (PARI/GP) — FRACTIONATION, the reusable base-b coordinate code + diffusion gain.
\\ Cross-checks the Rocq model in ciphering/rocq/theory/Fractionation.v.
\\
\\ Ground truth (the object being modeled):
\\   A base-b fractionation cipher over a b x b square (letters v in 0..b*b-1):
\\     (1) SPLIT each letter v -> two base-b coordinates (row, col) = (v \ b, v % b), both < b;
\\     (2) PERMUTE the resulting 2n-coordinate stream by a permutation of positions;
\\     (3) RECOMBINE the reshuffled stream in PAIRS, each (r,c) -> r*b + c.
\\   The natural-order stream of [v0,v1,..] is [r0,c0,r1,c1,..]: letter i's row at position 2i,
\\   its column at position 2i+1 (0-based).  Mirrors Fractionation.to_coord/from_coord,
\\   to_digits/from_digits, to_coords/from_coords, fract_enc, and the DiffusionGain section.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Model arithmetic stays 0-based; we add 1
\\ only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- base-b coordinate bijection (mirrors to_coord / from_coord) ---------------------------------
to_coord(b, v)      = [v \ b, v % b];        \\ (row, col)
from_coord(b, rc)   = rc[1] * b + rc[2];

\\ ---- digit-stream: split a whole message, then recombine (mirrors to_digits / from_digits) -------
to_digits(b, msg)   = my(L = List()); \
  for(i = 1, #msg, listput(L, msg[i] \ b); listput(L, msg[i] % b)); \
  Vec(L);
from_digits(b, ds)  = my(n = #ds \ 2); vector(n, j, ds[2*j - 1] * b + ds[2*j]);

\\ ---- the fractionating cipher: split, gather through perm, re-pair (mirrors fract_enc) -----------
\\ perm is a 0-based index list of length 2n; gather reads source position perm[j] (0-based).
gather(src, perm)   = vector(#perm, j, src[perm[j] + 1]);
fract_enc(b, perm, msg) = from_digits(b, gather(to_digits(b, msg), perm));

\\ =================================================================================================
\\ (1) BASE-b COORDINATE ROUND-TRIP over a sweep (mirrors Rocq from_to_coord / to_from_coord).
\\     from_coord(to_coord(v)) = v unconditionally; to_coord(from_coord(r,c)) = (r,c) when c < b.
setrand(1);
coord_fail = 0;
for(b = 2, 12, \
  for(v = 0, b*b - 1, \
    if(from_coord(b, to_coord(b, v)) != v, coord_fail++); \
    my(r = v \ b, c = v % b); \
    if(c < b && to_coord(b, from_coord(b, [r, c])) != [r, c], coord_fail++) \
  ) \
);
check(coord_fail == 0,  "base-b coordinate bijection round-trips over b in 2..12, v in 0..b*b-1");

\\ Also sweep to_coord.from_coord on ARBITRARY rows r (unconstrained) with c < b.
setrand(2);
coord_fail2 = 0;
for(t = 1, 2000, \
  my(b = 2 + random(11), r = random(50), c0 = random(50)); \
  my(c = c0 % b); \
  if(to_coord(b, from_coord(b, [r, c])) != [r, c], coord_fail2++) \
);
check(coord_fail2 == 0, "to_coord . from_coord = id for any row r and col c < b (2000 random cases)");

\\ =================================================================================================
\\ (2) DIGIT-STREAM ROUND-TRIP over random messages (mirrors Rocq from_to_digits): letters < b*b.
setrand(3);
dig_fail = 0;
for(t = 1, 1000, \
  my(b = 2 + random(11), n = 1 + random(20)); \
  my(msg = vector(n, i, random(b*b))); \
  if(from_digits(b, to_digits(b, msg)) != msg, dig_fail++) \
);
check(dig_fail == 0,    "from_digits . to_digits = id on 1000 random messages, letters < b*b");

\\ =================================================================================================
\\ (3) THE DIFFUSION GAIN — a fractionating cipher (split base-5, permute the 2n coords, recombine).
\\     Flip ONE input letter; show that generically TWO output letters change.  Contrast a PURE
\\     POSITION PERMUTATION on the LETTERS, where exactly ONE output changes (branch number 1).
\\
\\ We use base b=5 (a 5x5 square, letters 0..24 — Bifid's square).  For the fractionating permutation
\\ we take Bifid's own "rows-then-cols" reshuffle split_idx(n): output pos p (0-based) draws from
\\ natural-order coordinate position  p<n -> 2p (a row), n<=p<2n -> 2(p-n)+1 (a column).  This
\\ scatters letter i's row and column into two DIFFERENT output letters for interior i.
B = 5;
split_idx(n) = vector(2*n, k, my(p = k - 1); if(p < n, 2*p, 2*(p - n) + 1));

\\ ---- fractionating cipher: TWO output letters change on a single input flip ----------------------
setrand(4);
frac_bad = 0; frac_two = 0; frac_trials = 0;
for(t = 1, 2000, \
  my(n = 4 + random(16)); \
  my(msg = vector(n, i, random(25))); \
  my(pos = 1 + random(n)); \
  my(nv = ((msg[pos] \ 5 + 1) % 5) * 5 + (msg[pos] % 5 + 1) % 5); \
  my(msg2 = msg); msg2[pos] = nv; \
  my(perm = split_idx(n)); \
  my(c1 = fract_enc(B, perm, msg), c2 = fract_enc(B, perm, msg2)); \
  my(d = sum(i = 1, n, (c1[i] != c2[i]))); \
  if(d < 1 || d > 2, frac_bad++); \
  frac_two += (d == 2); frac_trials++ \
);
check(frac_bad == 0,    "fractionation: one input flip alters 1..2 output letters on 2000 cases");
check(frac_two > 0,     "fractionation: a single input flip alters exactly TWO output letters (branch >= 2)");

\\ ---- the branch-number>=2 mean: strictly above one (impossible for substitution/transposition) --
check(frac_two * 2 > frac_trials - frac_two, \
                        "fractionation: TWO-output flips dominate (mean affected outputs > 1)");

\\ ---- CONTRAST: a PURE POSITION PERMUTATION on the LETTERS changes exactly ONE output -------------
\\ A transposition gathers the LETTER list (not the coordinate stream) through a permutation; it only
\\ MOVES a letter, so a single-letter change perturbs exactly one output position (branch number 1).
letter_perm(n) = vector(n, k, (k % n));   \\ a cyclic shift of positions: 0-based [1,2,..,n-1,0]
transpose(perm, msg) = vector(#perm, j, msg[perm[j] + 1]);
setrand(5);
trans_bad = 0;
for(t = 1, 2000, \
  my(n = 4 + random(16)); \
  my(msg = vector(n, i, random(25))); \
  my(pos = 1 + random(n)); \
  my(nv = random(25)); \
  if(nv == msg[pos], nv = (nv + 1) % 25); \
  my(msg2 = msg); msg2[pos] = nv; \
  my(perm = letter_perm(n)); \
  my(c1 = transpose(perm, msg), c2 = transpose(perm, msg2)); \
  my(d = sum(i = 1, n, (c1[i] != c2[i]))); \
  if(d != 1, trans_bad++) \
);
check(trans_bad == 0,   "pure position permutation: one input flip alters EXACTLY ONE output (branch 1)");

\\ =================================================================================================
\\ (4) THE CONCRETE DEMO from the Rocq file (base 3, perm [0,3,2,1]) — pinned test vectors.
\\     Mirrors Rocq demo_enc_base / demo_enc_flip / demo_two_outputs_change.
DP = [0, 3, 2, 1];
check(fract_enc(3, DP, [0, 0]) == [0, 0],  "demo: enc_3([0,0]) = [0,0]  (matches Rocq demo_enc_base)");
check(fract_enc(3, DP, [4, 0]) == [3, 1],  "demo: enc_3([4,0]) = [3,1]  (matches Rocq demo_enc_flip)");
DC1 = fract_enc(3, DP, [0, 0]); DC2 = fract_enc(3, DP, [4, 0]);
check(DC1[1] != DC2[1] && DC1[2] != DC2[2], \
                        "demo: flipping input letter 0 changes BOTH output letters (branch >= 2)");

printf("\nfractionation: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS fractionation witnesses failed"));
