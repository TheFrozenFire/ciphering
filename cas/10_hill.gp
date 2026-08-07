\\ CAS witnesses (PARI/GP) — HILL cipher (polygraphic LINEAR / matrix over Z/26), 2x2 case.
\\ Cross-checks the Rocq theorems in ciphering/rocq/Hill.v.
\\
\\ Ground truth (the object being modeled):
\\   alphabet A..Z <-> 0..25, modulus m = 26.  A 2-letter block is a column vector (x,y).
\\   encrypt:  c = A . p   (mod 26)     with A in GL(2, Z/26)  (det(A) a unit of Z/26)
\\   decrypt:  p = Ainv . c (mod 26)    with Ainv . A = I (mod 26)
\\   A = [a b / c d] acts as  c1=(a*x+b*y) mod26,  c2=(c*x+d*y) mod26.
\\ These mirror Hill.hill_enc / hill_dec in the Rocq model exactly.
\\
\\ Hill is Affine one dimension up: the scalar unit a becomes an invertible MATRIX A, and
\\ "a is a unit" becomes "det(A) is a unit of Z/26" (gcd(det,26)=1).  We verify round-trip for
\\ the textbook invertible key [[3,3],[2,5]] (det 9, a unit) over MANY random blocks; show a
\\ SINGULAR key [[2,4],[6,8]] (det -8, even -> shares 2 with 26) COLLIDES; and pin the test vector.
\\ PARI's Mod()/matrices independently recompute the mod-26 inverse to double-check Ainv.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). Residue sign pinned via m26.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x) = ((x % 26) + 26) % 26;                       \\ least nonneg residue, sign-agnostic

\\ ---- the Hill 2x2 symbol maps, mirroring the Rocq definitions ------------------------------------
\\ key given as [a,b,c,d] (row-major); block as [x,y].
henc(K, p) = [m26(K[1]*p[1] + K[2]*p[2]), m26(K[3]*p[1] + K[4]*p[2])];
hdec(K, q) = [m26(K[1]*q[1] + K[2]*q[2]), m26(K[3]*q[1] + K[4]*q[2])];

\\ ================================================================================================
\\ (1) TEST VECTOR — block (H,I)=(7,8) -> (T,C)=(19,2) under key [[3,3],[2,5]].
\\     Mirrors Rocq `hill_test_vector` and `hill_test_vector_roundtrip`.
Kenc = [3, 3, 2, 5];           \\ A = [3 3 / 2 5], det = 3*5 - 3*2 = 9
Kdec = [15, 17, 20, 9];        \\ Ainv = [15 17 / 20 9]  (mod 26)
check(henc(Kenc, [7, 8]) == [19, 2],  "test vector: enc((7,8), [[3,3],[2,5]]) = (19,2)");
check(hdec(Kdec, [19, 2]) == [7, 8],  "test vector round-trip: dec((19,2), Ainv) = (7,8)");

\\ ---- independently recompute Ainv via PARI matrix inverse over Z/26 ------------------------------
A    = [3, 3; 2, 5];
detA = A[1,1]*A[2,2] - A[1,2]*A[2,1];
check(m26(detA) == 9,                 "det([[3,3],[2,5]]) = 9 (mod 26)");
check(gcd(m26(detA), 26) == 1,        "det 9 is a unit of Z/26 (gcd(9,26)=1) -> A invertible");
Ainv = lift(matadjoint(A) * Mod(detA, 26)^-1);   \\ adjugate * det^{-1}, reduced mod 26
Ainv = matrix(2, 2, i, j, m26(Ainv[i,j]));
check(Ainv == [15, 17; 20, 9],        "PARI recomputes Ainv = [[15,17],[20,9]] (mod 26)");
\\ Ainv . A = I (mod 26), the four entrywise identities the Rocq roundtrip parameterizes on
AiA = matrix(2, 2, i, j, m26((Ainv * A)[i,j]));
check(AiA == [1, 0; 0, 1],            "Ainv . A = I (mod 26): the four Rocq hypotheses hold");

\\ ================================================================================================
\\ (2) ROUND-TRIP — dec . enc = id for the invertible key over ALL 676 blocks (x,y in 0..25).
\\     Mirrors Rocq `hill_roundtrip` (parametric on Ainv . A = I mod 26).
rt_fail = 0;
for(x = 0, 25, \
  for(y = 0, 25, \
    if(hdec(Kdec, henc(Kenc, [x, y])) != [x, y], rt_fail++) \
  ) \
);
check(rt_fail == 0, "round-trip holds for ALL 26x26 = 676 blocks under [[3,3],[2,5]]");

\\ ---- injectivity: enc(.) is a bijection on the 676 blocks (a permutation) ------------------------
img = List();
for(x = 0, 25, for(y = 0, 25, listput(img, henc(Kenc, [x, y]))));
check(#Set(Vec(img)) == 676, "enc(.) permutes all 676 blocks (injective) for the invertible key");

\\ ---- round-trip over many RANDOM invertible keys x random blocks ---------------------------------
setrand(1);
randkey_fail = 0; tested = 0;
for(t = 1, 400, \
  M = [random(26), random(26); random(26), random(26)]; \
  dd = m26(M[1,1]*M[2,2] - M[1,2]*M[2,1]); \
  if(gcd(dd, 26) == 1, \
    tested++; \
    Mi = lift(matadjoint(M) * Mod(m26(M[1,1]*M[2,2]-M[1,2]*M[2,1]), 26)^-1); \
    Ke = [M[1,1], M[1,2], M[2,1], M[2,2]]; \
    Kd = [m26(Mi[1,1]), m26(Mi[1,2]), m26(Mi[2,1]), m26(Mi[2,2])]; \
    for(r = 1, 8, \
      p = [random(26), random(26)]; \
      if(hdec(Kd, henc(Ke, p)) != p, randkey_fail++) \
    ) \
  ) \
);
check(randkey_fail == 0, concat(concat("round-trip holds for ", tested), " random invertible keys x 8 random blocks each"));

\\ ================================================================================================
\\ (3) THE DETERMINANT MUST BE A UNIT — a SINGULAR key collides (is NOT injective).
\\     Mirrors Rocq `hill_singular_collides`: [[2,4],[6,8]] sends (0,0) and (13,0) to the same block.
Ksing = [2, 4, 6, 8];          \\ det = 2*8 - 4*6 = -8, EVEN -> gcd(det,26)=2, not a unit
detS = 2*8 - 4*6;
check(gcd(m26(detS), 26) != 1,        "det([[2,4],[6,8]]) = -8 shares factor 2 with 26 (NOT a unit)");
check(henc(Ksing, [0, 0]) == henc(Ksing, [13, 0]), "singular key: enc((0,0)) = enc((13,0)) (collision)");
check([0, 0] != [13, 0],              "the colliding blocks (0,0) and (13,0) are distinct");
\\ the singular image covers far fewer than 676 blocks (not a bijection)
simg = List();
for(x = 0, 25, for(y = 0, 25, listput(simg, henc(Ksing, [x, y]))));
check(#Set(Vec(simg)) < 676,          "singular key hits < 676 blocks (2-to-1 or worse, not a bijection)");
\\ general necessity: NO singular 2x2 key over Z/26 gives a bijection on blocks
nonunit_bij = 0; nonunit_seen = 0;
for(t = 1, 300, \
  M = [random(26), random(26); random(26), random(26)]; \
  dd = m26(M[1,1]*M[2,2] - M[1,2]*M[2,1]); \
  if(gcd(dd, 26) != 1, \
    nonunit_seen++; \
    Ke = [M[1,1], M[1,2], M[2,1], M[2,2]]; \
    im = List(); \
    for(x = 0, 25, for(y = 0, 25, listput(im, henc(Ke, [x, y])))); \
    if(#Set(Vec(im)) == 676, nonunit_bij++) \
  ) \
);
check(nonunit_bij == 0, concat(concat("NO singular key (of ", nonunit_seen), " sampled) is a bijection (det-unit condition necessary)"));

printf("\nhill: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS hill witnesses failed"));
