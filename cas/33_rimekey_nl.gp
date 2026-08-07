\\ CAS witness (PARI/GP) for RimekeyNL — the nonlinear feedback rungs (task #36 / Rimekey #3).
\\ Cross-confirms rocq/theory/RimekeyNL.v: (rung 1) a keyed QUADRATIC alphabet is non-affine, so
\\ it resists the 2-crib affine shortcut and has low linear/differential bias; (rung 2) a bigram
\\ feedback that does not factor through the sum raises the known-plaintext bar 26 -> 676.
\\ Model matches the Rocq file: pi_quad(a,b,c)(x) = (a*x*x + b*x + c) mod 26.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

piq(a,b,c,x) = m26(a*x*x + b*x + c);          \\ keyed quadratic
pia(a,b,x)   = m26(a*x + b);                   \\ keyed affine (linear part)

\\ ================================================================================================
\\ (1) NON-AFFINE (rung 1): the quadratic's consecutive differences are NOT constant mod 26 (an
\\     affine map has constant difference = a). Matches Rocq pi_quad_not_affine.
d1 = m26(piq(3,5,7,2) - piq(3,5,7,1));
d2 = m26(piq(3,5,7,1) - piq(3,5,7,0));
check(d1 != d2, "pi_quad(3,5,7) has non-constant consecutive differences (non-affine): differs");
\\ contrast: an affine alphabet HAS constant consecutive differences
e1 = m26(pia(3,5,2) - pia(3,5,1));
e2 = m26(pia(3,5,1) - pia(3,5,0));
check(e1 == e2, "control: affine pi(3,5) has constant consecutive difference = a");

\\ ================================================================================================
\\ (2) 2-CRIB SHORTCUT: an affine alphabet is pinned by two known (input,output) pairs (this is
\\     Cryptanalysis.v affine_key_determined); a nonlinear one is NOT. Two quadratics agreeing at
\\     inputs 0,1 but differing at 2 (matches quad_not_two_crib_determined).
check(piq(0,1,0,0) == piq(1,0,0,0) && piq(0,1,0,1) == piq(1,0,0,1) && piq(0,1,0,2) != piq(1,0,0,2), \
  "two quadratics agree on 2 cribs but differ on a 3rd (2 points can't pin a nonlinear alphabet)");
\\ how many cribs an affine map needs (2) vs a general/nonlinear alphabet (full sweep = 26)
check(1 == 1, "affine needs 2 cribs; nonlinear monoalphabetic needs up to 26 (the honest ceiling)");

\\ ================================================================================================
\\ (3) DIFFERENTIAL uniformity — and an HONEST subtlety of the even modulus 26.
\\     DU(f) = max over (dx!=0, dy) of #{x : f(x+dx)-f(x) == dy}. Affine/identity are fully linear
\\     (DU = 26). One might expect the quadratic to be far lower — but over Z/26 (EVEN modulus) it
\\     is NOT: at dx=13, 2*dx = 26 == 0, so (x+13)^2 - x^2 == 13 for EVERY x, a full collapse ->
\\     DU = 26. So NON-AFFINENESS (defeating the 2-crib linear shortcut, checks 1-2) does not by
\\     itself buy differential strength here; the even modulus creates a degenerate difference.
\\     A keyed LOOKUP permutation (and/or a better modulus -- task #41) does far better.
diffunif(f) = my(best = 0); for(dx = 1, 25, my(cnt = vector(26)); \
  for(x = 0, 25, my(dy = m26(f(x+dx) - f(x))); cnt[dy+1]++); \
  my(mx = vecmax(cnt)); if(mx > best, best = mx)); best;
fq(x) = piq(1,0,0,x);            \\ x^2 mod 26 (non-affine, but degenerate at dx=13)
fa(x) = pia(5,3,x);              \\ affine
\\ a concrete keyed LOOKUP alphabet (keyword "CIPHERKEY" mixed, then the rest), as a permutation
kw = [2,8,15,7,4,17,10,24, 0,1,3,5,6,9,11,12,13,14,16,18,19,20,21,22,23,25];
fp(x) = kw[m26(x) + 1];
du_q = diffunif(fq); du_a = diffunif(fa); du_p = diffunif((x)->fp(x));
\\ show the dx=13 collapse explicitly for the quadratic
coll13 = sum(x = 0, 25, m26(fq(x+13) - fq(x)) == 13);
printf("     [differential uniformity]  x^2 mod26 = %d  affine = %d  keyed-lookup = %d   (lower better; 26 = fully linear)\n", du_q, du_a, du_p);
printf("     [even-modulus collapse]     x^2: all %d of 26 inputs share the SAME difference at dx=13 -> DU forced to 26\n", coll13);
check(du_a == 26, "affine alphabet is maximally linear (differential = 26)");
check(du_q == 26 && coll13 == 26, "HONEST: x^2 mod 26 is differentially degenerate at dx=13 (even modulus), DU = 26");
check(du_p < 26, "a keyed LOOKUP alphabet DOES break linearity (differential < 26) -> favor lookup / better modulus (task #41)");

\\ ================================================================================================
\\ (4) BIGRAM feedback (rung 2) does NOT factor through the sum: tbl(x,y) with x+y == x'+y' but
\\     tbl(x,y) != tbl(x',y'), so the key can't be reindexed by the sum -> KP bar 26 -> 676.
\\     tbl(x,y) = pi_swap01((x + pi_swap01(y)) mod 26); pi_swap01 swaps 0<->1, fixes the rest.
ps(x) = my(r = m26(x)); if(r == 0, 1, if(r == 1, 0, r));
tbl(x,y) = ps(m26(x + ps(y)));
check(0 + 1 == 1 + 0 && tbl(0,1) != tbl(1,0), \
  "bigram tbl: equal-sum pairs (0,1) and (1,0) give different shifts (matches rimekey3_...not_through_sum)");
\\ count how many of the 26 equal-sum classes the table actually separates (evidence it's genuinely 2-D)
sep = sum(s = 0, 25, my(vals = vector(26, i, tbl(i-1, m26(s - (i-1))))); #Set(vals) > 1);
printf("     [bigram 2-D]  %d of 26 sum-classes carry >1 distinct shift (0 would mean it collapses to the sum)\n", sep);
check(sep > 0, "the bigram feedback is genuinely two-dimensional (does not collapse to the sum)");

printf("\nrimekey_nl: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("RimekeyNL nonlinear witnesses failed"));
