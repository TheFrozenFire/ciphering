\\ CAS witnesses (PARI/GP) — the CONFUSION / SUBSTITUTION axis: shift-group order, affine-group
\\ order, and the frequency-preservation weakness.  Cross-checks the Rocq model in
\\ ciphering/rocq/theory/Confusion.v (which deepens ciphering/rocq/Substitution.v and reuses
\\ rocq-proofs/CipherTheory.v's mshift/mshift_hom).  Rocq holds for ALL inputs of the modeled
\\ object; these witnesses pin the numeric claims on concrete inputs an independent tool computed.
\\
\\ Ground truth (the objects being modeled):
\\   alphabet A..Z <-> 0..25, modulus 26.
\\   shift:  mshift(k, x) = (x + k) mod 26      (the cyclic-group generator when k=1)
\\   affine: aff(a, b, x) = (a*x + b) mod 26    (a a unit of Z/26)
\\   subst:  a permutation sg of {0,..,25} applied per symbol,  c_i = sg[p_i]
\\ Mirrors Rocq: iter_shift/order26_*/orbit_return (stratum 1-2), aff_compose/affine_group_order
\\ (stratum 3), subst_count_relabel/subst_histogram_multiset_preserved (stratum 4).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  PARI vectors are 1-based; the model
\\ is 0-based — we keep the MODEL 0-based and only add 1 when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)      = ((x % 26) + 26) % 26;
mshift(k, x)= m26(x + k);
aff(a, b, x)= m26(a*x + b);

\\ iterate f (as a shift-by-k) t times from x
iter_shift(k, t, x) = my(c = x); for(i = 1, t, c = mshift(k, c)); c;

\\ ================================================================================================
\\ (1) THE SHIFT GROUP IS CYCLIC Z_26.
\\   (a) general iterate law:  iterate (mshift k) t x = mshift ((k*t) mod 26) x, for all k,t,x.
\\       Mirrors Rocq `iter_shift`.
it_fail = 0;
setrand(1);
for(trial = 1, 400, \
  k = random(52) - 26; \
  t = random(60); \
  x = random(26); \
  if(iter_shift(k, t, x) != mshift(m26(k*t), x), it_fail++) \
);
check(it_fail == 0,            "iterate(mshift k, t) = mshift((k*t) mod 26)  (general iterate law)");

\\   (b) generator order 26: 26 iterations of +1 fix every residue, and NO fewer than 26 do
\\       (t iterations move residue 0 for 0<t<26).  Mirrors Rocq `order26_id_all`/`order26_minimal`.
ord_ok = 1;
for(x = 0, 25, if(iter_shift(1, 26, x) != x, ord_ok = 0));
check(ord_ok,                  "mshift(1) has order dividing 26: 26 iterations fix every residue");
min_ok = 1;
for(t = 1, 25, if(iter_shift(1, t, 0) == 0, min_ok = 0));
check(min_ok,                  "mshift(1) order is EXACTLY 26: no 0<t<26 fixes residue 0");

\\ ================================================================================================
\\ (2) CYCLE STRUCTURE: orbit size = 26 / gcd(k,26), over ALL k in 0..25.
\\     Mirrors Rocq `orbit_return` (general) and the concrete k=1/13/2 orbit lemmas.
orb_fail = 0;
for(k = 0, 25, \
  g = gcd(k, 26); \
  osz = 26 / g; \
  x0 = 7; \
  if(iter_shift(k, osz, x0) != x0, orb_fail++); \
  bad = 0; \
  for(t = 1, osz - 1, if(iter_shift(k, t, x0) == x0, bad = 1)); \
  if(bad, orb_fail++) \
);
check(orb_fail == 0,           "orbit size = 26/gcd(k,26) for all k (return at osz, not before)");
\\   concrete cases the Rocq file pins by name:
check(26 / gcd(1, 26) == 26,   "k=1  -> one 26-cycle   (26/gcd(1,26)=26)");
check(26 / gcd(13, 26) == 2,   "k=13 -> thirteen 2-cycles (26/gcd(13,26)=2)");
check(26 / gcd(2, 26) == 13,   "k=2  -> two 13-cycles   (26/gcd(2,26)=13)");

\\ ================================================================================================
\\ (3) THE AFFINE GROUP over Z_26.
\\   (a) composition closure: aff a2 b2 . aff a1 b1 = aff (a2*a1 mod 26) (a2*b1+b2 mod 26).
\\       Mirrors Rocq `aff_compose`.
comp_fail = 0;
setrand(2);
for(trial = 1, 500, \
  a1 = random(26); b1 = random(26); a2 = random(26); b2 = random(26); \
  A = m26(a2*a1); B = m26(a2*b1 + b2); \
  bad = 0; \
  for(x = 0, 25, if(aff(a2, b2, aff(a1, b1, x)) != aff(A, B, x), bad = 1)); \
  if(bad, comp_fail++) \
);
check(comp_fail == 0,          "aff composition closure: (a2*a1, a2*b1+b2) mod 26  over 500 random pairs");

\\   (b) translations (a=1) are the shift group: aff(1,b,x) = mshift(b,x).  Mirrors `aff_is_shift`.
sh_ok = 1;
for(b = 0, 25, for(x = 0, 25, if(aff(1, b, x) != mshift(b, x), sh_ok = 0)));
check(sh_ok,                   "affine a=1 maps ARE shifts: aff(1,b,x) = mshift(b,x) (shift subgroup)");

\\   (c) the units of Z_26 and the group order.  |units(26)| = phi(26) = 12; affine order = 12*26.
\\       Mirrors Rocq `units26_value`/`units26_count`/`affine_group_order`.
units = select(a -> gcd(a, 26) == 1, [0..25]);
check(units == [1,3,5,7,9,11,15,17,19,21,23,25], "units of Z_26 = {1,3,..,25} (the 12 admissible multipliers)");
check(#units == 12,            "|(Z/26)^*| = 12  (= phi(26))");
check(#units * 26 == 312,      "affine group order = 12 * 26 = 312");
\\   count DISTINCT affine permutations by brute enumeration to confirm 312 genuine group elements.
affset = Set();
for(ai = 1, #units, \
  a = units[ai]; \
  for(b = 0, 25, \
    perm = vector(26, x, aff(a, b, x - 1)); \
    affset = setunion(affset, [perm]) \
  ) \
);
check(#affset == 312,          "312 DISTINCT affine permutations by enumeration (unit a, any b)");

\\ ================================================================================================
\\ (4) THE FREQUENCY-PRESERVATION WEAKNESS — a substitution RELABELS the histogram, preserving its
\\     multiset.  This is WHY frequency analysis breaks every monoalphabetic substitution.
\\     Mirrors Rocq `subst_count_relabel` (count relabeling) and
\\     `subst_histogram_multiset_preserved` (sorted histograms equal).

sub_sym(sg, x)   = sg[x + 1];                                   \\ 0-based lookup into a PARI vector
sub_enc(sg, msg) = vector(#msg, i, sub_sym(sg, msg[i]));
inv_alpha(sg)    = my(inv = vector(26)); for(k = 1, 26, inv[sg[k] + 1] = k - 1); inv;
\\ histogram over the 26 letters (0-based): hist[c+1] = count of letter c in msg
histogram(msg)   = my(h = vector(26)); for(i = 1, #msg, h[msg[i] + 1]++); h;
is_perm26(sg)    = (#sg == 26) && (#Set(sg) == 26) && (vecmin(sg) == 0) && (vecmax(sg) == 25);

\\   (a) the RELABELING identity: count of ct letter c = count of pt letter sg^{-1}(c).
\\       Mirrors Rocq `subst_count_relabel`.
setrand(3);
rel_fail = 0;
for(trial = 1, 400, \
  perm = vecsort(vector(26, i, [random(1000000), i - 1]), , 0); \
  sg = vector(26, i, perm[i][2]); \
  if(!is_perm26(sg), rel_fail++, \
     n = 1 + random(60); \
     msg = vector(n, i, random(26)); \
     ct  = sub_enc(sg, msg); \
     inv = inv_alpha(sg); \
     hct = histogram(ct); \
     hpt = histogram(msg); \
     bad = 0; \
     for(c = 0, 25, if(hct[c + 1] != hpt[sub_sym(inv, c) + 1], bad = 1)); \
     if(bad, rel_fail++)) \
);
check(rel_fail == 0,           "count(ct, c) = count(pt, sg^{-1} c)  (relabeling identity) over 400 cases");

\\   (b) SORTED histograms are equal — the ciphertext frequency PROFILE is a permutation of the
\\       plaintext one.  This is precisely the attacker's leverage.  Mirrors Rocq
\\       `subst_histogram_multiset_preserved`.
setrand(4);
ms_fail = 0;
for(trial = 1, 400, \
  perm = vecsort(vector(26, i, [random(1000000), i - 1]), , 0); \
  sg = vector(26, i, perm[i][2]); \
  if(!is_perm26(sg), ms_fail++, \
     n = 1 + random(60); \
     msg = vector(n, i, random(26)); \
     ct  = sub_enc(sg, msg); \
     if(vecsort(histogram(ct)) != vecsort(histogram(msg)), ms_fail++)) \
);
check(ms_fail == 0,            "sorted ct histogram == sorted pt histogram (same multiset) over 400 cases");

printf("\nconfusion: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS confusion witnesses failed"));
