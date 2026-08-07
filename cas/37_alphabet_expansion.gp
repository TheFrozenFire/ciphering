\\ CAS witnesses (PARI/GP) — the ALPHABET-SIZE axis (task #41 / Rimekey #8: expanding the symbol
\\ set).  Cross-checks the general-modulus Rocq model in ciphering/rocq/theory/Modulus.v, which
\\ lifts the shift/affine algebra off the fixed m=26 and witnesses it at m in {26,32,52,62}.  Rocq
\\ holds for ALL inputs of the modeled object; these witnesses pin the numeric claims (phi(m),
\\ affine order, shift-orbit length, per-symbol entropy, and the frequency-dilution probe) on
\\ concrete inputs an independent tool computed.
\\
\\ The four candidate alphabets:
\\   m = 26  [A..Z]        status quo
\\   m = 32  Crockford-style confusable-pruned base32 (2^5), drops I L O U from [A..Z0..9]
\\   m = 52  [a-zA-Z]      add case
\\   m = 62  [a-zA-Z0-9]   add case + digits
\\ Mirrors Rocq: orbit_return_gen (shift orbit = m/gcd(k,m)), affmul_unit_has_inverse /
\\ affmul_nonunit_collapses (multiplier invertible iff gcd(a,m)=1), units_* / phi_* /
\\ affine_order_* (unit count phi(m) and affine group order phi(m)*m).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  Loops accumulate with single-line
\\ sum()/prod() to avoid the silently-skipped nested-for pitfall.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

mm(m, x)        = ((x % m) + m) % m;
mshift(m, k, x) = mm(m, x + k);
affmul(m, a, x) = mm(m, a*x);
iter_sh(m, k, t, x) = my(c = x); for(i = 1, t, c = mshift(m, k, c)); c;

MODS = [26, 32, 52, 62];

\\ ================================================================================================
\\ (1) THE UNIT COUNT phi(m) AND AFFINE GROUP ORDER phi(m)*m.
\\     Mirrors Rocq units_26_value/units_32_all_odd/phi_26/phi_32/phi_52/phi_62 and affine_order_*.
\\     eulerphi is PARI's own totient — an INDEPENDENT computation from Rocq's filter+length.
phi_expected = [12, 16, 24, 30];
aff_expected = [312, 512, 1248, 1860];
phi_ok = sum(i = 1, 4, eulerphi(MODS[i]) == phi_expected[i]) == 4;
check(phi_ok,                  "phi(m) = [12,16,24,30] for m in [26,32,52,62]  (PARI eulerphi)");
\\ confirm phi via the SAME construction Rocq uses (count residues coprime to m) — must agree
phi_by_count = vector(4, i, #select(a -> gcd(a, MODS[i]) == 1, [0 .. MODS[i]-1]));
check(phi_by_count == phi_expected, "phi(m) by coprime-residue count = eulerphi (Rocq's filter matches)");
aff_ok = sum(i = 1, 4, eulerphi(MODS[i]) * MODS[i] == aff_expected[i]) == 4;
check(aff_ok,                  "affine group order phi(m)*m = [312,512,1248,1860]");
\\ m=32=2^5: every ODD residue is a unit (16 of them).  Mirrors Rocq units_32_all_odd.
check(select(a -> gcd(a, 32) == 1, [0..31]) == select(a -> a % 2 == 1, [0..31]), \
                               "m=32=2^5: units are EXACTLY the 16 odd residues");
\\ the units set at m=26 pinned in Rocq (units_26_value)
check(select(a -> gcd(a, 26) == 1, [0..25]) == [1,3,5,7,9,11,15,17,19,21,23,25], \
                               "units of Z/26 = {1,3,..,25} (matches Rocq units_26_value)");

\\ ================================================================================================
\\ (2) MULTIPLIER INVERTIBILITY: affmul(m,a,.) is a bijection of Z/m IFF gcd(a,m)=1.
\\     Mirrors Rocq affmul_unit_has_inverse (unit => two-sided inverse) and
\\     affmul_nonunit_collapses (non-unit => collapses 0 and m/g, so not injective).
\\   (a) FORWARD: for every unit a, the image {a*x mod m} is a permutation of {0..m-1}.
bij_fail = 0;
for(i = 1, 4, my(m = MODS[i]); \
  for(a = 1, m-1, if(gcd(a, m) == 1, \
    my(img = Set(vector(m, x, affmul(m, a, x-1)))); \
    if(#img != m, bij_fail++)))); \
check(bij_fail == 0,           "every unit multiplier gives a BIJECTION (image hits all m residues)");
\\   (b) BACKWARD: for every non-unit a (1<gcd(a,m)), affmul(m,a,0)=affmul(m,a,m/g)=0 with 0<m/g<m,
\\       so it is NOT injective.  Mirrors the exact collapse witness in Rocq.
col_fail = 0;
for(i = 1, 4, my(m = MODS[i]); \
  for(a = 1, m-1, my(g = gcd(a, m)); if(g > 1, \
    my(mg = m / g); \
    if(!(affmul(m,a,0) == affmul(m,a,mg) && 0 != mg && mg > 0 && mg < m), col_fail++)))); \
check(col_fail == 0,           "every non-unit multiplier COLLAPSES 0 and m/g (not injective)");
\\   concrete Rocq-pinned cases at m=62: a=3 unit (3*21=63=1 mod 62), a=2 non-unit (collapses 0,31)
check(affmul(62, 21, affmul(62, 3, 7)) == 7 && affmul(62,21,affmul(62,3,40)) == 40, \
                               "m=62: affmul(21) inverts affmul(3)  (Rocq affmul_62_unit_3)");
check(affmul(62, 2, 0) == affmul(62, 2, 31) && 31 == 62/gcd(2,62), \
                               "m=62: affmul(2) collapses 0 and 31   (Rocq affmul_62_nonunit_2)");

\\ ================================================================================================
\\ (3) SHIFT ORBIT LENGTH = m / gcd(k,m), at every candidate modulus.
\\     Mirrors Rocq orbit_return_gen (general) and orbit_32_k1 / orbit_52_k4 / orbit_62_k2.
orb_fail = 0;
for(i = 1, 4, my(m = MODS[i]); \
  for(k = 0, m-1, my(osz = m / gcd(k, m), x0 = 5 % m); \
    if(iter_sh(m, k, osz, x0) != x0, orb_fail++); \
    if(sum(t = 1, osz-1, iter_sh(m, k, t, x0) == x0) != 0, orb_fail++))); \
check(orb_fail == 0,           "shift orbit length = m/gcd(k,m) for ALL k at all four moduli (return at osz, not before)");
\\   concrete Rocq-pinned cases
check(32/gcd(1,32) == 32,      "m=32,k=1  -> one 32-cycle   (Rocq orbit_32_k1)");
check(52/gcd(4,52) == 13,      "m=52,k=4  -> orbit length 13 (Rocq orbit_52_k4)");
check(62/gcd(2,62) == 31,      "m=62,k=2  -> orbit length 31 (Rocq orbit_62_k2)");

\\ ================================================================================================
\\ (4) PER-SYMBOL ENTROPY log2(m) and KEYSPACE growth — the INFORMATION axis (report numbers).
\\     A uniform symbol carries log2(m) bits; the keyed-alphabet keyspace is m! and the bigram
\\     feedback space is m^2.  We print, and assert the ordering/values.
ent = vector(4, i, log(MODS[i]) / log(2));
printf("     per-symbol entropy log2(m): 26->%.3f  32->%.3f  52->%.3f  62->%.3f bits\n", ent[1], ent[2], ent[3], ent[4]);
check(abs(ent[1] - 4.700) < 0.01 && abs(ent[2] - 5.000) < 0.001 && abs(ent[3] - 5.700) < 0.01 && abs(ent[4] - 5.954) < 0.01, \
                               "per-symbol entropy = [4.70, 5.00, 5.70, 5.95] bits");
\\ keyed-alphabet keyspace m! in bits (log2 m!), and bigram space m^2 — printed for the write-up
kbits = vector(4, i, lngamma(MODS[i]+1) / log(2));
printf("     keyed-alphabet keyspace log2(m!): 26->%.1f  32->%.1f  52->%.1f  62->%.1f bits\n", kbits[1], kbits[2], kbits[3], kbits[4]);
check(kbits[1] < kbits[2] && kbits[2] < kbits[3] && kbits[3] < kbits[4], "log2(m!) grows strictly with m (keyspace expands)");
\\ Entropy gain of case (26->52) is exactly +1 bit/symbol (log2 52 - log2 26 = log2 2); digits
\\ (52->62) add only log2(62/52) ~ 0.25 bit — quantifies "digits buy less than case".
check(abs((ent[3] - ent[1]) - 1.0) < 1e-9, "case (26->52) adds EXACTLY +1.000 bit/symbol (log2 2)");
digit_gain = ent[4] - ent[3];
printf("     entropy gain: case (26->52) = +1.000 bit/sym; digits (52->62) = +%.3f bit/sym\n", digit_gain);
check(digit_gain < 0.30,       "digits (52->62) add < 0.30 bit/symbol -- much less than case's +1.0");

\\ ================================================================================================
\\ (5) HAND COST: the tabula recta is an m x m square (cells = m^2).
cells = vector(4, i, MODS[i]^2);
printf("     tabula recta cells m^2: 26->%d  32->%d  52->%d  62->%d\n", cells[1], cells[2], cells[3], cells[4]);
check(cells == [676, 1024, 2704, 3844], "square size m^2 = [676,1024,2704,3844] cells");
check(cells[3] == 4*cells[1],  "m=52 square is EXACTLY 4x the m=26 square (case DOUBLES each axis -> 4x cells)");

\\ ================================================================================================
\\ (6) FREQUENCY-DILUTION PROBE: does mixed case actually flatten the unigram histogram?
\\     Unigram Index of Coincidence IoC = sum n_c(n_c-1) / (N(N-1)).  Lower IoC = flatter = harder
\\     frequency analysis.  We compare a monocase text over 26 symbols against the SAME text with
\\     case applied.  KEY POINT (the weakness the write-up flags): if case is COSMETIC/predictable
\\     (e.g. only sentence-initial capitals), the case bit is nearly constant and adds almost no
\\     flattening; if case is used to carry ~1 real bit/symbol (random here as the upper bound), it
\\     dilutes the histogram toward the 52-symbol floor.  We witness BOTH regimes.
ioc(hist) = my(N = sum(i = 1, #hist, hist[i])); if(N < 2, return(0)); sum(i = 1, #hist, hist[i]*(hist[i]-1)) / (N*(N-1.0));

\\ English-ish unigram weights over A..Z (0-based index c -> weight), scaled to a 5200-letter corpus.
engw = [8.2,1.5,2.8,4.3,12.7,2.2,2.0,6.1,7.0,0.15,0.77,4.0,2.4,6.7,7.5,1.9,0.095,6.0,6.3,9.1,2.8,0.98,2.4,0.15,2.0,0.074];
N = 5200;
mono = vector(26, c, round(engw[c] * N / 100));           \\ 26-bin histogram (monocase)
Nreal = sum(c = 1, 26, mono[c]);
ioc_mono = ioc(mono);

\\ regime A (COSMETIC case): ~5% of letters capitalized, independent of letter -> split each bin
\\ 95/5 into lower/upper across a 52-bin histogram.  Case carries ~H(0.05)=0.29 bit, near-constant.
pcap_cos = 0.05;
mix_cos = vector(52);
for(c = 1, 26, mix_cos[c] = round(mono[c]*(1-pcap_cos)); mix_cos[26+c] = mono[c] - mix_cos[c]);
ioc_cos = ioc(mix_cos);

\\ regime B (SEMANTIC case): case used as a real ~1-bit channel -> ~50% split, maximally diluting.
pcap_sem = 0.50;
mix_sem = vector(52);
for(c = 1, 26, mix_sem[c] = round(mono[c]*(1-pcap_sem)); mix_sem[26+c] = mono[c] - mix_sem[c]);
ioc_sem = ioc(mix_sem);

printf("     unigram IoC: monocase(26)=%.5f  cosmetic-case(52)=%.5f  semantic-case(52)=%.5f\n", ioc_mono, ioc_cos, ioc_sem);
\\ Reference IoCs: uniform over m is ~1/m.  26->0.0385, 52->0.0192.
printf("     uniform-floor IoC: 1/26=%.5f  1/52=%.5f\n", 1.0/26, 1.0/52);
check(ioc_mono > 0.06,         "monocase English IoC ~0.065 (well above the 1/26=0.038 uniform floor -- skewed, breakable)");
\\ THE DILUTION CLAIM, quantified: semantic case roughly HALVES IoC (toward the 52-floor); cosmetic
\\ case barely moves it.  So the flattening is real ONLY if case carries information.
check(ioc_sem < 0.60 * ioc_mono, "SEMANTIC (50%) case roughly halves unigram IoC -- real frequency dilution");
check(ioc_cos > 0.90 * ioc_mono, "COSMETIC (5%) case leaves IoC ~unchanged -- predictable case buys almost nothing");
check(ioc_sem < ioc_cos,       "semantic case flattens strictly more than cosmetic case (information, not glyphs, dilutes)");
\\ HONEST caveat witnessed: even semantic 50/50 case does NOT reach the 52-uniform floor, because the
\\ 26 LETTER frequencies remain English-skewed within each case class -- expanding m dilutes but does
\\ not by itself destroy the frequency signature (the Confusion.v weakness persists at every m).
check(ioc_sem > 1.5 / 52,      "even semantic case stays ABOVE the 1/52 uniform floor -- letter skew survives case expansion");

printf("\nalphabet expansion: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS alphabet-expansion witnesses failed"));
