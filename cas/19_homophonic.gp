\\ CAS witnesses (PARI/GP) — HOMOPHONIC (one-to-many) and BACONIAN (injective 5-bit) encodings.
\\ Cross-checks the Rocq model in ciphering/rocq/Homophonic.v.
\\
\\ HOMOPHONIC ground truth (mirrors Homophonic.homo_encode / homo_decode EXACTLY):
\\   letter x in 0..25 has codes  x, x+26, x+52, ...  (its residue class mod 26).
\\   encode(x, i) = x + 26*i   (slot i picks the i-th homophone)
\\   decode(c)    = c mod 26   (many-to-one collapse back onto the owning letter)
\\ Correctness is a RIGHT inverse: decode(encode(x,i)) = x for ANY slot i >= 0.  The residue classes
\\ are DISJOINT (fibres of mod 26), so decoding is well defined regardless of the encoder's choice.
\\ More codes for common letters flattens the ciphertext histogram toward uniform (the frequency
\\ story below, connecting to the OTP/perfect-secrecy limit of cas/03).
\\
\\ BACONIAN ground truth (mirrors Homophonic.bacon_bits / bacon_encode / bacon_decode, 26-letter):
\\   letter x -> its 5 bits MSB first: [x\16%2, x\8%2, x\4%2, x\2%2, x%2].
\\   message  -> flat concatenation of 5-bit blocks;  decode reads five bits at a time.
\\   A deterministic BIJECTION onto 5-bit strings (each letter < 32 = 2^5).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Model arithmetic stays 0-based.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)      = ((x % 26) + 26) % 26;
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);

\\ ---- homophonic maps, mirroring Homophonic.homo_encode / homo_decode ----------------------------
h_enc(x, i) = x + 26*i;
h_dec(c)    = m26(c);
\\ whole-message encode under a choice vector, then decode
h_enc_msg(msg, ch) = vector(#msg, i, h_enc(msg[i], ch[i]));
h_dec_msg(ct)      = vector(#ct,  i, h_dec(ct[i]));

\\ ---- baconian maps, mirroring Homophonic.bacon_bits / bacon_encode / bacon_decode ---------------
b_bits(x)   = [(x \ 16) % 2, (x \ 8) % 2, (x \ 4) % 2, (x \ 2) % 2, x % 2];
b_unbits(b) = 16*b[1] + 8*b[2] + 4*b[3] + 2*b[4] + b[5];
b_enc(msg)  = my(out = List()); for(i = 1, #msg, my(bb = b_bits(msg[i])); \
                for(k = 1, 5, listput(out, bb[k]))); Vec(out);
b_dec(bits) = my(out = List(), n = #bits \ 5); \
                for(j = 0, n - 1, listput(out, b_unbits(vector(5, k, bits[5*j + k])))); Vec(out);

\\ ================================================================================================
\\ (1) HOMOPHONIC TEST VECTORS — mirror Rocq homo_E_slot*, homo_E_all_decode, homo_HELLO_*.
check(h_enc(4, 0) == 4,                "E slot0 code = 4  (mirrors homo_E_slot0)");
check(h_enc(4, 1) == 30,               "E slot1 code = 30 (mirrors homo_E_slot1)");
check(h_enc(4, 2) == 56,               "E slot2 code = 56 (mirrors homo_E_slot2)");
check(h_dec_msg([h_enc(4,0), h_enc(4,1), h_enc(4,2)]) == [4, 4, 4], \
                                       "all three E homophones decode to E (mirrors homo_E_all_decode)");

HELLO = txt2vec("HELLO");
CH    = [0, 2, 1, 0, 1];
check(HELLO == [7, 4, 11, 11, 14],     "HELLO -> residues [7,4,11,11,14]");
check(h_enc_msg(HELLO, CH) == [7, 56, 37, 11, 40], \
                                       "HELLO under [0,2,1,0,1] encodes to [7,56,37,11,40] (mirrors homo_HELLO_encode)");
check(h_dec_msg(h_enc_msg(HELLO, CH)) == HELLO, \
                                       "HELLO round-trips (mirrors homo_HELLO_roundtrip)");
\\ the two L's used DIFFERENT codes (37 vs 11) yet both decode to L — genuinely one-to-many
check((h_enc(11,1) != h_enc(11,0)) && (h_dec(h_enc(11,1)) == h_dec(h_enc(11,0))), \
                                       "two homophones of L differ as codes but agree after decode");

\\ ================================================================================================
\\ (2) HOMOPHONIC RIGHT-INVERSE over many random (letter, slot) pairs — mirrors
\\     Rocq homophonic_decode_correct (decode(encode(x,i)) = x for any i >= 0).
setrand(1);
ri_fail = 0;
for(t = 1, 2000, \
  x = random(26); \
  i = random(1000); \
  if(h_dec(h_enc(x, i)) != x, ri_fail++) \
);
check(ri_fail == 0,                    "right-inverse holds on 2000 random (letter, slot) pairs");

\\ ================================================================================================
\\ (3) DISJOINT FIBRES — distinct letters never share a code (mirrors homophonic_letters_disjoint):
\\     encode(x,i) == encode(y,j) forces x == y.  Checked by scanning the code ranges.
setrand(2);
dj_fail = 0;
for(t = 1, 1000, \
  x = random(26); y = random(26); \
  i = random(50);  j = random(50); \
  if(h_enc(x, i) == h_enc(y, j) && x != y, dj_fail++) \
);
check(dj_fail == 0,                    "distinct letters never collide on a shared code (disjoint residue classes)");

\\ ================================================================================================
\\ (4) FREQUENCY FLATTENING — the THEORY point.  A plain substitution merely RELABELS letters, so a
\\     skewed English histogram stays skewed (cas/09).  Homophonic gives common letters MORE codes:
\\     allotting code-slots in PROPORTION to letter frequency makes each individual code roughly
\\     equiprobable, so the ciphertext-symbol histogram flattens toward uniform — the same direction
\\     the OTP takes to the limit (cas/03: a perfectly uniform ciphertext leaks nothing).
\\
\\     Realistic English relative frequencies (x1000), A..Z:
freq = [82,15,28,43,127,22,20,61,70,2,8,40,24,67,75,19,1,60,63,91,28,10,24,2,20,1];
\\ Give letter x a number of homophones proportional to its frequency (>= 1 each), total ~ many codes.
nslots = vector(26, x, max(1, round(freq[x] / 5)));
totslots = sum(x = 1, 26, nslots[x]);
\\ Under uniform choice among a letter's slots, the probability mass on ANY single code =
\\   P(letter x) / nslots[x]  ~=  freq[x] / (1000 * nslots[x]).  Proportional allotment makes this
\\ nearly constant across codes.  Measure spread as max/min of per-code probability.
codeprob = List();
for(x = 1, 26, my(px = freq[x] / 1000.0); for(s = 1, nslots[x], listput(codeprob, px / nslots[x])));
cp = Vec(codeprob);
spread_homo = vecmax(cp) / vecmin(cp);
\\ Contrast: a substitution has exactly ONE code per letter, so its per-code spread is the RAW
\\ letter-frequency spread (max freq / min freq) — far larger.
spread_subst = vecmax(freq) / vecmin(freq) * 1.0;
check(spread_homo < spread_subst, \
      "homophonic per-code histogram is FLATTER than a substitution's (max/min spread smaller)");
\\ and the flattening is dramatic: proportional slots pull the spread down by more than 10x here.
check(spread_homo * 10 < spread_subst, \
      "proportional homophones cut the frequency spread by >10x (toward the uniform/OTP ideal)");
printf("      [freq spread: substitution %.1f  ->  homophonic %.2f  over %d codes]\n", \
       spread_subst, spread_homo, totslots);

\\ ================================================================================================
\\ (5) BACONIAN TEST VECTORS — mirror Rocq bacon_BAC_encode / bacon_BAC_roundtrip / bacon_Z_bits.
BAC = txt2vec("BAC");
check(BAC == [1, 0, 2],                "BAC -> residues [1,0,2]");
check(b_enc(BAC) == [0,0,0,0,1, 0,0,0,0,0, 0,0,0,1,0], \
                                       "BAC encodes to 00001 00000 00010 (mirrors bacon_BAC_encode)");
check(b_dec(b_enc(BAC)) == BAC,        "BAC round-trips (mirrors bacon_BAC_roundtrip)");
check(b_bits(25) == [1,1,0,0,1],       "Z=25 -> 11001, last letter of 26-letter Bacon (mirrors bacon_Z_bits)");

\\ ================================================================================================
\\ (6) BACONIAN BIJECTION + LENGTH — the 26 letters map to 26 DISTINCT 5-bit words, round-trip holds,
\\     and encoding expands length exactly fivefold.  Mirrors baconian_roundtrip / _injective / _length.
words = vector(26, x, b_unbits(b_bits(x - 1)));
check(words == vector(26, x, x - 1),   "each letter is fixed by its 5-bit expansion (symbol bijection)");
check(#Set(words) == 26,               "the 26 letters give 26 distinct 5-bit codewords (injective)");
setrand(3);
bc_fail = 0;
for(t = 1, 1000, \
  n = 1 + random(20); \
  msg = vector(n, i, random(26)); \
  if(b_dec(b_enc(msg)) != msg, bc_fail++); \
  if(#b_enc(msg) != 5*n, bc_fail++) \
);
check(bc_fail == 0,                    "baconian round-trips and expands 5x on 1000 random messages");

printf("\nhomophonic: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS homophonic/baconian witnesses failed"));
