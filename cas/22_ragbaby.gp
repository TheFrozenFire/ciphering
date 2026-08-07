\\ CAS witnesses (PARI/GP) — RAGBABY: a POSITION-DEPENDENT shift over a keyed alphabet.
\\ Cross-checks the Rocq model in ciphering/rocq/Ragbaby.v.  Ragbaby (ACA class 4) numbers a keyed
\\ alphabet 1..N (classically N=24: J folded on I, W dropped) and enciphers each letter by a shift
\\ that depends on WHERE it sits: the letter at word w (1-based), in-word position p (1-based) is
\\ shifted by (w + p), wrapping around the alphabet.  The schedule is a function of the text's
\\ SEGMENTATION into words, not a global counter (Vigenere) nor feedback of enciphered values
\\ (Autokey).  Once every letter is mapped to its keyed-alphabet INDEX (residue 0..N-1) the cipher
\\ is exactly a modular stream shift  c_i = (m_i + sched_i) mod N  with sched_i = w_i + p_i.
\\
\\ Ground truth (the object being modeled, mirroring Ragbaby.v EXACTLY):
\\   modulus mR = 24.  residues 0..23 are keyed-alphabet indices.
\\   ragbaby_shifts(words): flat list; word w (1-based), position p (1-based) -> shift w+p.
\\   encrypt: c_i = (m_i + sched_i) mod 24     decrypt: m_i = (c_i - sched_i) mod 24
\\   keyed_alphabet(kw): keyword letters first (dedup), then the 24-letter Ragbaby alphabet
\\     (A..Z minus J and W) in order.  Mirrors Ragbaby.keyed_alphabet / rag_alphabet.
\\
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  We keep the MODEL 0-based in the index
\\ arithmetic and only add 1 when indexing a PARI vector.  The 1..N vs 0..N-1 alphabet NUMBERING is
\\ a constant +1 relabelling that cancels in a shift (see the Rocq header), so residues suffice.
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

mR = 24;

\\ ---- the 24-letter Ragbaby alphabet as residues 0..23 (A..Z minus J=9 and W=22) ---------------
rag_alphabet = [0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25];

\\ ---- keyed-alphabet constructor: keyword (dedup, order kept) then the Ragbaby alphabet ---------
\\ mirrors Ragbaby.keyed_alphabet.  Membership over the FULL 0..25 residue range so J/W (never in
\\ rag_alphabet) simply never appear.
keyed_alphabet(kw) = my(seen = vector(26), out = List()); \
  for(i = 1, #kw, \
    if(seen[kw[i] + 1] == 0, seen[kw[i] + 1] = 1; listput(out, kw[i]))); \
  for(j = 1, #rag_alphabet, \
    my(c = rag_alphabet[j]); \
    if(seen[c + 1] == 0, seen[c + 1] = 1; listput(out, c))); \
  Vec(out);

\\ ---- the position schedule: flat list of shifts w+p over a word layout -------------------------
\\ words is a vector of words; each word is a vector of residues.  mirrors ragbaby_shifts.
ragbaby_shifts(words) = my(out = List()); \
  for(w = 1, #words, \
    my(wd = words[w]); \
    for(p = 1, #wd, listput(out, w + p))); \
  Vec(out);

\\ ---- encrypt / decrypt as a modular stream shift, mirroring Ragbaby.ragbaby_enc/dec ------------
ragbaby_enc(words, msg) = my(s = ragbaby_shifts(words)); \
  vector(#msg, i, (msg[i] + s[i]) % mR);
ragbaby_dec(words, ct)  = my(s = ragbaby_shifts(words)); \
  vector(#ct, i, ((ct[i] - s[i]) % mR + mR) % mR);

is_perm24(sg) = (#sg == 24) && (#Set(sg) == 24) && (Set(sg) == Set(rag_alphabet));

\\ ================================================================================================
\\ (1) THE SCHEDULE IS w+p — mirrors Rocq `ragbaby_shifts_value` and `ragbaby_sched_correct`.
RBW = [[0,1,2], [4,5]];
check(ragbaby_shifts(RBW) == [2,3,4,3,4], "schedule flattens to word+position sums [2,3,4,3,4]");

\\ ================================================================================================
\\ (2) THE CONCRETE TEST VECTOR — mirrors Rocq `ragbaby_test_vector` (proved by vm_compute).
RBM = [0,1,2,4,5];
RBC = [2,4,6,7,9];
check(ragbaby_enc(RBW, RBM) == RBC, "test vector: enc([0,1,2,4,5], layout) = [2,4,6,7,9]");
check(ragbaby_dec(RBW, RBC) == RBM, "test vector round-trip: dec(enc(msg)) = msg");

\\ ================================================================================================
\\ (3) THE KEYED ALPHABET — mirrors Rocq `alpha_BLACK_value`.  Keyword BLACKSMITH (J-free residues).
KW    = [1,11,0,2,10,18,12,8,19,7];
ALPHA = keyed_alphabet(KW);
check(ALPHA == [1,11,0,2,10,18,12,8,19,7, 3,4,5,6,13,14,15,16,17,20,21,23,24,25], \
      "keyed alphabet BLACKSMITH matches Rocq alpha_BLACK_value");
check(is_perm24(ALPHA), "keyed alphabet is a permutation of the 24-letter Ragbaby alphabet");

\\ ================================================================================================
\\ (4) ROUND-TRIP (correctness) — dec . enc = id over many random layouts and messages.
\\     Mirrors Rocq `ragbaby_roundtrip`.  Build a random word layout, encipher its concatenation.
setrand(1);
rt_fail = 0;
for(t = 1, 500, \
  nw = 1 + random(6); \
  words = vector(nw, w, my(ln = 1 + random(6)); vector(ln, i, random(mR))); \
  msg = concat(words); \
  if(ragbaby_dec(words, ragbaby_enc(words, msg)) != msg, rt_fail++) \
);
check(rt_fail == 0, "round-trip holds on 500 random (word-layout, message) pairs");

\\ ================================================================================================
\\ (5) POSITION-DEPENDENCE — the SAME letter enciphers DIFFERENTLY at different (word,position)
\\     coordinates (this is the whole point of Ragbaby, vs a monoalphabetic substitution).
\\     A single repeated letter across a layout produces distinct ciphertext letters wherever the
\\     coordinate sums w+p differ mod 24.
\\ Layout [[3,3],[3]]: coordinates (1,1)->shift 2, (1,2)->shift 3, (2,1)->shift 3.  Same plaintext
\\ letter 3 everywhere; shifts are [2,3,3].  So ciphertext positions 1 and 2 must DIFFER (2 vs 3),
\\ and positions 2 and 3 must MATCH (both shift 3) — position-dependence, exactly.
PDW = [[3,3], [3]];
PDS = ragbaby_shifts(PDW);
check(PDS == [2,3,3], "position-dependence layout gives shifts [2,3,3]");
PDC = ragbaby_enc(PDW, concat(PDW));
check(PDC[1] != PDC[2], "same letter enciphers DIFFERENTLY when w+p differs (pos 1 vs 2)");
check(PDC[2] == PDC[3], "same letter enciphers IDENTICALLY when w+p matches (pos 2 vs 3)");

\\ ================================================================================================
\\ (6) INJECTIVITY — for a fixed layout, distinct in-range messages give distinct ciphertexts.
\\     Mirrors Rocq `ragbaby_enc_injective`.  A per-position shift is a bijection, so enc is
\\     injective letter-by-letter, hence on whole messages.
setrand(3);
inj_fail = 0;
for(t = 1, 300, \
  nw = 1 + random(5); \
  words = vector(nw, w, my(ln = 1 + random(5)); vector(ln, i, random(mR))); \
  s = ragbaby_shifts(words); \
  bij = 1; \
  for(i = 1, #s, my(im = vector(mR, x, (x - 1 + s[i]) % mR)); if(#Set(im) != mR, bij = 0)); \
  if(!bij, inj_fail++) \
);
check(inj_fail == 0, "every per-position shift is a bijection on the 24 residues over 300 layouts");

printf("\nragbaby: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS ragbaby witnesses failed"));
