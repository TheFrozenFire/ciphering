\\ CAS witnesses (PARI/GP) — SIMPLE / KEYED MONOALPHABETIC SUBSTITUTION.
\\ Cross-checks the Rocq model in ciphering/rocq/Substitution.v: a substitution cipher is a
\\ pure PERMUTATION OF THE ALPHABET (an element of Sym(26)) applied to every symbol.  Unlike a
\\ transposition (which permutes POSITIONS, letters opaque), a substitution fixes positions and
\\ remaps each letter's VALUE.  There is no modulus arithmetic on the message: encryption is a
\\ per-symbol TABLE LOOKUP  c_i = sg[p_i]  and decryption is the lookup through sg^{-1}.
\\
\\ Ground truth (the object being modeled):
\\   alphabet A..Z <-> 0..25.  sg = a permutation of {0,..,25} (a length-26 list).
\\   encrypt:  c = sg[p]              decrypt:  p = sg^{-1}[c]
\\   These mirror Substitution.subst_symbol / subst_enc / subst_dec in the Rocq model EXACTLY.
\\   The keyed-alphabet constructor mirrors Substitution.keyed_alphabet: keyword letters first
\\   (deduplicated), then the remaining alphabet letters in order.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  We keep the MODEL 0-based inside the
\\ index arithmetic and only add 1 when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- text <-> residue vectors ------------------------------------------------------------------
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- substitution as a per-symbol lookup, mirroring Substitution.subst_symbol -------------------
\\ sg is a 0-based length-26 permutation list; x is a residue 0..25.
sub_sym(sg, x) = sg[x + 1];
sub_enc(sg, msg) = vector(#msg, i, sub_sym(sg, msg[i]));

\\ ---- inverse alphabet (0-based): inv[sg[k]] = k ----------------------------------------------
inv_alpha(sg) = my(inv = vector(26)); \
  for(k = 1, 26, inv[sg[k] + 1] = k - 1); \
  inv;
sub_dec(sg, ct) = sub_enc(inv_alpha(sg), ct);

\\ ---- is a 0-based list a permutation of {0,..,25}? ----------------------------------------------
is_perm26(sg) = (#sg == 26) && (#Set(sg) == 26) && (vecmin(sg) == 0) && (vecmax(sg) == 25);

\\ ---- the keyed-alphabet constructor, mirroring Substitution.keyed_alphabet ----------------------
\\ keyword letters first (dedup, order preserved), then the remaining alphabet letters in order.
keyed_alphabet(kw) = my(seen = vector(26), out = List()); \
  for(i = 1, #kw, \
    if(seen[kw[i] + 1] == 0, seen[kw[i] + 1] = 1; listput(out, kw[i]))); \
  for(c = 0, 25, \
    if(seen[c + 1] == 0, seen[c + 1] = 1; listput(out, c))); \
  Vec(out);

\\ ================================================================================================
\\ (1) THE KEYED-ALPHABET TEST VECTOR — keyword KEYWORD, message HELLO.
\\     Mirrors Rocq `alpha_KEYWORD_value`, `subst_test_vector` (proved by vm_compute; reflexivity).
KW    = txt2vec("KEYWORD");
check(KW == [10, 4, 24, 22, 14, 17, 3], "KEYWORD -> residues [10,4,24,22,14,17,3]");
SIGMA = keyed_alphabet(KW);
check(SIGMA == [10,4,24,22,14,17,3, 0,1,2,5,6,7,8,9,11,12,13,15,16,18,19,20,21,23,25], \
      "KEYWORD keyed alphabet matches Rocq alpha_KEYWORD_value");
check(is_perm26(SIGMA),               "KEYWORD keyed alphabet is a permutation of the 26 letters");

P = txt2vec("HELLO");
C = txt2vec("AOGGJ");
check(sub_enc(SIGMA, P) == C,         "test vector: enc(HELLO, KEYWORD alphabet) = AOGGJ");
check(vec2txt(sub_enc(SIGMA, P)) == "AOGGJ", "test vector prints the expected ciphertext string");
check(sub_dec(SIGMA, C) == P,         "test vector round-trip: dec(enc(HELLO)) = HELLO");

\\ ================================================================================================
\\ (2) ROUND-TRIP (correctness) — dec . enc = id over a random permutation sg of {0,..,25} and
\\     many random messages.  Mirrors Rocq `subst_roundtrip`.
setrand(1);
rt_fail = 0;
for(t = 1, 500, \
  perm = vecsort(vector(26, i, [random(1000000), i - 1]), , 0); \
  sg = vector(26, i, perm[i][2]); \
  if(!is_perm26(sg), rt_fail++, \
     n = 1 + random(40); \
     msg = vector(n, i, random(26)); \
     if(sub_dec(sg, sub_enc(sg, msg)) != msg, rt_fail++)) \
);
check(rt_fail == 0,                   "round-trip holds on 500 random (alphabet permutation, message) pairs");

\\ ================================================================================================
\\ (3) ENCRYPTION IS INJECTIVE ON IN-RANGE MESSAGES — for a fixed sg, distinct in-range messages
\\     give distinct ciphertexts.  Mirrors Rocq `subst_enc_injective`.  Since sg is a bijection
\\     on the 26 letters, enc is injective letter-by-letter, hence on whole messages.
setrand(2);
inj_fail = 0;
for(t = 1, 300, \
  perm = vecsort(vector(26, i, [random(1000000), i - 1]), , 0); \
  sg = vector(26, i, perm[i][2]); \
  img = vector(26, p, sub_sym(sg, p - 1)); \
  if(#Set(img) != 26, inj_fail++) \
);
check(inj_fail == 0,                  "every random sg permutes the 26 residues (letter-level injective) over 300 cases");

\\ ================================================================================================
\\ (4) THE KEYED-ALPHABET CONSTRUCTOR ALWAYS GIVES A PERMUTATION — for many random keywords (any
\\     length, any letters, with duplicates) the constructor yields an element of Sym(26).
\\     Mirrors Rocq `alpha_KEYWORD_is_perm` (generalized over keywords).
setrand(3);
kc_fail = 0;
for(t = 1, 500, \
  L  = random(30); \
  kw = vector(L, i, random(26)); \
  sig = keyed_alphabet(kw); \
  if(!is_perm26(sig), kc_fail++) \
);
check(kc_fail == 0,                   "keyed-alphabet constructor yields a permutation of {0,..,25} on 500 random keywords");

\\ ================================================================================================
\\ (5) THE ALPHABET MULTISET IS PRESERVED (a substitution RELABELS, never destroys frequencies).
\\     Mirrors Rocq `subst_alphabet_is_permutation`: the tabulated cipher alphabet is a permutation
\\     of {0,..,25}.  This is precisely WHY frequency analysis breaks a substitution: the letter
\\     frequency profile is permuted, not flattened.
setrand(4);
ms_fail = 0;
for(t = 1, 300, \
  perm = vecsort(vector(26, i, [random(1000000), i - 1]), , 0); \
  sg = vector(26, i, perm[i][2]); \
  if(vecsort(sg) != vector(26, i, i - 1), ms_fail++) \
);
check(ms_fail == 0,                   "cipher alphabet is a permutation of {0,..,25} (multiset preserved) on 300 cases");

printf("\nsubstitution: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS substitution witnesses failed"));
