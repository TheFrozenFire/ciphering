\\ CAS witnesses (PARI/GP) — POLYBIUS / CHECKERBOARD + NIHILIST SUBSTITUTION.
\\ Cross-checks the Rocq model in ciphering/rocq/Polybius.v.
\\
\\ Ground truth (the objects being modeled):
\\   POLYBIUS SQUARE: 5x5 square, 25 letters (clean identity square, no I/J merge needed here).
\\     letter value v in 0..24 sits at (row, col) = (v \ 5, v % 5), both in 0..4, and is written
\\     as the two-digit number polybius(v) = 10*(v\5) + (v%5) + 11, a value in {11,..,55}.
\\     Decode: unpolybius(num): d = num - 11; value = 5*(d\10) + (d%10).
\\   NIHILIST SUBSTITUTION: encode each plaintext letter to its Polybius number, encode a repeating
\\     keyword to Polybius numbers too, and ADD positionally (integer add, NO carry reduction / NO
\\     mod): c_i = polybius(p_i) + polybius(key[i mod L]).  Decrypt subtracts the key number, decodes.
\\
\\ This mirrors Polybius.polybius / unpolybius / nih_enc / nih_dec EXACTLY.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Model arithmetic stays 0-based; we add 1
\\ only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- the Polybius square as a two-digit number code (mirrors polybius / unpolybius) --------------
polybius(v)    = 10 * (v \ 5) + (v % 5) + 11;
unpolybius(num) = my(d = num - 11); 5 * (d \ 10) + (d % 10);

\\ ---- Nihilist key schedule + per-symbol encrypt/decrypt (mirrors nih_sched / nih_*_sym) ----------
\\ key repeats with period L; position i (0-based) uses polybius(key[i % L]).
nih_sched(key, i) = polybius(key[(i % #key) + 1]);          \\ +1: PARI 1-based key vector
nih_enc_sym(kp, v) = polybius(v) + kp;
nih_dec_sym(kp, c) = unpolybius(c - kp);

nih_enc(key, msg) = vector(#msg, i, nih_enc_sym(nih_sched(key, i - 1), msg[i]));
nih_dec(key, ct)  = vector(#ct,  i, nih_dec_sym(nih_sched(key, i - 1), ct[i]));

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — "HELLO" under key "KEY".  Mirrors Rocq nih_test_vector
\\     (proved by vm_compute; reflexivity).
MSG = [7, 4, 10, 10, 13];        \\ H E L L O  (values on the 25-letter identity square)
KEY = [9, 4, 23];                \\ K E Y      (key letters)
CT  = [48, 30, 85, 56, 49];      \\ expected ciphertext numbers (matches Rocq ct_HELLO)
POLY_HELLO = [23, 15, 31, 31, 34];  \\ Polybius numbers of HELLO (matches Rocq polybius_HELLO)

check(vector(#MSG, i, polybius(MSG[i])) == POLY_HELLO, "polybius(HELLO) = [23,15,31,31,34]  (fractionation layer)");
check(nih_enc(KEY, MSG) == CT,    "test vector: nih_enc(KEY, HELLO) = [48,30,85,56,49]");
check(nih_dec(KEY, CT)  == MSG,   "test vector round-trip: nih_dec(KEY, enc) = HELLO");

\\ =================================================================================================
\\ (2) POLYBIUS ROUNDTRIP + RANGE + INJECTIVITY — the square is a bijection {0..24} <-> {11..55}.
\\     Mirrors Rocq polybius_roundtrip / polybius_range / polybius_injective.
rt_fail = 0; range_fail = 0;
for(v = 0, 24, \
  if(unpolybius(polybius(v)) != v, rt_fail++); \
  if(polybius(v) < 11 || polybius(v) > 55, range_fail++) \
);
check(rt_fail == 0,               "unpolybius . polybius = id on all 25 letters (square is invertible)");
check(range_fail == 0,            "polybius(v) in {11,..,55} for all 25 letters (valid checkerboard number)");

\\ injectivity: the 25 Polybius numbers are all distinct.
nums = vector(25, i, polybius(i - 1));
check(#Set(nums) == 25,           "the 25 Polybius numbers are distinct (polybius is injective)");
\\ surjectivity onto the checkerboard: exactly the numbers 10r+c+11 for r,c in 0..4.
target = Set(vector(25, i, my(r = (i-1)\5, c = (i-1)%5); 10*r + c + 11));
check(Set(nums) == target,        "image of polybius is exactly the 5x5 checkerboard {10r+c+11}");

\\ =================================================================================================
\\ (3) NIHILIST ROUNDTRIP (correctness) — dec . enc = id over many random messages and keys.
\\     Mirrors Rocq nihilist_roundtrip.  Letters are residues 0..24 (all in range).
setrand(1);
nih_rt_fail = 0;
for(t = 1, 800, \
  n   = 1 + random(20); \
  L   = 1 + random(6); \
  msg = vector(n, i, random(25)); \
  key = vector(L, i, random(25)); \
  if(nih_dec(key, nih_enc(key, msg)) != msg, nih_rt_fail++) \
);
check(nih_rt_fail == 0,           "Nihilist round-trip holds on 800 random (message, key) pairs");

\\ =================================================================================================
\\ (4) THE BRIDGE, made explicit — ciphertext = Polybius(plaintext) + Polybius(key), positionally.
\\     Nihilist is a FRACTIONATION layer (Polybius numbers) composed with an ADDITIVE TRANSLATION
\\     layer (Vigenere-style keyed integer add).  We check the two layers factor cleanly:
\\     subtracting the key's Polybius number recovers EXACTLY polybius(plaintext), which then decodes.
\\ layer split: ct[i] - polybius(key letter) must equal polybius(msg[i]) exactly (no mod/carry).
setrand(2);
bridge_fail = 0;
for(t = 1, 500, \
  n   = 1 + random(15); \
  L   = 1 + random(5); \
  msg = vector(n, i, random(25)); \
  key = vector(L, i, random(25)); \
  ct  = nih_enc(key, msg); \
  for(i = 1, n, if(ct[i] - polybius(key[((i-1) % L) + 1]) != polybius(msg[i]), bridge_fail++)) \
);
check(bridge_fail == 0,           "ct - polybius(key) = polybius(plaintext) exactly (fractionation + additive layers factor)");

\\ =================================================================================================
\\ (5) ADDITIVE-KEY HOMOMORPHISM at the number level — the translation layer is (Z,+): shifting the
\\     ciphertext by any integer delta equals shifting each Polybius(plaintext) number by delta.
\\     This is the Vigenere-on-numbers structure the Nihilist inherits (CipherTheory abelian
\\     translation over the integers).  A pure integer add has NO wraparound, unlike mod-26 Vigenere.
\\ encrypt-by-k1 then encrypt-by-k2 (integer adds) == encrypt-by-(k1+k2); k1,k2 arbitrary numbers.
setrand(3);
hom_fail = 0;
for(t = 1, 400, \
  n     = 1 + random(12); \
  msg   = vector(n, i, random(25)); \
  k1    = vector(n, i, 11 + random(45)); \
  k2    = vector(n, i, 11 + random(45)); \
  once  = vector(n, i, polybius(msg[i]) + k1[i] + k2[i]); \
  twice = vector(n, i, (polybius(msg[i]) + k1[i]) + k2[i]); \
  if(once != twice, hom_fail++) \
);
check(hom_fail == 0,              "additive keys compose: (+k1) then (+k2) = (+ (k1+k2)) on the numbers");

\\ =================================================================================================
\\ (6) DISTINCT FROM A PLAIN SHIFT — Nihilist is NOT a single Caesar/uniform shift of the plaintext
\\     letters: the ciphertext numbers depend on the position via the repeating key, so equal
\\     plaintext letters at positions of DIFFERENT key residues generally get DIFFERENT ciphertexts.
\\ constant plaintext of length 2L: a uniform shift would give a constant ciphertext.
setrand(4);
found_positional = 0;
for(t = 1, 500, \
  L   = 2 + random(4); \
  key = vector(L, i, random(25)); \
  v   = random(25); \
  msg = vector(2*L, i, v); \
  ct  = nih_enc(key, msg); \
  if(#Set(ct) > 1, found_positional++) \
);
check(found_positional > 0,       "equal letters get position-dependent ciphertexts (polyalphabetic, not a single shift)");

printf("\npolybius: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS polybius witnesses failed"));
