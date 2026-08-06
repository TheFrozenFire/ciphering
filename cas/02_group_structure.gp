\\ CAS witnesses (PARI/GP) — the ALGEBRAIC STRUCTURE of the Vigenere family.
\\ This is the generalizable core: Vigenere is a TRANSLATION CIPHER over the abelian
\\ group (Z_26^L, +). Encrypting is translation by the key; the map  key |-> E_key  is
\\ a group homomorphism into the symmetric group on messages. These witnesses pin that
\\ structure numerically, cross-checking rocq-proofs/CipherTheory.v (TranslationCipher)
\\ and ciphering/rocq/Vigenere.v (caesar_special_case, key_homomorphism, key_inverse).
\\
\\ Ground truth: c_i = (p_i + k_{i mod L}) mod 26  (see 01_correctness.gp header).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)     = ((x % 26) + 26) % 26;
txt2vec(s) = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);
enc(p, k)  = my(L = #k); vector(#p, i, m26(p[i] + k[(i - 1) % L + 1]));
dec(c, k)  = my(L = #k); vector(#c, i, m26(c[i] - k[(i - 1) % L + 1]));

\\ key algebra in (Z_26^L, +): componentwise add / negate (requires equal length)
kadd(a, b) = vector(#a, i, m26(a[i] + b[i]));
kneg(a)    = vector(#a, i, m26(-a[i]));
kzero(n)   = vector(n, i, 0);

P = txt2vec("DEFENDTHEEASTWALL");        \\ 17 chars; coprime-ish lengths exercise the schedule
setrand(3);

\\ ================================================================================================
\\ (1) IDENTITY:  E_0 = id.  The all-zero key is the group identity; it fixes every message.
check(enc(P, kzero(1))  == P,          "E_0 = id  (period-1 zero key fixes the message)");
check(enc(P, kzero(5))  == P,          "E_0 = id  (period-5 zero key fixes the message)");

\\ ================================================================================================
\\ (2) INVERSE:  D_k = E_{-k}.  Decryption is encryption under the group-inverse key.
inv_fail = 0;
for(t = 1, 300, \
  L  = 1 + random(10); \
  kk = vector(L, i, random(26)); \
  cc = enc(P, kk); \
  if(dec(cc, kk) != enc(cc, kneg(kk)), inv_fail++) \
);
check(inv_fail == 0,                   "D_k = E_{-k}  (decrypt = encrypt under the inverse key)");

\\ ================================================================================================
\\ (3) HOMOMORPHISM / KEY COMPOSITION:  E_{k2} . E_{k1} = E_{k1 (+) k2}.
\\     Encrypting twice equals encrypting once under the summed key -> the map key|->E_key is a
\\     group homomorphism (Z_26^L,+) -> Sym(messages). This is THE reason the family is closed
\\     under composition, and the property a novel scheme must decide to keep or deliberately break.
hom_fail = 0;
for(t = 1, 300, \
  L  = 1 + random(10); \
  k1 = vector(L, i, random(26)); \
  k2 = vector(L, i, random(26)); \
  if(enc(enc(P, k1), k2) != enc(P, kadd(k1, k2)), hom_fail++) \
);
check(hom_fail == 0,                   "E_k2 . E_k1 = E_(k1+k2)  (group homomorphism, equal-length keys)");

\\ ---- the homomorphism image is ABELIAN: composition order does not matter -----------------------
ab_fail = 0;
for(t = 1, 300, \
  L  = 1 + random(10); \
  k1 = vector(L, i, random(26)); \
  k2 = vector(L, i, random(26)); \
  if(enc(enc(P, k1), k2) != enc(enc(P, k2), k1), ab_fail++) \
);
check(ab_fail == 0,                    "E_k1 and E_k2 commute  (the cipher group is abelian)");

\\ ================================================================================================
\\ (4) CAESAR IS THE PERIOD-1 SPECIALIZATION.  Vigenere with a length-1 key [s] is a uniform Caesar
\\     shift by s applied to every position.  Mirrors Rocq `caesar_special_case`.
caes_fail = 0;
for(s = 0, 25, \
  caesar = vector(#P, i, m26(P[i] + s)); \
  if(enc(P, [s]) != caesar, caes_fail++) \
);
check(caes_fail == 0,                  "Vigenere([s]) = Caesar shift-by-s  for all s in 0..25");

\\ ================================================================================================
\\ (5) THE CAESAR SHIFTS FORM THE CYCLIC GROUP Z_26.
\\   (a) order of the generator: applying shift-by-1 exactly 26 times returns to the identity.
c = P;
for(n = 1, 26, c = enc(c, [1]));
check(c == P,                          "shift-by-1 has order 26: (E_1)^26 = id");
\\   (b) the 26 shift permutations are pairwise distinct -> exactly 26 group elements.
imgs = vector(26, s, enc(P, [s - 1]));
check(#Set(imgs) == 26,                "the 26 Caesar shifts are pairwise distinct (|Z_26| = 26)");
\\   (c) closure with wraparound: shift a then shift b = shift ((a+b) mod 26), incl. across 26.
check(enc(enc(P, [20]), [10]) == enc(P, [m26(30)]), "shift closure with wraparound: 20 then 10 = 4");

printf("\ngroup-structure: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS group-structure witnesses failed"));
