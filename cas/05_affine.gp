\\ CAS witnesses (PARI/GP) — AFFINE (linear monoalphabetic) cipher + ATBASH.
\\ Cross-checks the Rocq theorems in ciphering/rocq/Affine.v.
\\
\\ Ground truth (the object being modeled):
\\   alphabet A..Z <-> 0..25, modulus m = 26.
\\   encrypt:  c = (a*p + b) mod 26          with gcd(a,26)=1  (a a unit of Z/26)
\\   decrypt:  p = (ainv*(c - b)) mod 26      with a*ainv = 1 (mod 26)
\\   Atbash is the special case a=25 (=-1), b=25; it is its own inverse.
\\ These mirror Affine.affine_enc / affine_dec in the Rocq model exactly.
\\
\\ The 12 units of Z/26 are {1,3,5,7,9,11,15,17,19,21,23,25} (those coprime to 26).
\\ We sweep ALL 12 units x all 26 shifts x all 26 plaintext residues for round-trip,
\\ and show a NON-unit multiplier (a=2) collides — the "must be a unit" witness.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). Residue sign pinned via m26.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)      = ((x % 26) + 26) % 26;                 \\ least nonneg residue, sign-agnostic
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));

\\ ---- the affine symbol maps, mirroring the Rocq definitions -------------------------------------
aenc(p, a, b)    = m26(a * p + b);
adec(c, ai, b)   = m26(ai * (c - b));
aenc_msg(v, a, b)  = vector(#v, i, aenc(v[i], a, b));
adec_msg(v, ai, b) = vector(#v, i, adec(v[i], ai, b));

\\ units of Z/26 and their modular inverses
units = select(a -> gcd(a, 26) == 1, [1..25]);
check(units == [1,3,5,7,9,11,15,17,19,21,23,25], "the 12 units of Z/26 are exactly the coprimes");

\\ ================================================================================================
\\ (1) TEST VECTOR — HELLO -> RCLLA under (a=5, b=8).  Mirrors Rocq `affine_test_vector`.
P  = txt2vec("HELLO");
C5 = txt2vec("RCLLA");
check(aenc_msg(P, 5, 8) == C5,                 "test vector: enc(HELLO, a=5,b=8) = RCLLA");
check(vec2txt(aenc_msg(P, 5, 8)) == "RCLLA",   "test vector prints the expected ciphertext string");
inv5 = lift(Mod(5, 26)^-1);
check(inv5 == 21,                              "5^-1 = 21 (mod 26)  [the Rocq ainv]");
check(m26(5 * 21) == 1,                        "5 * 21 = 1 (mod 26)  [Rocq affine_5_unit]");
check(adec_msg(C5, 21, 8) == P,                "test vector round-trip: dec(RCLLA, ainv=21,b=8) = HELLO");

\\ ================================================================================================
\\ (2) ROUND-TRIP — decrypt . encrypt = id, EXHAUSTIVELY over all units x all b x all p.
\\     Mirrors Rocq `affine_roundtrip` (parametric on a*ainv = 1 mod 26).
rt_fail = 0;
for(k = 1, #units, \
  a  = units[k]; \
  ai = lift(Mod(a, 26)^-1); \
  if(m26(a * ai) != 1, rt_fail++); \
  for(b = 0, 25, \
    for(p = 0, 25, \
      if(adec(aenc(p, a, b), ai, b) != p, rt_fail++) \
    ) \
  ) \
);
check(rt_fail == 0, "round-trip holds for ALL 12 units x 26 shifts x 26 plaintexts (8112 cases)");

\\ ---- injectivity: for a unit a, enc(.,a,b) is a bijection on the 26 residues ---------------------
inj_fail = 0;
for(k = 1, #units, \
  a = units[k]; \
  for(b = 0, 25, \
    img = vector(26, p, aenc(p - 1, a, b)); \
    if(#Set(img) != 26, inj_fail++) \
  ) \
);
check(inj_fail == 0, "for every unit a: enc(.,a,b) permutes the 26 residues (injective)");

\\ ================================================================================================
\\ (3) THE UNIT CONDITION IS NECESSARY — a NON-unit multiplier collides (is NOT injective).
\\     Mirrors Rocq `affine_nonunit_collides`: a=2 sends p and p+13 to the same ciphertext.
coll_ok = 1;
for(b = 0, 25, \
  for(p = 0, 25, \
    if(aenc(p, 2, b) != aenc(m26(p + 13), 2, b), coll_ok = 0) \
  ) \
);
check(coll_ok == 1,                "non-unit a=2: enc(p,2,b) = enc(p+13,2,b) for all p,b (collision)");
check(0 != m26(0 + 13),            "the colliding plaintexts 0 and 13 are distinct residues");
check(#Set(vector(26, p, aenc(p - 1, 2, 0))) == 13, "non-unit a=2 hits only 13 of 26 residues (2-to-1, not a bijection)");
\\ every non-unit multiplier fails to be a bijection (the general necessity statement)
nonunit_bij = 0;
for(a = 0, 25, \
  if(gcd(a, 26) != 1, \
    if(#Set(vector(26, p, aenc(p - 1, a, 0))) == 26, nonunit_bij++) \
  ) \
);
check(nonunit_bij == 0,            "NO non-unit multiplier gives a bijection (unit condition is necessary)");

\\ ================================================================================================
\\ (4) ATBASH — the a=25(=-1), b=25 special case; reverses the alphabet and is self-inverse.
\\     Mirrors Rocq `atbash_involutive`, `atbash_test_vector`, `atbash_25_unit`.
atb(x) = aenc(x, 25, 25);
check(m26(25 * 25) == 1,               "25 * 25 = 1 (mod 26): Atbash multiplier is self-inverse");
check(vector(3, i, atb([0,1,25][i])) == [25,24,0], "Atbash: A->Z, B->Y, Z->A");
atb_fail = 0;
for(x = 0, 25, if(atb(atb(x)) != x, atb_fail++));
check(atb_fail == 0,                   "Atbash is an involution: atb(atb(x)) = x for all residues");
check(vec2txt(vector(26, i, atb(i - 1))) == "ZYXWVUTSRQPONMLKJIHGFEDCBA", "Atbash of the alphabet is the reversed alphabet");

printf("\naffine: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS affine witnesses failed"));
