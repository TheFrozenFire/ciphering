\\ CAS witnesses (PARI/GP) — PORTA, the reciprocal 13-alphabet polyalphabetic cipher.
\\ Cross-checks ciphering/rocq/Porta.v and the reusable framework in
\\ rocq-proofs/CipherTheory.v.  Porta is a RECIPROCAL (self-inverse) cipher like Beaufort:
\\ enciphering twice with the same key returns the plaintext (enc = dec).  Unlike Beaufort,
\\ the 26 key letters pair up into only 13 alphabets (row index = letter \ 2), and each row
\\ swaps the two halves of the alphabet {A..M} <-> {N..Z}.
\\
\\ Ground truth (alphabet A..Z <-> 0..25, key schedule row_{i mod L}, i 0-based, row s in 0..12):
\\   Porta:  c_i = ((p_i + s) mod 13) + 13   if p_i < 13   (first half -> second half)
\\           c_i = (p_i - s) mod 13          if p_i >= 13  (second half -> first half)
\\   INVOLUTION: porta(porta(p, K), K) = p.  This mirrors porta_step / porta_enc in the Rocq
\\   model exactly (standard ACA Porta table).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- representation: text <-> residue vectors over Z_26 -----------------------------------------
m26(x)      = ((x % 26) + 26) % 26;                 \\ least nonneg residue, sign-agnostic
m13(x)      = ((x % 13) + 13) % 13;
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0
vec2txt(v)  = Strchr(vector(#v, i, v[i] + 65));
\\ key letters -> Porta row index in 0..12 (A/B -> 0, C/D -> 1, ..., Y/Z -> 12)
txt2rows(s) = my(v = Vecsmall(s)); vector(#v, i, (v[i] - 65) \ 2);

\\ ---- the Porta step and the periodic-schedule cipher, mirroring the Rocq definitions ------------
porta_step(s, x) = if(x < 13, m13(x + s) + 13, m13(x - s));
porta(p, rows)   = my(L = #rows); vector(#p, i, porta_step(rows[(i - 1) % L + 1], p[i]));  \\ enc=dec

P = txt2vec("ATTACKATDAWN");
R = txt2rows("LEMON");        \\ LEMON -> rows [5, 2, 6, 7, 6]

\\ ================================================================================================
\\ (1) TEST VECTOR — the fixed point, mirroring the Rocq vm_compute theorem.
check(R == [5, 2, 6, 7, 6],                     "key rows: LEMON -> [5,2,6,7,6] (letter\\2)");
check(porta(P, R) == txt2vec("SEAUVPPAXTEL"),   "porta test vector: porta(ATTACKATDAWN, LEMON) = SEAUVPPAXTEL");
check(vec2txt(porta(P, R)) == "SEAUVPPAXTEL",   "porta test vector prints the expected string");

\\ ================================================================================================
\\ (2) STANDARD ACA PORTA TABLE — reproduce rows 0 and 1 (keys A/B and C/D).  Row s sends the
\\     first half A..M (0..12) to a cyclic shift of the second half N..Z.
check(vector(13, i, porta_step(0, i-1)) == vector(13, i, i-1+13),   "ACA row 0 (A/B): A..M -> NOPQRSTUVWXYZ");
check(vec2txt(vector(13, i, porta_step(1, i-1))) == "OPQRSTUVWXYZN", "ACA row 1 (C/D): A..M -> OPQRSTUVWXYZN");

\\ ================================================================================================
\\ (3) PORTA IS AN INVOLUTION — porta(porta(p, K), K) = p, i.e. encrypt = decrypt.  This is the
\\     reciprocal property (mirrors Rocq porta_involution / porta_roundtrip / porta_step_involutive).
check(porta(porta(P, R), R) == P,               "porta involution on the test vector: porta(porta(P,R),R) = P");
\\ symbol-level involution over every (row, letter):
si_fail = 0;
for(s = 0, 12, for(x = 0, 25, if(porta_step(s, porta_step(s, x)) != x, si_fail++)));
check(si_fail == 0,                             "porta step is self-inverse on all 13*26 (row, letter) pairs");
\\ each row is a permutation of the 26 letters (bijectivity of the alphabet map):
perm_fail = 0;
for(s = 0, 12, if(vecsort(vector(26, i, porta_step(s, i-1))) != vector(26, i, i-1), perm_fail++));
check(perm_fail == 0,                           "each Porta row is a permutation of the 26 letters");
\\ message-level involution over many random (rows, msg):
setrand(1);
mi_fail = 0;
for(t = 1, 500, \
  n  = 1 + random(40); \
  L  = 1 + random(12); \
  pp = vector(n, i, random(26)); \
  rr = vector(L, i, random(13)); \
  if(porta(porta(pp, rr), rr) != pp, mi_fail++) \
);
check(mi_fail == 0,                             "porta involution on 500 random (msg, rows) pairs");

\\ ================================================================================================
\\ (4) KEY PAIRING — key letters 2t and 2t+1 select the SAME row t (mirrors porta_key_pairing).
\\     So the 26 key letters collapse to 13 alphabets: effective 13^L, not 26^L.
kp_fail = 0;
for(t = 0, 12, if((2*t) \ 2 != t || (2*t + 1) \ 2 != t, kp_fail++));
check(kp_fail == 0,                             "key pairing: letters 2t and 2t+1 both give row t (13 alphabets)");
\\ ...and the two paired letters produce identical ciphertext (mirrors porta_paired_letters_agree):
pl_fail = 0;
for(t = 0, 12, for(x = 0, 25, if(porta_step((2*t)\2, x) != porta_step((2*t+1)\2, x), pl_fail++)));
check(pl_fail == 0,                             "paired key letters 2t / 2t+1 encipher identically on every letter");

printf("\nporta: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS porta witnesses failed"));
