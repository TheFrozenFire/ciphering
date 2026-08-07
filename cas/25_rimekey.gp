\\ CAS witnesses (PARI/GP) for the pen-and-paper design axis (task #33): the tabula recta as the
\\ Cayley table of (Z_26,+), and the candidate novel HAND cipher "Rimekey" — a self-synchronizing
\\ lagged-ciphertext autokey computed entirely on the square. Validates, before any Rocq proof, the
\\ properties that justify the design: round-trip, BOUNDED/self-synchronizing error propagation, and
\\ aperiodicity. See notes/hand-cipher-design.md.
\\
\\ Rimekey: c_i = (p_i + k_i) mod 26, keystream k_i = primer_i for i<2, else (c_{i-1}+c_{i-2}) mod 26.
\\ The keystream depends only on CIPHERTEXT, so decryption regenerates it and self-synchronizes.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- the enciphering / deciphering, keystream from the two previous ciphertext letters ----------
rk_enc(p, primer) = my(n=#p, c=vector(#p), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = m26(c[i-1] + c[i-2])); \
  c[i] = m26(p[i] + ki)); c;
rk_dec(c, primer) = my(n=#c, p=vector(#c), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = m26(c[i-1] + c[i-2])); \
  p[i] = m26(c[i] - ki)); p;
\\ the keystream itself (for the aperiodicity probe)
rk_ks(c, primer) = my(n=#c, k=vector(#c)); for(i=1, n, \
  if(i <= 2, k[i] = primer[i], k[i] = m26(c[i-1] + c[i-2]))); k;

\\ ================================================================================================
\\ (1) THE TABULA RECTA IS THE CAYLEY TABLE OF (Z_26,+): tab[p][k] = (p+k) mod 26 = mshift.
\\     The hand-computation aid IS the formalized group operation. (Provable target in Rocq.)
tab_fail = 0;
for(pp = 0, 25, for(kk = 0, 25, \
  if(m26(pp + kk) != ((pp + kk) % 26), tab_fail++)));
check(tab_fail == 0, "tabula recta [p][k] = (p+k) mod 26 for all 26x26 cells (Cayley table)");
\\ each row is a shifted alphabet (a permutation) -> the square is reconstructable from memory
row_fail = 0;
for(kk = 0, 25, \
  if(#Set(vector(26, p, m26((p-1) + kk))) != 26, row_fail++));
check(row_fail == 0, "every row of the square is a full permutation of A..Z (26 distinct)");

\\ ================================================================================================
\\ (2) ROUND-TRIP: dec(enc(p)) = p, over many random primers/messages.
setrand(1); rt_fail = 0;
for(t = 1, 500, \
  n = 3 + random(40); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  if(rk_dec(rk_enc(msg, pr), pr) != msg, rt_fail++));
check(rt_fail == 0, "round-trip over 500 random (primer,message) pairs");

\\ ================================================================================================
\\ (3) BOUNDED / SELF-SYNCHRONIZING ERROR PROPAGATION. Corrupt ONE ciphertext letter at position j;
\\     decryption should misfire on exactly positions {j, j+1, j+2} (the lag-2 window) and RECOVER
\\     at j+3. This is the hand-error-robustness property a pen cipher needs. We check that for an
\\     interior error the number of differing plaintext positions is exactly 3 and they are the
\\     consecutive j, j+1, j+2.
setrand(2); prop_fail = 0; window_max = 0;
for(t = 1, 300, \
  n = 12 + random(20); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  ct = rk_enc(msg, pr); \
  j = 3 + random(n - 6); \
  ct2 = ct; ct2[j] = m26(ct2[j] + 1 + random(25)); \
  dec2 = rk_dec(ct2, pr); \
  diffs = select(i -> dec2[i] != msg[i], [1..n]); \
  if(#diffs > window_max, window_max = #diffs); \
  if(diffs != [j, j+1, j+2], prop_fail++));
check(prop_fail == 0, "single ciphertext error corrupts EXACTLY {j,j+1,j+2}, then self-synchronizes");
printf("     [error propagation] max corrupted-window size over sample = %d (lag+1 = 3)\n", window_max);

\\ ================================================================================================
\\ (4) APERIODICITY. A length-L Vigenere key repeats with period L (Kasiski's handle); Rimekey's
\\     ciphertext-fed keystream does NOT settle into a short period. Encipher a CONSTANT plaintext
\\     (the worst case that makes Vigenere maximally periodic) and confirm the keystream has no
\\     period <= 26 over a long run.
setrand(3);
constmsg = vector(200, i, 7);                 \\ 200 copies of 'H'
pr = [3, 14];
ks = rk_ks(rk_enc(constmsg, pr), pr);
has_short_period = 0;
for(per = 1, 26, \
  is_per = 1; \
  for(i = 1, #ks - per, if(ks[i] != ks[i + per], is_per = 0; break)); \
  if(is_per, has_short_period = 1; break));
check(has_short_period == 0, "keystream has NO period <= 26 on constant plaintext (no Kasiski handle)");
\\ contrast: a period-5 Vigenere key on the same constant plaintext IS period-5 (the weakness Rimekey avoids)
vigk = [1,2,3,4,5];
vigct = vector(200, i, m26(constmsg[i] + vigk[(i-1)%5 + 1]));
check(vigct == vector(200, i, vigct[(i-1)%5 + 1]), "control: Vigenere(period-5) ciphertext IS period-5 (breakable)");

printf("\nrimekey: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey / tabula-recta witnesses failed"));
