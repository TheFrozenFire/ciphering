\\ CAS witness (PARI/GP) for Rimekey CIPHERTEXT FREQUENCY FLATNESS (task #38 / Rimekey #5, part 1).
\\ Statistical validation battery, empirical. THEORY.md §§9-11 claim the streaming Rimekey variants
\\ destroy the plaintext's skewed letter histogram; a monoalphabetic substitution does NOT. We back
\\ that with a chi-square goodness-of-fit statistic of the ciphertext letter distribution vs uniform,
\\ over many random keys/messages, for v1 / Rimekey2 / bigram, against a substitution control.
\\
\\ Plaintext is drawn from an English-like letter distribution (not uniform) so "flattening" is
\\ MEANINGFUL: the plaintext itself is far from uniform (chi >> uniform), and the streaming ciphers
\\ pull it back to near-uniform while the substitution cipher merely permutes the histogram (chi is
\\ preserved -- the classic monoalphabetic weakness).
\\
\\ Models (all mod 26): v1  c_i=(p_i+k_i)%26, k_i=(c_{i-1}+c_{i-2})%26; Rimekey2 routes the feedback
\\ sum through a secret keyed alphabet pi; bigram uses tbl(c_{i-1},c_{i-2})=pi((x+pi(y))%26).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- English-like letter frequencies (per-mille-ish, A..Z), and a skewed-letter sampler ----------
efreq = [82,15,28,43,127,22,20,61,70,2,8,40,24,67,75,19,1,60,63,91,28,10,24,2,20,1];
etot  = sum(i = 1, 26, efreq[i]);
ecum  = vector(26); ecum[1] = efreq[1]; for(i = 2, 26, ecum[i] = ecum[i-1] + efreq[i]);
drawltr(r) = my(k = 1); while(k < 26 && r >= ecum[k], k++); k - 1;    \\ r in [0, etot)
engmsg(n) = vector(n, i, drawltr(random(etot)));                       \\ English-skewed plaintext

\\ ---- chi-square goodness-of-fit of a ciphertext's 26-bin histogram vs the uniform expectation -----
\\ chi = sum (obs - E)^2 / E, E = len/26. Near 0 for a flat (random) histogram; large for a skewed one.
chisq(c) = my(h = vector(26), n = #c); for(i = 1, n, h[c[i]+1]++); \
  my(ex = n/26.0); sum(b = 1, 26, (h[b] - ex)^2 / ex);

\\ ---- the three streaming ciphers + a monoalphabetic-substitution control -------------------------
rk_enc(p, primer) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = m26(c[i-1] + c[i-2])); \
  c[i] = m26(p[i] + ki)); c;
rk2_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + c[i-2]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
rkb_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + piv[m26(c[i-2])+1]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
sub_enc(p, piv) = vector(#p, i, piv[p[i] + 1]);        \\ monoalphabetic substitution (control)

randperm() = my(v=vector(26, i, i-1)); forstep(i=26, 2, -1, my(j=1+random(i), t=v[i]); v[i]=v[j]; v[j]=t); v;

\\ ================================================================================================
\\ (0) BASELINE: the English-skewed plaintext itself is FAR from uniform (large chi). Establishes the
\\     yardstick the ciphers must flatten. Length 2000, averaged over 30 messages.
setrand(1); LEN = 2000; TRIALS = 30;
chi_pt = sum(t = 1, TRIALS, chisq(engmsg(LEN))) / TRIALS;
printf("     [baseline] mean chi-square of English-skewed PLAINTEXT (len %d) = %.1f\n", LEN, chi_pt);
check(chi_pt > 300, "English-skewed plaintext is strongly non-uniform (mean chi > 300; df=25 crit~=38)");

\\ ================================================================================================
\\ (1) MONOALPHABETIC CONTROL: substitution only PERMUTES the histogram, so chi-square is unchanged
\\     -- it stays as large as the plaintext's. This is the skewed histogram an attacker reads off.
setrand(2);
chi_sub = sum(t = 1, TRIALS, chisq(sub_enc(engmsg(LEN), randperm()))) / TRIALS;
printf("     [control ] mean chi-square of SUBSTITUTION ciphertext         = %.1f\n", chi_sub);
check(chi_sub > 300, "substitution ciphertext keeps the skewed histogram (chi ~ plaintext's; breakable by frequency)");

\\ ================================================================================================
\\ (2) STREAMING FLATTENING: v1 / Rimekey2 / bigram each pull the histogram to NEAR-UNIFORM. For a
\\     truly flat 26-bin histogram the chi-square statistic has ~df=25, so E[chi]~=25 and the 99%
\\     critical value is ~44. We assert each variant's mean chi is < 60 (order-of-magnitude flatter
\\     than the >300 skewed control) -- and print all three next to the control.
setrand(3);
chi_v1  = sum(t = 1, TRIALS, chisq(rk_enc(engmsg(LEN), [random(26), random(26)]))) / TRIALS;
setrand(4);
chi_rk2 = sum(t = 1, TRIALS, chisq(rk2_enc(engmsg(LEN), [random(26), random(26)], randperm()))) / TRIALS;
setrand(5);
chi_big = sum(t = 1, TRIALS, chisq(rkb_enc(engmsg(LEN), [random(26), random(26)], randperm()))) / TRIALS;
printf("     [stream  ] mean chi-square  v1 = %.1f   Rimekey2 = %.1f   bigram = %.1f   (uniform E[chi]~25, 99%% crit~44)\n", chi_v1, chi_rk2, chi_big);
check(chi_v1  < 60, "Rimekey v1 ciphertext is near-uniform (mean chi < 60, an order below the skewed control)");
check(chi_rk2 < 60, "Rimekey2 ciphertext is near-uniform (mean chi < 60)");
check(chi_big < 60, "bigram ciphertext is near-uniform (mean chi < 60)");

\\ ================================================================================================
\\ (3) THE ORDERING, asserted numerically: substitution chi is >5x each streaming chi. The streaming
\\     feedback flattens frequency; the monoalphabetic map does not.
check(chi_sub > 5*chi_v1 && chi_sub > 5*chi_rk2 && chi_sub > 5*chi_big, \
  "substitution chi exceeds 5x every streaming chi (feedback flattens frequency; substitution does not)");

printf("\nrimekey flatness: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey ciphertext-flatness witnesses failed"));
