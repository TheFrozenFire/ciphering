\\ CAS witness (PARI/GP) for Rimekey INDEX OF COINCIDENCE + AUTOCORRELATION (task #38 / Rimekey #5,
\\ part 2). Statistical validation battery, empirical. Backs THEORY.md §§9-11 aperiodicity/flatness
\\ claims with the two classic ciphertext-only diagnostics an analyst runs first:
\\   * Index of Coincidence (IoC): probability two random letters of the text match. Uniform/random
\\     text has IoC ~= 1/26 = 0.0385; English ~0.066; a Vigenere ciphertext sits ABOVE random and,
\\     read at the key period, spikes back toward the plaintext's IoC (Friedman's key-length test).
\\   * Low-lag autocorrelation: fraction of positions with c_i == c_{i+lag}. A random stream sits at
\\     ~1/26 for every lag; a period-L Vigenere shows a SPIKE at lag = L (and multiples).
\\ We confirm Rimekey (v1 / Rimekey2 / bigram) has near-random IoC (~0.038) and NO low-lag
\\ autocorrelation spike, and contrast a period-L Vigenere control that shows both signatures.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- English-skewed plaintext (same table as 34), so the controls have a realistic starting IoC --
efreq = [82,15,28,43,127,22,20,61,70,2,8,40,24,67,75,19,1,60,63,91,28,10,24,2,20,1];
etot  = sum(i = 1, 26, efreq[i]);
ecum  = vector(26); ecum[1] = efreq[1]; for(i = 2, 26, ecum[i] = ecum[i-1] + efreq[i]);
drawltr(r) = my(k = 1); while(k < 26 && r >= ecum[k], k++); k - 1;
engmsg(n) = vector(n, i, drawltr(random(etot)));

\\ ---- IoC over the whole text: sum n_b(n_b-1) / (N(N-1)) ------------------------------------------
ioc(c) = my(h = vector(26), n = #c); for(i = 1, n, h[c[i]+1]++); \
  sum(b = 1, 26, h[b]*(h[b]-1)) / (n*(n - 1.0));
\\ ---- autocorrelation at a given lag: fraction of i with c_i == c_{i+lag} -------------------------
autocorr(c, lag) = my(n = #c); sum(i = 1, n - lag, c[i] == c[i+lag]) / (n - lag + 0.0);
\\ ---- peak low-lag autocorrelation over lags 1..maxlag (the analyst's period-hunting scan) --------
peakauto(c, maxlag) = my(best = 0.0); for(L = 1, maxlag, my(a = autocorr(c, L)); if(a > best, best = a)); best;

\\ ---- ciphers ------------------------------------------------------------------------------------
rk_enc(p, primer) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = m26(c[i-1] + c[i-2])); \
  c[i] = m26(p[i] + ki)); c;
rk2_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + c[i-2]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
rkb_enc(p, primer, piv) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = piv[m26(c[i-1] + piv[m26(c[i-2])+1]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
vig_enc(p, key) = my(L = #key); vector(#p, i, m26(p[i] + key[(i-1)%L + 1]));   \\ periodic control
randperm() = my(v=vector(26, i, i-1)); forstep(i=26, 2, -1, my(j=1+random(i), t=v[i]); v[i]=v[j]; v[j]=t); v;

RANDOM_IOC = 1/26.0;   \\ 0.03846...
LEN = 4000; TRIALS = 20; MAXLAG = 30;

\\ ================================================================================================
\\ (0) BASELINE: English-skewed plaintext has an ELEVATED IoC (well above random 0.0385). This is the
\\     signal the analyst exploits; the ciphers must erase it.
setrand(1);
ioc_pt = sum(t = 1, TRIALS, ioc(engmsg(LEN))) / TRIALS;
printf("     [baseline] mean IoC of English-skewed PLAINTEXT = %.4f   (random = %.4f)\n", ioc_pt, RANDOM_IOC);
check(ioc_pt > 0.055, "English-skewed plaintext has elevated IoC > 0.055 (the Friedman signal)");

\\ ================================================================================================
\\ (1) VIGENERE CONTROL: a period-L key lowers the flat-text IoC toward random but leaves a
\\     Kasiski/autocorrelation handle -- autocorrelation SPIKES at lag = L. We use period 7 and check
\\     the lag-7 autocorrelation is far above random while off-period lags are not.
setrand(2); PER = 7; vig_spike = 0.0; vig_off = 0.0;
for(t = 1, TRIALS, \
  my(key = vector(PER, i, random(26)), ct = vig_enc(engmsg(LEN), key)); \
  vig_spike += autocorr(ct, PER); \
  vig_off   += autocorr(ct, PER - 1)); \
vig_spike /= TRIALS; vig_off /= TRIALS;
printf("     [control ] Vigenere(period %d): autocorr at lag %d = %.4f   at lag %d = %.4f   (random = %.4f)\n", PER, PER, vig_spike, PER-1, vig_off, RANDOM_IOC);
check(vig_spike > 0.055, "Vigenere control SPIKES at lag = key period (autocorr > 0.055; Kasiski handle)");
check(vig_off  < 0.050, "Vigenere off-period lag stays near random (the spike localizes the period)");

\\ ================================================================================================
\\ (2) RIMEKEY IoC is near-random (~0.0385) for all three variants -- no Friedman signal survives.
\\     Assert each mean IoC lands in [0.036, 0.041] (a tight band straddling 1/26).
setrand(3); ioc_v1  = sum(t = 1, TRIALS, ioc(rk_enc(engmsg(LEN), [random(26), random(26)]))) / TRIALS;
setrand(4); ioc_rk2 = sum(t = 1, TRIALS, ioc(rk2_enc(engmsg(LEN), [random(26), random(26)], randperm()))) / TRIALS;
setrand(5); ioc_big = sum(t = 1, TRIALS, ioc(rkb_enc(engmsg(LEN), [random(26), random(26)], randperm()))) / TRIALS;
printf("     [rimekey ] mean IoC  v1 = %.4f   Rimekey2 = %.4f   bigram = %.4f   (target ~ %.4f)\n", ioc_v1, ioc_rk2, ioc_big, RANDOM_IOC);
check(ioc_v1  > 0.036 && ioc_v1  < 0.041, "Rimekey v1 IoC in [0.036, 0.041] (near-random, no Friedman signal)");
check(ioc_rk2 > 0.036 && ioc_rk2 < 0.041, "Rimekey2 IoC in [0.036, 0.041] (near-random)");
check(ioc_big > 0.036 && ioc_big < 0.041, "bigram IoC in [0.036, 0.041] (near-random)");

\\ ================================================================================================
\\ (3) RIMEKEY has NO low-lag autocorrelation spike: the PEAK autocorrelation over lags 1..30 stays
\\     near random for every variant (an analyst scanning for a period finds nothing to lock onto),
\\     whereas the Vigenere control's peak is the lag-7 spike from check (1).
setrand(6); pk_v1  = sum(t = 1, TRIALS, peakauto(rk_enc(engmsg(LEN), [random(26), random(26)]), MAXLAG)) / TRIALS;
setrand(7); pk_rk2 = sum(t = 1, TRIALS, peakauto(rk2_enc(engmsg(LEN), [random(26), random(26)], randperm()), MAXLAG)) / TRIALS;
setrand(8); pk_big = sum(t = 1, TRIALS, peakauto(rkb_enc(engmsg(LEN), [random(26), random(26)], randperm()), MAXLAG)) / TRIALS;
setrand(9); pk_vig = sum(t = 1, TRIALS, peakauto(vig_enc(engmsg(LEN), vector(PER, i, random(26))), MAXLAG)) / TRIALS;
printf("     [peak-autocorr over lags 1..%d]  v1 = %.4f  Rimekey2 = %.4f  bigram = %.4f   VS Vigenere = %.4f\n", MAXLAG, pk_v1, pk_rk2, pk_big, pk_vig);
check(pk_v1  < 0.050 && pk_rk2 < 0.050 && pk_big < 0.050, \
  "Rimekey peak low-lag autocorrelation stays near random (< 0.050 -- no period to lock onto)");
check(pk_vig > pk_v1 && pk_vig > pk_rk2 && pk_vig > pk_big, \
  "Vigenere's peak autocorrelation (its period spike) exceeds every Rimekey variant's");

printf("\nrimekey ioc: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey IoC / autocorrelation witnesses failed"));
