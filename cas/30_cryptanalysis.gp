\\ CAS witnesses (PARI/GP) — CRYPTANALYSIS: the classical breaks as negative properties.
\\ Cross-checks ciphering/rocq/theory/Cryptanalysis.v.
\\
\\ Three independent computations, each pinning a classical weakness the theory states as a
\\ theorem a novel scheme must LACK:
\\   (a) AFFINE known-plaintext recovery — two known pairs recover (a,b); matches
\\       Rocq affine_key_determined / affine_recover_a.
\\   (b) INDEX OF COINCIDENCE / Kasiski period — the IC of every-L-th column of a period-L
\\       Vigenere ciphertext is monoalphabetic-high (~0.066) while the IC of the whole is
\\       flat-random-low (~0.038), so scanning candidate periods REVEALS L.  (Frequency leaks
\\       through the polyalphabetic cipher per key position — the polyalphabetic form of the
\\       substitution weakness, Rocq subst_histogram_multiset_preserved applied per column.)
\\   (c) TRANSPOSITION preserves the letter histogram EXACTLY — matches Rocq
\\       transposition_multiset_preserved / transposition_frequency_leaked.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). Residue sign pinned via m26.
\\ Multi-line for(...) loops use trailing '\' continuations (this gp build ends input on a bare
\\ newline inside a loop).  Long string literals stay on ONE physical line ('\' does NOT continue
\\ inside a string).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)      = ((x % 26) + 26) % 26;                 \\ least nonneg residue, sign-agnostic
txt2vec(s)  = my(v = Vecsmall(s)); vector(#v, i, v[i] - 65);   \\ 'A'=65 -> 0

\\ ================================================================================================
\\ (a) AFFINE KNOWN-PLAINTEXT RECOVERY.
\\     Model: c = (a*p + b) mod 26, a a unit of Z/26.  Given TWO pairs (p1,c1),(p2,c2) with
\\     p1 != p2 and gcd(p1-p2, 26) = 1, recover (a,b):
\\         a = (c1 - c2) * (p1 - p2)^{-1}   (mod 26)
\\         b = (c1 - a*p1)                  (mod 26)
\\     and confirm it matches the TRUE key.  Sweep all keys x all invertible-difference pairs.
aenc(p, a, b) = m26(a * p + b);

units = select(a -> gcd(a, 26) == 1, [1..25]);

rec_fail = 0; trials = 0;
for(ai = 1, #units, \
  for(b = 0, 25, \
    for(p1 = 0, 25, \
      for(p2 = 0, 25, \
        if(gcd(m26(p1 - p2), 26) == 1, \
          trials++; \
          my(a = units[ai], c1 = aenc(p1, a, b), c2 = aenc(p2, a, b)); \
          my(dinv = lift(Mod(p1 - p2, 26)^-1)); \
          my(arec = m26((c1 - c2) * dinv), brec = m26(c1 - m26((c1 - c2) * dinv) * p1)); \
          if(arec != a || brec != b, rec_fail++) \
        ) \
      ) \
    ) \
  ) \
);
check(trials > 0,     "affine KPA: found invertible-difference pair choices to test");
check(rec_fail == 0,  "affine KPA: (a,b) recovered from 2 known pairs matches the true key (all trials)");

\\ Pin the exact Rocq instance: true key a=5,b=8; pairs p1=7 (H), p2=4 (E); 3^-1 = 9 (mod 26).
c1 = aenc(7, 5, 8); c2 = aenc(4, 5, 8);
check(m26((7 - 4) * 9) == 1,             "affine KPA: 3 * 9 = 1 (mod 26)  [Rocq inv3_mod26]");
check(m26((c1 - c2) * 9) == 5,           "affine KPA: recovered a = 5     [Rocq affine_kpa_instance]");
check(m26(c1 - 5 * 7) == 8,              "affine KPA: recovered b = 8     [Rocq affine_kpa_instance]");

\\ Contrast: a NON-invertible plaintext difference leaves a ambiguous — two DISTINCT keys
\\ reproduce the SAME two pairs, so such pairs do NOT pin the key.  Take p1=0, p2=13 (difference
\\ 13, gcd(13,26)=13, non-invertible): every pair of distinct units a1,a2 (both odd) has
\\ 13*a1 = 13*a2 (mod 26), so with a common b they yield identical (c1,c2).  (Why the attacker
\\ needs an invertible difference; the invertibility hypothesis is load-bearing.)
amb = 0;
for(a1 = 1, 25, \
  for(a2 = 1, 25, \
    if(a1 != a2 && gcd(a1, 26) == 1 && gcd(a2, 26) == 1, \
      if(aenc(0, a1, 0) == aenc(0, a2, 0) && aenc(13, a1, 0) == aenc(13, a2, 0), amb++) \
    ) \
  ) \
);
check(amb > 0, "affine KPA: a NON-invertible plaintext difference (13) fails to pin a (distinct keys, same pairs)");

\\ ================================================================================================
\\ (b) INDEX OF COINCIDENCE / KASISKI PERIOD DETECTION.
\\     IC(text) = sum_c n_c*(n_c-1) / (N*(N-1)) — the probability two random letters match.
\\     English monoalphabetic text (and any substitution of it) has IC ~ 0.066; uniform-random
\\     text has IC ~ 1/26 ~ 0.0385.  A period-L Vigenere spreads the profile across L alphabets,
\\     flattening the WHOLE-text IC toward random; but each every-L-th COLUMN is a single Caesar
\\     shift of the plaintext, hence monoalphabetic, hence IC ~ 0.066.  Scanning candidate periods
\\     and finding the one whose columns spike is the Friedman/Kasiski period test.
ic(v) = my(N = #v, cnt = vector(26, i, 0)); if(N < 2, return(0.0)); for(i = 1, N, cnt[v[i] + 1]++); sum(c = 1, 26, cnt[c] * (cnt[c] - 1)) / (N * (N - 1));

\\ A natural-ish English plaintext (letters only, uppercase) with realistic frequencies. One line.
pt = txt2vec("THEQUICKBROWNFOXJUMPSOVERTHELAZYDOGWHILETHESUNWASSHININGBRIGHTLYOVERTHEQUIETLITTLEVILLAGENEARTHERIVERWHERECHILDRENWEREPLAYINGANDLAUGHINGTOGETHERINTHEWARMSUMMERAFTERNOONBENEATHTHECLEARBLUESKYFULLOFPROMISEANDHOPEFORALLTHEPEOPLE");
N = #pt;
check(N > 200, "IC: plaintext long enough for a stable index of coincidence");

\\ Encrypt with a period-L Vigenere (repeating key). Column t = positions t, t+L, t+2L, ...
key = txt2vec("LEMON");   \\ period L = 5
L = #key;
ct = vector(N, i, m26(pt[i] + key[((i - 1) % L) + 1]));

\\ Whole-ciphertext IC: flattened toward random by the polyalphabetic mixing.
ic_all = ic(ct);
check(ic_all < 0.050, "IC: whole period-5 Vigenere ciphertext has LOW (near-random) IC");

\\ Column IC averaged over the L columns, for a CANDIDATE period cand.
col_ic(cand) = my(tot = 0.0); for(t = 0, cand - 1, my(col = vector((N - t + cand - 1) \ cand, r, ct[t + (r - 1) * cand + 1])); tot += ic(col)); tot / cand;

\\ At the TRUE period the columns are monoalphabetic -> high IC; at a wrong period they stay flat.
ic_true = col_ic(L);
check(ic_true > 0.055, "IC: at the TRUE period 5 the columns have HIGH (monoalphabetic) IC");

\\ Scan candidate periods 1..12; the argmax of average column IC must be a multiple of the true
\\ period (the Friedman test's read-out).
best = 1; bestic = col_ic(1);
for(cand = 2, 12, my(v = col_ic(cand)); if(v > bestic, bestic = v; best = cand));
check(best % L == 0, "IC/Kasiski: argmax-IC candidate period is a multiple of the true period 5 (period revealed)");
\\ Every non-multiple candidate stays clearly below the true-period spike (separation is real).
sep_ok = 1;
for(cand = 1, 12, if(cand % L != 0, if(col_ic(cand) >= ic_true - 0.005, sep_ok = 0)));
check(sep_ok == 1, "IC/Kasiski: every NON-multiple candidate period has strictly lower column IC");

\\ ================================================================================================
\\ (c) TRANSPOSITION PRESERVES THE LETTER HISTOGRAM EXACTLY.
\\     A pure position permutation reorders letters without changing their values, so the 26-bin
\\     frequency histogram is IDENTICAL before and after — a frequency count is blind to it.
\\     Matches Rocq transposition_multiset_preserved / transposition_frequency_leaked.
hist(v) = my(h = vector(26, i, 0)); for(i = 1, #v, h[v[i] + 1]++); h;

\\ Complete columnar transposition, ZEBRAS read order, on the WEAREDISCOVEREDFLEEATONC vector
\\ (the same case as cas/07_columnar.gp / Rocq columnar_test_vector).
msg = [22,4,0,17,4,3,8,18,2,14,21,4,17,4,3,5,11,4,4,0,19,14,13,2];
W = 6; rows = 4;
zkey = [4,2,1,3,5,0];   \\ physical-column read order
\\ output position t*rows + r  <- plaintext at  zkey[t] + r*W
ctcol = vector(W * rows);
for(t = 0, W - 1, \
  for(r = 0, rows - 1, \
    ctcol[t * rows + r + 1] = msg[zkey[t + 1] + r * W + 1]));
check(vecsort(ctcol) == vecsort(msg),   "transposition: ciphertext is a permutation of the plaintext (sorted forms equal)");
check(hist(ctcol) == hist(msg),         "transposition: 26-bin letter histogram is IDENTICAL before and after");
\\ And every individual letter count is unchanged (the per-letter frequency-leak statement).
lc_fail = 0;
for(c = 0, 25, if(hist(ctcol)[c + 1] != hist(msg)[c + 1], lc_fail++));
check(lc_fail == 0,                     "transposition: every letter's frequency count is preserved (full distribution leaks)");
\\ Contrast: the Vigenere SUBSTITUTION above did NOT preserve the histogram; the substitution
\\ disturbs the profile while pure transposition never does.
check(hist(ct) != hist(pt),             "contrast: the substitution step DID change the histogram (transposition alone cannot)");

printf("\ncryptanalysis: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS cryptanalysis witnesses failed"));
