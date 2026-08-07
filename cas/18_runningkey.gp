\\ CAS witnesses (PARI/GP) — RUNNING KEY + PROGRESSIVE KEY + INTERRUPTED KEY.
\\ Cross-checks the Rocq theorems in ciphering/rocq/RunningKey.v.  All three are Vigenere over the
\\ 26-letter alphabet (senc/sdec at modulus 26) differing ONLY in the key schedule sched : i -> Z:
\\
\\   running key    : sched[i] = keytext[i]                         (fixed, non-periodic "book")
\\   progressive key: sched[i] = (base[i mod L] + (i \ L)*step) % 26 (counter-advanced)
\\   interrupted key: key applied Vigenere-style but the key POSITION resets to 0 after any
\\                    plaintext symbol equal to a trigger letter    (data-triggered reset, stateful)
\\
\\ Ground truth (the object modeled):
\\   c_i = (msg_i + sched_i) % 26      msg_i = (c_i - sched_i) % 26
\\ These mirror RunningKey.runkey_*, progkey_*, intrkey_*.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). Residue sign pinned by m26.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x) = ((x % 26) + 26) % 26;

\\ ---- running key: sched from a keytext (1-based PARI vectors) ----------------------------------
rk_enc(msg, key) = vector(#msg, i, m26(msg[i] + key[i]));
rk_dec(ct,  key) = vector(#ct,  i, m26(ct[i]  - key[i]));

\\ ---- progressive key: base of length L advanced by step each period ---------------------------
\\ 0-based index in the math is (i-1) for PARI's 1-based i.
pk_sched(base, step, n) = my(L = #base); \
  vector(n, i, my(j = i - 1); m26(base[(j % L) + 1] + (j \ L) * step));
pk_enc(msg, base, step) = my(s = pk_sched(base, step, #msg)); vector(#msg, i, m26(msg[i] + s[i]));
pk_dec(ct,  base, step) = my(s = pk_sched(base, step, #ct));  vector(#ct,  i, m26(ct[i]  - s[i]));

\\ ---- interrupted key: key position resets to 0 after a trigger PLAINTEXT symbol ---------------
\\ pos is 0-based; PARI key index is pos+1. next: reset to 0 if m==trig else (pos+1) % L.
ik_enc(msg, key, trig) = my(L = #key, pos = 0, out = vector(#msg)); \
  for(i = 1, #msg, \
    out[i] = m26(msg[i] + key[pos + 1]); \
    if(msg[i] == trig, pos = 0, pos = (pos + 1) % L)); \
  out;
ik_dec(ct, key, trig) = my(L = #key, pos = 0, out = vector(#ct)); \
  for(i = 1, #ct, \
    my(m = m26(ct[i] - key[pos + 1])); \
    out[i] = m; \
    if(m == trig, pos = 0, pos = (pos + 1) % L)); \
  out;

\\ ================================================================================================
\\ (1) RUNNING KEY test vectors (mirror runkey_test_vector / _roundtrip).
\\     ATTACKATDAWN under keytext THEQUICKBROW -> TAXQWSCDERKJ.
RKP = [0,19,19,0,2,10,0,19,3,0,22,13];      \\ ATTACKATDAWN
RKK = [19,7,4,16,20,8,2,10,1,17,14,22];     \\ THEQUICKBROW
RKC = [19,0,23,16,22,18,2,3,4,17,10,9];     \\ TAXQWSCDERKJ
check(rk_enc(RKP, RKK) == RKC, "running: enc(ATTACKATDAWN, THEQUICKBROW) = TAXQWSCDERKJ");
check(rk_dec(RKC, RKK) == RKP, "running: round-trip dec = ATTACKATDAWN");

\\ (1b) running-key ROUND-TRIP over many random (msg, keytext) pairs (mirror runkey_roundtrip).
setrand(1);
rk_rt = 0;
for(t = 1, 600, \
  n = 1 + random(40); \
  msg = vector(n, i, random(26)); \
  key = vector(n, i, random(26)); \
  if(rk_dec(rk_enc(msg, key), key) != msg, rk_rt++) \
);
check(rk_rt == 0, "running: round-trip holds on 600 random (msg, keytext) pairs");

\\ (1c) WEAKNESS witness — the keystream is NATURAL LANGUAGE, not uniform.  A real English keytext's
\\      letter distribution is far from flat; we witness that a sampled "book" (drawn from English
\\      letter frequencies) is statistically distinguishable from uniform, whereas an OTP key is not.
\\      chi-square of English-frequency draws vs uniform is large; the running-key attack exploits it.
\\      (English relative frequencies x1000, A..Z.)
engfreq = [82,15,28,43,127,22,20,61,70,2,8,40,24,67,75,19,1,60,63,91,28,10,24,2,20,1];
\\ build a length-2000 keytext by sampling letters proportional to engfreq
setrand(7);
cum = vector(26); s = 0; for(j = 1, 26, s += engfreq[j]; cum[j] = s); tot = s;
sampeng() = my(r = random(tot)); my(j = 1); while(cum[j] <= r, j++); j - 1;
N = 3000; cnt = vector(26);
for(t = 1, N, my(x = sampeng()); cnt[x + 1]++);
\\ chi-square against uniform expectation N/26
expc = N / 26.0; chi = sum(j = 1, 26, (cnt[j] - expc)^2 / expc);
\\ 25 df: uniform data almost never exceeds ~52 (p=0.001); English text yields a huge statistic.
check(chi > 100, "weakness: English-keytext letter freqs are NON-UNIFORM (chi-square >> uniform)");

\\ ================================================================================================
\\ (2) PROGRESSIVE KEY test vector (mirror progkey_test_vector / _roundtrip).
\\     ATTACK under base AB=[0,1], step 3 -> AUWEIR.
PKP = [0,19,19,0,2,10];                     \\ ATTACK
PKB = [0,1];                                \\ AB
PKC = [0,20,22,4,8,17];                     \\ AUWEIR
check(pk_enc(PKP, PKB, 3) == PKC, "progressive: enc(ATTACK, base AB, step 3) = AUWEIR");
check(pk_dec(PKC, PKB, 3) == PKP, "progressive: round-trip dec = ATTACK");

\\ (2b) step = 0 collapses to plain Vigenere (mirror progkey_step0_is_vigenere).
setrand(2);
pk_v = 0;
for(t = 1, 300, \
  L = 1 + random(6); \
  n = 1 + random(40); \
  base = vector(L, i, random(26)); \
  msg  = vector(n, i, random(26)); \
  vig  = vector(n, i, m26(msg[i] + base[((i - 1) % L) + 1])); \
  if(pk_enc(msg, base, 0) != vig, pk_v++) \
);
check(pk_v == 0, "progressive: step 0 equals periodic Vigenere (300 samples)");

\\ (2c) progressive-key ROUND-TRIP over many random (msg, base, step) (mirror progkey_roundtrip).
setrand(3);
pk_rt = 0;
for(t = 1, 600, \
  L = 1 + random(6); \
  n = 1 + random(40); \
  base = vector(L, i, random(26)); \
  step = random(26); \
  msg  = vector(n, i, random(26)); \
  if(pk_dec(pk_enc(msg, base, step), base, step) != msg, pk_rt++) \
);
check(pk_rt == 0, "progressive: round-trip holds on 600 random (msg, base, step) triples");

\\ ================================================================================================
\\ (3) INTERRUPTED KEY test vector (mirror intrkey_test_vector / _roundtrip).
\\     key KEY=[10,4,24], trigger A=0, plaintext ABACAX=[0,1,0,2,0,23] -> KLEMEH=[10,11,4,12,4,7].
IKK = [10,4,24];                            \\ KEY
IKP = [0,1,0,2,0,23];                       \\ ABACAX
IKC = [10,11,4,12,4,7];                     \\ KLEMEH
check(ik_enc(IKP, IKK, 0) == IKC, "interrupted: enc(ABACAX, key KEY, trig A) = KLEMEH");
check(ik_dec(IKC, IKK, 0) == IKP, "interrupted: round-trip dec = ABACAX");

\\ (3b) interrupted-key ROUND-TRIP over many random (msg, key, trigger) (mirror intrkey_roundtrip).
setrand(4);
ik_rt = 0;
for(t = 1, 600, \
  L = 1 + random(6); \
  n = 1 + random(40); \
  key  = vector(L, i, random(26)); \
  trig = random(26); \
  msg  = vector(n, i, random(26)); \
  if(ik_dec(ik_enc(msg, key, trig), key, trig) != msg, ik_rt++) \
);
check(ik_rt == 0, "interrupted: round-trip holds on 600 random (msg, key, trigger) triples");

\\ (3c) when the trigger never occurs, interrupted key IS periodic Vigenere
\\      (mirror intrkey_no_trigger_advances).  Use trigger = 99 (never a residue 0..25).
setrand(5);
ik_v = 0;
for(t = 1, 300, \
  L = 1 + random(6); \
  n = 1 + random(40); \
  key = vector(L, i, random(26)); \
  msg = vector(n, i, random(26)); \
  vig = vector(n, i, m26(msg[i] + key[((i - 1) % L) + 1])); \
  if(ik_enc(msg, key, 99) != vig, ik_v++) \
);
check(ik_v == 0, "interrupted: no trigger => periodic Vigenere (300 samples)");

printf("\nrunningkey: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS runningkey witnesses failed"));
