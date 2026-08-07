\\ CAS witnesses (PARI/GP) — KEYSTREAM axis: the stateful/feedback schedule generalization,
\\ period/linearity theory.  Cross-checks the Rocq theorems in ciphering/rocq/theory/Keystream.v.
\\
\\ What is modeled (mirrors the Rocq definitions exactly):
\\   The generic FEEDBACK cipher over residues mod 26 with a state S:
\\     enc: c_i = (m_i + shift(s_i)) mod 26,   s_{i+1} = next(s_i, m_i)   [feeds plaintext]
\\     dec: m_i = (c_i - shift(s_i)) mod 26,   s_{i+1} = next(s_i, m_i)   [feeds recovered plaintext]
\\   shift depends on STATE ONLY (so dec can recompute it); next advances on the plaintext symbol.
\\   Three instances (Keystream.v: senc_is_feedback_instance / autokey_is_feedback_instance /
\\   gromark_is_feedback_instance):
\\     (a) FIXED schedule (feedforward): S = index i; shift(i) = sched[i]; next(i,_) = i+1.
\\     (b) AUTOKEY (plaintext feedback): S = FIFO of pending shifts; shift = head; next(q,m)=tail(q)++[m].
\\     (c) GROMARK (PRNG register): the schedule is the lagged-Fibonacci running key of the primer.
\\
\\   PERIOD (Keystream.v: periodic_sched_has_period / fixed_sched_kasiski vs
\\   autokey_keystream_not_forced_periodic): a fixed periodic schedule repeats with period L on ANY
\\   plaintext; a feedback (autokey) keystream need not.
\\
\\   LINEARITY (Keystream.v: lfg_raw_linear / gromark_keystream_superposition /
\\   lfg_raw_delta_primer_independent): the Gromark lagged-Fibonacci keystream is a LINEAR function of
\\   the primer — verified by SUPERPOSITION over Z (raw generator) and mod 10 (reduced keystream).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh). Residue sign pinned by m26/m10.
\\ NOTE (footgun): this gp build ends parsing at a bare newline inside a for(...) body, so loop
\\ bodies use trailing "\" continuations and NO nested multi-line my(); loop-local values are plain
\\ globals (as in 13_gromark.gp).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- residues (sign-agnostic least nonneg) -----------------------------------------------------
m10(x) = ((x % 10) + 10) % 10;
m26(x) = ((x % 26) + 26) % 26;

\\ ================================================================================================
\\ (0) THE GENERIC FEEDBACK CIPHER — a state-threading enc/dec parameterized by shift() and next().
\\     shiftf(s): shift from state.  nextf(s,m): next state from state + plaintext symbol.
\\ ------------------------------------------------------------------------------------------------
fenc(shiftf, nextf, s0, msg) = my(s = s0, n = #msg, c = vector(n)); for(i = 1, n, c[i] = m26(msg[i] + shiftf(s)); s = nextf(s, msg[i])); c;
fdec(shiftf, nextf, s0, ct)  = my(s = s0, n = #ct, out = vector(n), mi); for(i = 1, n, mi = m26(ct[i] - shiftf(s)); out[i] = mi; s = nextf(s, mi)); out;

\\ ---- Instance (a): FIXED schedule (feedforward).  State = [i, sched]; shift=sched[i]; next bumps i.
ff_shift(s) = m26(s[2][s[1]]);
ff_next(s, m) = [s[1] + 1, s[2]];
ff_enc(sched, msg) = fenc(ff_shift, ff_next, [1, sched], msg);
ff_dec(sched, ct)  = fdec(ff_shift, ff_next, [1, sched], ct);

\\ ---- Instance (b): AUTOKEY (plaintext feedback).  State = FIFO of pending shift symbols. ---------
ak_shift(q) = if(#q == 0, 0, m26(q[1]));
ak_next(q, m) = if(#q <= 1, [m], concat(vector(#q - 1, i, q[i + 1]), [m]));
ak_enc(key, msg) = fenc(ak_shift, ak_next, key, msg);
ak_dec(key, ct)  = fdec(ak_shift, ak_next, key, ct);

\\ ---- Instance (c): GROMARK — the lagged-Fibonacci running key as a fixed schedule (feedforward). -
gromark_ks(primer, n) = my(L = #primer, sz = max(n, L), k = vector(sz)); for(j = 1, sz, if(j <= L, k[j] = m10(primer[j]), k[j] = m10(k[j - L] + k[j - L + 1]))); vector(n, i, k[i]);
gr_enc(primer, msg) = ff_enc(gromark_ks(primer, #msg), msg);
gr_dec(primer, ct)  = ff_dec(gromark_ks(primer, #ct),  ct);

\\ raw (integer, unreduced) lagged-Fibonacci: same taps, plain integer sum, no mod.
raw_ks(primer, n) = my(L = #primer, sz = max(n, L), k = vector(sz)); for(j = 1, sz, if(j <= L, k[j] = primer[j], k[j] = k[j - L] + k[j - L + 1])); vector(n, i, k[i]);

\\ periodic schedule of length n from a length-L key: sched[i] = key[((i-1) mod L)+1].
per_sched(key, n) = my(L = #key); vector(n, i, key[((i - 1) % L) + 1]);

\\ ================================================================================================
\\ (1) TEST VECTORS — pin the same concrete cases as Keystream.v's vm_compute theorems.
\\ ------------------------------------------------------------------------------------------------
msgATT = [0,19,19,0,2,10,0,19,3,0,22,13];
keyLEM = [11,4,12,14,13];
ctLXF  = [11,23,5,14,15,10,19,12,3,2,6,13];
check(ak_enc(keyLEM, msgATT) == ctLXF,        "autokey test vector: enc(ATTACKATDAWN, LEMON) = LXFOPKTMDCGN");
check(ak_dec(keyLEM, ctLXF)  == msgATT,       "autokey test vector round-trip: dec = ATTACKATDAWN");
check(gromark_ks([3,2,9,4,1], 10)    == [3,2,9,4,1,5,1,3,5,6],       "gromark primer 32941 -> 3294151356");
check(gromark_ks([6,4,3,1,2,5], 13)  == [6,4,3,1,2,5,0,7,4,3,7,5,7], "gromark WRIGHT/643125 -> 6431250743757");

\\ ================================================================================================
\\ (2) FEEDBACK_ROUNDTRIP — all three instances round-trip THROUGH THE GENERIC MODEL.
\\     Loop-local values are plain globals (footgun); one statement per continued line.
\\ ------------------------------------------------------------------------------------------------
setrand(1);
rt_ff = 0; rt_ak = 0; rt_gr = 0;
for(t = 1, 500, \
  n = 1 + random(40); \
  msg = vector(n, i, random(26)); \
  sched = vector(n, i, random(26)); \
  if(ff_dec(sched, ff_enc(sched, msg)) != msg, rt_ff++); \
  Lk = 1 + random(6); key = vector(Lk, i, random(26)); \
  if(ak_dec(key, ak_enc(key, msg)) != msg, rt_ak++); \
  Lp = 2 + random(6); pr = vector(Lp, i, random(10)); \
  if(gr_dec(pr, gr_enc(pr, msg)) != msg, rt_gr++) \
);
check(rt_ff == 0, "feedback_roundtrip instance (a) senc: 500 fixed-schedule round-trips");
check(rt_ak == 0, "feedback_roundtrip instance (b) autokey: 500 FIFO-feedback round-trips");
check(rt_gr == 0, "feedback_roundtrip instance (c) gromark: 500 PRNG-register round-trips");

\\ (2b) Autokey realizes the concatenated keystream key ++ msg (autokey_realizes_concat_keystream).
setrand(2);
concat_fail = 0;
for(t = 1, 300, \
  n = 1 + random(30); Lk = 1 + random(6); \
  msg = vector(n, i, random(26)); key = vector(Lk, i, random(26)); \
  ks = concat(key, msg); \
  spec = vector(n, i, m26(msg[i] + ks[i])); \
  if(ak_enc(key, msg) != spec, concat_fail++) \
);
check(concat_fail == 0, "autokey enc = shift msg by keystream (key ++ msg), 300 cases");

\\ ================================================================================================
\\ (3) PERIOD — a FIXED periodic schedule repeats with period L on ANY plaintext
\\     (periodic_sched_has_period / fixed_sched_kasiski);  a FEEDBACK (autokey) keystream does NOT.
\\ ------------------------------------------------------------------------------------------------
setrand(3);
per_ff_ok = 0; per_ak_nonper = 0; per_trials = 0;
for(t = 1, 300, \
  L = 2 + random(5); \
  n = 3 * L + random(20); \
  key = vector(L, i, random(26)); \
  msg = vector(n, i, random(26)); \
  sched = per_sched(key, n); \
  is_per = 1; \
  for(i = 1, n - L, if(sched[i] != sched[i + L], is_per = 0; break)); \
  if(is_per == 1, per_ff_ok++); \
  aks = concat(key, msg); \
  ak_is_per = 1; \
  for(i = 1, n - L, if(aks[i] != aks[i + L], ak_is_per = 0; break)); \
  per_trials++; \
  if(ak_is_per == 0, per_ak_nonper++) \
);
check(per_ff_ok == 300,       "fixed periodic schedule has period L on all 300 samples (Kasiski)");
check(per_ak_nonper >= 285,   "autokey keystream generally NOT period-L: >=285/300 aperiodic (feedback)");

\\ (3b) Concrete non-periodicity witness (autokey_keystream_not_forced_periodic): with primer [0]
\\      the applied shift at position 2 differs from position 1 (1-based) — not even period 1.
witk = concat([0], [5,7]);
check(witk[2] != witk[1], "concrete: autokey keystream shift differs at adjacent positions (not period 1)");

\\ ================================================================================================
\\ (4) SEED LINEARITY — the Gromark lagged-Fibonacci keystream is a LINEAR function of the primer.
\\     Verify by SUPERPOSITION: rawks(c1 a + c2 b) = c1 rawks(a) + c2 rawks(b) over Z; and the
\\     reduced keystream ks(a+b) = (ks(a)+ks(b)) mod 10 digit-wise.  (lfg_raw_linear /
\\     gromark_keystream_superposition / lfg_raw_delta_primer_independent.)
\\ ------------------------------------------------------------------------------------------------
setrand(4);
lin_raw_fail = 0; lin_mod_fail = 0; delta_fail = 0;
for(t = 1, 400, \
  L = 2 + random(6); \
  n = L + 1 + random(30); \
  a = vector(L, i, random(20) - 10); \
  b = vector(L, i, random(20) - 10); \
  c1 = random(9) - 4; c2 = random(9) - 4; \
  ra = raw_ks(a, n); rb = raw_ks(b, n); \
  lhs = raw_ks(vector(L, i, c1 * a[i] + c2 * b[i]), n); \
  rhs = vector(n, i, c1 * ra[i] + c2 * rb[i]); \
  if(lhs != rhs, lin_raw_fail++); \
  pa = vector(L, i, m10(a[i])); pb = vector(L, i, m10(b[i])); \
  pab = vector(L, i, m10(pa[i] + pb[i])); \
  rpa = raw_ks(pa, n); rpb = raw_ks(pb, n); rpab = raw_ks(pab, n); \
  ksab = vector(n, i, m10(rpab[i])); \
  kssum = vector(n, i, m10(m10(rpa[i]) + m10(rpb[i]))); \
  if(ksab != kssum, lin_mod_fail++); \
  p = vector(L, i, random(10)); d = vector(L, i, random(10)); \
  rpd = raw_ks(vector(L, j, p[j] + d[j]), n); rp = raw_ks(p, n); \
  diff = vector(n, i, rpd[i] - rp[i]); \
  if(diff != raw_ks(d, n), delta_fail++) \
);
check(lin_raw_fail == 0, "raw keystream is Z-linear in primer: rawks(c1 a + c2 b) = c1 rawks(a) + c2 rawks(b)");
check(lin_mod_fail == 0, "reduced keystream superposition: ks(a+b) = (ks(a) + ks(b)) mod 10 digit-wise");
check(delta_fail == 0,   "seed-recovery handle: rawks(p+d) - rawks(p) = rawks(d), independent of base p");

\\ (4b) Concrete superposition witness matching Rocq gromark_superposition_concrete (index 6, 1-based).
e0 = [1,0,0,0,0]; e1 = [0,1,0,0,0];
lhs6 = m10(raw_ks([1,1,0,0,0], 10)[6]);
rhs6 = m10(m10(raw_ks(e0, 10)[6]) + m10(raw_ks(e1, 10)[6]));
check(lhs6 == rhs6, "concrete superposition: ks(e0+e1)[6] = (ks(e0)[6] + ks(e1)[6]) mod 10");

printf("\nkeystream: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS keystream witnesses failed"));
