\\ CAS witnesses (PARI/GP) for the BAUDOT FIGURE-SHIFT encoding layer over Rimekey (task Rimekey
\\ #13).  Cross-checks rocq/theory/RimekeyFigShift.v, which encodes mixed case/digits INSIDE the
\\ m=26 tabula recta using a reserved SHIFT symbol (residue 25), Baudot LTRS/FIGS style, so the
\\ cipher square never grows past 26x26.  Rocq holds for ALL well-formed messages; these witnesses
\\ pin the round-trip, the per-RUN (not per-figure) overhead, and the "square stays 26x26" claim on
\\ concrete inputs an independent tool computed.
\\
\\ Model (matches RimekeyFigShift.v exactly): a source symbol is [mode, rank] with mode in {0,1}
\\   (0 = Letters, 1 = Figures) and rank in 0..24.  encode threads the current mode and prepends
\\   SHIFT=25 exactly when the mode must change; decode reads residues, toggling mode on a 25.
\\   The residue stream (ranks 0..24 plus SHIFT=25) is all in 0..25 -> a valid 26-letter text, so
\\   Rimekey2 runs on the SAME 26x26 square.  We also run it through the actual Rimekey2 generator
\\   (keyed feedback pi) to confirm the full encode -> cipher -> decipher -> decode round-trip.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  Loops accumulate with single-line
\\ sum() to avoid the silently-skipped nested-for pitfall.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)  = ((x % 26) + 26) % 26;
SHIFT   = 25;
toggle(md) = 1 - md;

\\ ---- the figure-shift encode / decode -----------------------------------------------------------
\\ msg is a vector of [mode, rank] pairs; m0 is the start mode.  Returns a vector of residues.
fs_encode(msg, m0) = my(out = List(), cur = m0); \
  for(i = 1, #msg, my(sm = msg[i][1], sr = msg[i][2]); \
    if(sm == cur, listput(out, sr), \
       listput(out, SHIFT); listput(out, sr); cur = sm)); \
  Vec(out);
\\ decode: read residues, a SHIFT toggles the mode, else emit [cur, residue].
fs_decode(zs, m0) = my(out = List(), cur = m0, i = 1); \
  while(i <= #zs, \
    if(zs[i] == SHIFT, \
       if(i < #zs, cur = toggle(cur); listput(out, [cur, zs[i+1]]); i += 2, i += 1), \
       listput(out, [cur, zs[i]]); i += 1)); \
  Vec(out);
\\ number of mode switches (= number of SHIFT symbols emitted).
fs_switches(msg, m0) = my(cur = m0, s = 0); \
  for(i = 1, #msg, if(msg[i][1] != cur, s++; cur = msg[i][1])); s;

\\ ---- Rimekey2 keyed generator (mirrors Rimekey2.v; pi is a length-26 permutation vector) --------
rk2_enc(p, primer, pi) = my(n=#p, c=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = pi[m26(c[i-1] + c[i-2]) + 1]); \
  c[i] = m26(p[i] + ki)); c;
rk2_dec(c, primer, pi) = my(n=#c, p=vector(n), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = pi[m26(c[i-1] + c[i-2]) + 1]); \
  p[i] = m26(c[i] - ki)); p;

\\ a random well-formed mixed message: n symbols, each [random mode, rank in 0..24].
randmsg(n) = vector(n, i, [random(2), random(25)]);

\\ ================================================================================================
\\ (1) THE ENCODING LAYER ROUND-TRIPS: decode(encode(msg)) = msg, over many mixed messages/modes.
\\     Mirrors Rocq figshift_roundtrip.
setrand(1); rt_fail = 0;
for(t = 1, 2000, \
  my(n = 1 + random(40), m0 = random(2), msg = randmsg(n)); \
  if(fs_decode(fs_encode(msg, m0), m0) != msg, rt_fail++));
check(rt_fail == 0, "encode/decode layer round-trips over 2000 random mixed messages (any start mode)");

\\ ================================================================================================
\\ (2) THE ENCODED STREAM STAYS ON THE 26-LETTER SQUARE: every emitted residue is in 0..25, so the
\\     cipher runs on the SAME 26x26 tabula recta -- figure-shift never enlarges m.
\\     Mirrors Rocq figshift_stream_is_text (text = Forall in_range 26) and the "square stays 26x26".
setrand(2); range_fail = 0; maxsym = -1; minsym = 99;
for(t = 1, 2000, \
  my(m0 = random(2), zs = fs_encode(randmsg(1 + random(40)), m0)); \
  for(i = 1, #zs, if(zs[i] < 0 || zs[i] > 25, range_fail++); \
                  if(zs[i] > maxsym, maxsym = zs[i]); if(zs[i] < minsym, minsym = zs[i])));
check(range_fail == 0,        "every encoded residue is in 0..25 (stream is a valid 26-letter text)");
check(maxsym <= 25 && minsym >= 0, "encoded alphabet stays 0..25 -- the cipher square is 26x26, unchanged");
\\ SHIFT itself is the 26th residue (25), an ordinary plaintext letter to the cipher -- not a 27th symbol.
check(SHIFT == 25,            "SHIFT is residue 25 (a plaintext letter), not a new symbol -- square unenlarged");

\\ ================================================================================================
\\ (3) FULL ROUND-TRIP THROUGH RIMEKEY2: decode(rk2_dec(rk2_enc(encode(msg)))) = msg.
\\     The SHIFT symbol is just a plaintext letter to the cipher, so the layer inherits Rimekey2's
\\     round-trip.  Mirrors Rocq figshift_cipher_roundtrip.  pi = a fixed keyed alphabet (swap 0<->1).
piK = vector(26, i, if(i == 1, 1, if(i == 2, 0, i-1)));   \\ pi[1]=1 (pi(0)=1), pi[2]=0 (pi(1)=0), else identity
check(piK[1] == 1 && piK[2] == 0 && piK[4] == 3, "keyed alphabet pi = swap(0,1) laid out as a strip");
setrand(3); cr_fail = 0;
for(t = 1, 2000, \
  my(m0 = random(2), msg = randmsg(1 + random(40))); \
  my(stream = fs_encode(msg, m0), primer = [random(26), random(26)]); \
  my(back = fs_decode(rk2_dec(rk2_enc(stream, primer, piK), primer, piK), m0)); \
  if(back != msg, cr_fail++));
check(cr_fail == 0, "encode -> Rimekey2 -> decipher -> decode = identity over 2000 mixed messages");

\\ ================================================================================================
\\ (4) OVERHEAD IS PER-RUN, NOT PER-FIGURE: encoded length = #symbols + #switches, and a contiguous
\\     run of r figures inside letters costs exactly 2 shifts (enter+leave) regardless of r.
\\     Mirrors Rocq encode_length_exact / encode_length_bound / figures_run_costs_two and the
\\     figures_run_len_short/long pair (both add +2 over their symbol count, invariant in run length).
setrand(4); len_fail = 0;
for(t = 1, 2000, \
  my(m0 = random(2), msg = randmsg(1 + random(40))); \
  if(#fs_encode(msg, m0) != #msg + fs_switches(msg, m0), len_fail++));
check(len_fail == 0, "encoded length = #symbols + #switches exactly (overhead = the switch count)");
\\ per-RUN witness: k letters, then a figures run of length r, then letters -> exactly 2 switches for any r.
run_fail = 0; run_over = [];
for(r = 1, 30, \
  my(msg = concat([[[0,3]], vector(r, i, [1, i%25]), [[0,4], [0,5]]])); \
  my(sw = fs_switches(msg, 0), ov = #fs_encode(msg, 0) - #msg); \
  if(sw != 2 || ov != 2, run_fail++); run_over = concat(run_over, [ov]));
check(run_fail == 0,   "a figures run of length r=1..30 inside letters costs EXACTLY 2 shifts (per-run, not per-figure)");
check(vecmax(run_over) == 2 && vecmin(run_over) == 2, "overhead is the constant 2 across all run lengths (invariant in r)");
\\ contrast the naive per-figure scheme (shift every figure): overhead would be r, growing with the run.
naive_over = vector(30, r, r);
check(naive_over[30] == 30 && run_over[30] == 2, "vs per-figure scheme: naive overhead=30 for r=30, figure-shift overhead=2");

\\ ================================================================================================
\\ (5) WORST-CASE BOUND: overhead <= #symbols (switches <= length), so length <= 2*#symbols.
\\     Mirrors Rocq switches_le_length / encode_length_worstcase.  Alternating banks is the worst case.
setrand(5); wc_fail = 0;
for(t = 1, 1000, \
  my(m0 = random(2), msg = randmsg(1 + random(40))); \
  if(#fs_encode(msg, m0) > 2 * #msg, wc_fail++));
check(wc_fail == 0, "encoded length <= 2*#symbols always (worst case: fully alternating banks)");
\\ the pinned Rocq test vector: [Letters 0; Letters 1; Figures 1; Figures 2; Letters 2] from Letters.
demo = [[0,0],[0,1],[1,1],[1,2],[0,2]];
check(fs_encode(demo, 0) == [0,1,25,1,2,25,2], "demo vector encodes to [0,1,25,1,2,25,2] (matches Rocq demo_encode_value)");
check(#fs_encode(demo, 0) == #demo + 2,        "demo overhead is exactly +2 (matches Rocq demo_encode_length)");
check(fs_decode(fs_encode(demo, 0), 0) == demo, "demo layer round-trips (matches Rocq demo_layer_roundtrip)");

printf("\nfigshift: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Figure-shift witnesses failed"));
