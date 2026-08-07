\\ CAS witnesses (PARI/GP) — FRACTIONATED MORSE, a VARIABLE-LENGTH fractionation cipher.
\\ Cross-checks the Rocq model in ciphering/rocq/Morse.v.
\\
\\ Ground truth (the object being modeled), mirroring Morse.v EXACTLY:
\\   Stream alphabet {dot=0, dash=1, x=2}.  Each letter v in 0..25 -> its Morse code (a 1..4 symbol
\\   string over {0,1}); encode_stream concatenates  morse(v) ++ [x]  over all letters (a SEPARATOR
\\   after EVERY letter).  Then the stream is read in GROUPS OF 3: a trigram (a,b,c) -> base-3 value
\\   9a+3b+c in 0..26 (the ciphertext letter).  A partial trailing trigram is dropped (group3), so
\\   the roundtrip is stated MODULO the standard padding: it holds when the stream length is 0 mod 3.
\\
\\ THE STRUCTURAL POINT — unique decodability.  Because the separator x is disjoint from the two
\\ code symbols {dot,dash} and terminates every block, the variable-length code is uniquely
\\ decodable: parse_stream (scan-to-separator, invert the Morse table) recovers the exact letters.
\\ This is Morse.morse_decodable, and it has NO analogue in Bifid's fixed 2-coordinate split.
\\
\\ We check: (1) fixed test vector "SOS"; (2) group3/ungroup3 bijection modulo 3; (3) unique
\\ decodability (parse . encode = id) over random messages; (4) full roundtrip under padding;
\\ (5) the prefix/decodability property has teeth (removing the separator breaks decodability);
\\ (6) it is genuinely variable-length (blocks of differing lengths).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).
\\ NOTE: PARI vectors are 1-based; the model is 0-based.  Model arithmetic stays 0-based; we add 1
\\ only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

DOT = 0; DASH = 1; XSEP = 2;

\\ ---- the Morse code table (A..Z = 0..25), dot=0 dash=1 (mirrors Morse.morse) --------------------
MORSE = [ \
  [0,1],       [1,0,0,0],   [1,0,1,0],   [1,0,0],     [0],         [0,0,1,0], \
  [1,1,0],     [0,0,0,0],   [0,0],       [0,1,1,1],   [1,0,1],     [0,1,0,0], \
  [1,1],       [1,0],       [1,1,1],     [0,1,1,0],   [1,1,0,1],   [0,1,0], \
  [0,0,0],     [1],         [0,0,1],     [0,0,0,1],   [0,1,1],     [1,0,0,1], \
  [1,0,1,1],   [1,1,0,0] ];
morse(v) = MORSE[v + 1];              \\ 0-based letter -> code

\\ ---- invert the table: block -> letter (linear search; mirrors Morse.morse_of) -------------------
morse_of(blk) = my(r = -1); for(v = 0, 25, if(morse(v) == blk, r = v; break)); r;

\\ ---- encode_stream: concat over letters of morse(v) ++ [x] (mirrors Morse.encode_stream) --------
encode_stream(msg) = my(L = List()); \
  for(i = 1, #msg, my(c = morse(msg[i])); for(j = 1, #c, listput(L, c[j])); listput(L, XSEP)); \
  Vec(L);

\\ ---- parse_stream: scan to separator, invert each block (mirrors Morse.parse_stream) ------------
\\ collects code symbols into blk until an x; drops any trailing partial block (no terminal x).
parse_stream(s) = my(out = List(), blk = List()); \
  for(i = 1, #s, \
    if(s[i] == XSEP, listput(out, morse_of(Vec(blk))); blk = List(), \
       listput(blk, s[i]))); \
  Vec(out);

\\ ---- group3 / ungroup3: {0,1,2}-stream <-> trigram-index list, bijection modulo 3 ----------------
tri(a, b, c) = 9*a + 3*b + c;
untri(t) = [t \ 9, (t \ 3) % 3, t % 3];
group3(s) = my(n = #s \ 3, L = List()); \
  for(j = 1, n, listput(L, tri(s[3*j - 2], s[3*j - 1], s[3*j]))); \
  Vec(L);
ungroup3(ts) = my(L = List()); \
  for(j = 1, #ts, my(u = untri(ts[j])); listput(L, u[1]); listput(L, u[2]); listput(L, u[3])); \
  Vec(L);

\\ ---- the cipher (mirrors Morse.fmorse_enc / fmorse_dec) ------------------------------------------
fmorse_enc(msg) = group3(encode_stream(msg));
fmorse_dec(ct)  = parse_stream(ungroup3(ct));

\\ =================================================================================================
\\ (1) THE FIXED TEST VECTOR — message "SOS" = values [18, 14, 18].  Mirrors Rocq
\\     `fmorse_test_vector` (proved by vm_compute; reflexivity).
\\     encode_stream = S..x O..x S..x = [0,0,0,2, 1,1,1,2, 0,0,0,2] (length 12, already 0 mod 3);
\\     group3 -> (0,0,0)=0 (2,1,1)=22 (1,2,0)=15 (0,0,2)=2 -> [0,22,15,2].
MSG = [18, 14, 18];
CT  = [0, 22, 15, 2];
check(encode_stream(MSG) == [0,0,0,2, 1,1,1,2, 0,0,0,2], "SOS encodes to [0,0,0,2,1,1,1,2,0,0,0,2]");
check(fmorse_enc(MSG) == CT,        "test vector: enc(SOS) = [0,22,15,2]  (matches ct_SOS)");
check(fmorse_dec(CT)  == MSG,       "test vector round-trip: dec(enc(SOS)) = SOS");
check(#encode_stream(MSG) % 3 == 0, "SOS stream length (12) is a multiple of 3 — no padding needed");

\\ =================================================================================================
\\ (2) morse_of INVERTS morse on every letter — the table is injective (mirrors Morse.morse_of_morse).
of_fail = 0;
for(v = 0, 25, if(morse_of(morse(v)) != v, of_fail++));
check(of_fail == 0,                 "morse_of(morse(v)) = v for all 26 letters (Morse table injective)");

\\ =================================================================================================
\\ (3) group3 / ungroup3 BIJECTION modulo 3 (mirrors Morse.ungroup_group / untri_tri) — on any
\\     {0,1,2}-stream of length 0 mod 3, ungroup3(group3(s)) = s.
setrand(1);
grp_fail = 0;
for(t = 1, 800, \
  k = random(12); \
  s = vector(3*k, i, random(3)); \
  if(ungroup3(group3(s)) != s, grp_fail++) \
);
check(grp_fail == 0,                "ungroup3(group3(s)) = s on 800 random length-0-mod-3 streams");

\\ =================================================================================================
\\ (4) UNIQUE DECODABILITY (the interesting theorem, Morse.morse_decodable) — parse_stream recovers
\\     the exact message from encode_stream, over many random VARIABLE-LENGTH messages.
setrand(2);
dec_fail = 0;
for(t = 1, 1000, \
  n   = 1 + random(15); \
  msg = vector(n, i, random(26)); \
  if(parse_stream(encode_stream(msg)) != msg, dec_fail++) \
);
check(dec_fail == 0,                "parse_stream(encode_stream(msg)) = msg on 1000 random messages (uniquely decodable)");

\\ =================================================================================================
\\ (5) FULL ROUNDTRIP UNDER PADDING (Morse.fmorse_roundtrip) — for messages whose stream length is
\\     0 mod 3, dec(enc(msg)) = msg.  We PAD by appending letters until the stream length is 0 mod 3
\\     (real Fractionated Morse pads with trailing separators; padding to 0 mod 3 is the stated
\\     hypothesis either way), then check the roundtrip.
setrand(3);
rt_fail = 0; padded = 0;
for(t = 1, 1000, \
  n   = 1 + random(15); \
  msg = vector(n, i, random(26)); \
  while(#encode_stream(msg) % 3 != 0, msg = concat(msg, [4]); padded++); \
  if(fmorse_dec(fmorse_enc(msg)) != msg, rt_fail++) \
);
check(rt_fail == 0,                 "fmorse roundtrip holds on 1000 random messages padded to stream len 0 mod 3");
check(padded > 0,                   "padding was actually exercised (some messages needed it)");

\\ =================================================================================================
\\ (6) THE SEPARATOR HAS TEETH — unique decodability RELIES on the separator.  If we strip the x's,
\\     distinct messages can collapse to the same code stream (Morse WITHOUT separators is NOT
\\     uniquely decodable — the classic ambiguity).  E.g. "EE" (..) vs "I" (..) share the raw
\\     symbol string [0,0]; the separator is what distinguishes them.
raw(msg) = my(L = List()); for(i = 1, #msg, my(c = morse(msg[i])); for(j = 1, #c, listput(L, c[j]))); Vec(L);
check(raw([4, 4]) == raw([8]),      "without separators, EE and I share the raw stream [0,0] (Morse alone is NOT uniquely decodable)");
check(encode_stream([4, 4]) != encode_stream([8]), "WITH separators, EE and I encode differently (the separator restores decodability)");

\\ =================================================================================================
\\ (7) GENUINELY VARIABLE-LENGTH — unlike Bifid's fixed 2 coords per letter, Morse blocks have
\\     lengths 1..4; a message contains blocks of differing lengths (this is what makes the cipher a
\\     variable-length code rather than a fixed-width chunking).
lens = vector(26, i, #morse(i - 1));
check(vecmin(lens) == 1 && vecmax(lens) == 4, "Morse block lengths range 1..4 (variable-length code, unlike Bifid's fixed 2)");
check(#Set(lens) >= 3,              "at least three distinct block lengths occur (E=1, A=2, .., B/C/..=4)");

printf("\nmorse: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS fractionated-morse witnesses failed"));
