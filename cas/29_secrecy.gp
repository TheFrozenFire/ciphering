\\ CAS witnesses (PARI/GP) — the SECRECY / INFORMATION-THEORY axis: perfect secrecy of the
\\ one-time pad (exactly one key per (m,c)), Shannon's necessary condition |K| >= |M| (a short
\\ key leaves ciphertexts unreachable, breaking secrecy), and the tight OTP bound 26^n = 26^n.
\\ Cross-checks the Rocq model in ciphering/rocq/theory/Secrecy.v:
\\   otp_key_exists / otp_key_unique / otp_perfect_secrecy  (exactly-one-key perfect secrecy),
\\   shannon_short_key_not_secret / caesar_not_perfectly_secret  (short key not surjective),
\\   otp_keyspace_eq_messagespace  (bound is tight).
\\ Extends cas/03_perfect_secrecy.gp with an explicit KEY-COUNT enumeration and the short-key
\\ UNREACHABILITY gap.  Rocq holds for ALL inputs of the modeled object; these witnesses pin the
\\ numeric claims on concrete inputs an independent tool computed.
\\
\\ Ground truth: c_i = (p_i + k_i) mod 26 with L = n (fresh full-length key). See 01_correctness.gp.
\\ PARI vectors are 1-based; the model is 0-based — indices below are 0-based residues.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x)     = ((x % 26) + 26) % 26;
\\ full-length (L = n) one-time-pad encryption: pure componentwise translation, no schedule reuse
otp(p, k)  = vector(#p, i, m26(p[i] + k[i]));
keyfor(p, c) = vector(#p, i, m26(c[i] - p[i]));   \\ the unique key taking p -> c
\\ Caesar: a single shift s applied to ALL positions (L = 1 key over length-n message)
caesar(p, s) = vector(#p, i, m26(p[i] + s));

setrand(29);

\\ ================================================================================================
\\ (a) PERFECT SECRECY: each (m,c) has EXACTLY ONE otp key.  We both (i) verify the closed-form
\\     key K = c - m recovers c, and (ii) at small n ENUMERATE the whole key space and COUNT how
\\     many keys map m -> c, confirming the count is exactly 1 for every (m,c) — hence independent
\\     of m, which is Shannon's Pr[C|M] independence.
uniq_fail = 0;
for(t = 1, 500, \
  n  = 1 + random(24); \
  pp = vector(n, i, random(26)); \
  cc = vector(n, i, random(26)); \
  kk = keyfor(pp, cc); \
  if(otp(pp, kk) != cc, uniq_fail++) \
);
check(uniq_fail == 0,          "(a) closed-form key K=c-m satisfies otp(m,K)=c for every (m,c)");

\\ Exhaustive key-count at n = 2: for several (m,c), count keys k in Z_26^2 with otp(m,k)=c.
count_keys(m, c) = my(cnt = 0); for(j = 1, 676, \
  kk = [(j - 1) \ 26, (j - 1) % 26]; \
  if(otp(m, kk) == c, cnt++)); cnt;
countfail = 0;
for(t = 1, 80, \
  m1 = [random(26), random(26)]; \
  m2 = [random(26), random(26)]; \
  cc = [random(26), random(26)]; \
  n1 = count_keys(m1, cc); \
  n2 = count_keys(m2, cc); \
  if(n1 != 1, countfail++); \
  if(n1 != n2, countfail++) \
);
check(countfail == 0,          "(a) n=2: exactly ONE key per (m,c); count independent of m (secrecy)");

\\ ================================================================================================
\\ (b) SHANNON BOUND, violated by a short key.  A single Caesar shift (L=1) over a length-n message
\\     reaches only 26 of the 26^n ciphertexts from a fixed plaintext.  At n=2 that leaves a GAP:
\\     a ciphertext with distinct coordinates is UNREACHABLE from a constant plaintext, yet
\\     reachable from another plaintext — so the equal-count condition FAILS: not perfectly secret.
\\ Concrete gap (mirrors Rocq caesar_reaches_m2 / caesar_not_reaches_m1):
\\   from m1=[0,0], caesar image is {[s,s]} — never [5,6];  from m2=[0,1], shift 5 gives [5,6].
caes_img_m1 = Set(vector(26, s, caesar([0,0], s-1)));   \\ 26 constant pairs [s,s]
check(!setsearch(caes_img_m1, [5,6]),  "(b) c=[5,6] UNREACHABLE from [0,0] under any single Caesar shift");
check(caesar([0,1], 5) == [5,6],       "(b) c=[5,6] IS reachable from [0,1] (shift 5) — the secrecy gap");
\\ short-key image size 26 << 676 (only 26^1 of 26^2 ciphertexts reached from a fixed plaintext)
check(#caes_img_m1 == 26,              "(b) L=1 key reaches only 26 of 676 ciphertexts (not surjective)");
\\ count-based restatement: from [0,0] zero Caesar keys reach [5,6], from [0,1] at least one does
ck_reach(p, c) = my(cnt = 0); for(s = 0, 25, if(caesar(p, s) == c, cnt++)); cnt;
check(ck_reach([0,0], [5,6]) == 0 && ck_reach([0,1], [5,6]) >= 1,  "(b) key-count 0 from [0,0] but >0 from [0,1] => equal-count broken");

\\ ================================================================================================
\\ (c) THE BOUND IS TIGHT.  Perfect secrecy forces |K| >= |M|; the OTP meets it with EQUALITY:
\\     for length n, keyspace 26^n == messagespace 26^n.  (This is why key >= message length is
\\     unavoidable, and where the short Caesar key above fails: 26^1 < 26^2.)
check(26^2 == 676 && 26^3 == 17576,    "(c) keyspace 26^n == messagespace 26^n (Shannon bound tight)");
\\ n=2 bijection sanity: the 676 keys give 676 DISTINCT ciphertexts covering all of Z_26^2
P2   = [7, 4];                                          \\ "HE"
allc = vector(676, j, otp(P2, [(j - 1) \ 26, (j - 1) % 26]));
space = vector(676, j, [(j - 1) \ 26, (j - 1) % 26]);
check(#Set(allc) == 676 && Set(allc) == Set(space),  "(c) n=2: full-length key map is a BIJECTION onto Z_26^2 (26^2=|M|)");

printf("\nsecrecy: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS secrecy witnesses failed"));
