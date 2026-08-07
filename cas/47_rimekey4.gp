\\ CAS witness (PARI/GP) for Rimekey4 -- a SELF-MODIFYING keyed alphabet (Rimekey #10).
\\ Cross-confirms rocq/theory/Rimekey4.v. The keyed alphabet is now STATE, evolved each step by
\\ an update rule keyed on the (ciphertext-derived) feedback value, so the substitution differs
\\ per position and cribs stop pooling. Model matches the Rocq file exactly:
\\   s_i = primer_i for i<2, else (c_{i-1}+c_{i-2}) mod 26;
\\   k_i = primer_i for i<2, else alph[s_i];      c_i = (p_i + k_i) mod 26;
\\   alph := (i<2 ? alph : update(s_i, alph)).
\\ TWO update families:
\\   (a) additive  : alph[j] := (alph[j] + s) mod 26   (slide the whole strip by the feedback);
\\   (b) nonlinear : swap alph entries at index (s mod 26) and ((s+1) mod 26)  (a transposition).
\\ NB the Rocq additive advance shifts by the SAME value it keys the schedule on (the feedback s,
\\ which past the primer equals the read-off argument); we mirror that: adv keyed on s.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

id_alph = vector(26, i, i-1);                              \\ 1-indexed: alph[s+1] = value for s
lookup(alph, s) = alph[m26(s) + 1];
adv_add(s, alph)  = vector(26, i, m26(alph[i] + s));
adv_swap(s, alph) = my(a=alph, i=m26(s)+1, j=m26(s+1)+1, t); t=a[i]; a[i]=a[j]; a[j]=t; a;

\\ generic self-modifying enc/dec; upd is the string "add" or "swap"
upd(mode, s, alph) = if(mode=="add", adv_add(s, alph), adv_swap(s, alph));
rk4_enc(mode, p, primer) = my(n=#p, c=vector(n), alph=id_alph, s, k); for(i=1, n, \
  if(i<=2, s=primer[i]; k=primer[i], s=m26(c[i-1]+c[i-2]); k=lookup(alph,s)); \
  c[i]=m26(p[i]+k); \
  if(i>2, alph=upd(mode, s, alph))); c;
rk4_dec(mode, c, primer) = my(n=#c, p=vector(n), alph=id_alph, s, k); for(i=1, n, \
  if(i<=2, s=primer[i]; k=primer[i], s=m26(c[i-1]+c[i-2]); k=lookup(alph,s)); \
  p[i]=m26(c[i]-k); \
  if(i>2, alph=upd(mode, s, alph))); p;

\\ ================================================================================================
\\ (1) ROUND-TRIP over random primers + messages, BOTH families.
setrand(1); rt_add = 0; rt_sw = 0;
for(t = 1, 500, \
  n = 3 + random(40); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  if(rk4_dec("add",  rk4_enc("add",  msg, pr), pr) != msg, rt_add++); \
  if(rk4_dec("swap", rk4_enc("swap", msg, pr), pr) != msg, rt_sw++));
check(rt_add == 0, "additive family: round-trip over 500 random (primer, message) pairs");
check(rt_sw  == 0, "nonlinear (swap) family: round-trip over 500 random (primer, message) pairs");

\\ ================================================================================================
\\ (2) CROSSWALK with the Rocq vm_compute test vectors (primer DO=[3,14], msg HELLO).
primer_DO = [3, 14];
msg_HELLO = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3];
ct_add  = rk4_enc("add",  msg_HELLO, primer_DO);
ct_swap = rk4_enc("swap", msg_HELLO, primer_DO);
check(ct_add  == [10,18,13,18,0,0,18,13,12,3],   "additive  ct matches Rocq rk4_add_test_vector_ct");
check(ct_swap == [10,18,13,16,16,1,5,24,15,16],  "nonlinear ct matches Rocq rk4_swap_test_vector_ct");
check(rk4_dec("add",  ct_add,  primer_DO) == msg_HELLO, "additive  test-vector round-trip");
check(rk4_dec("swap", ct_swap, primer_DO) == msg_HELLO, "nonlinear test-vector round-trip");

\\ ================================================================================================
\\ (3) SUBSTITUTION VARIETY -- the crib-pooling break, MEASURED.
\\ For a FIXED-alphabet cipher (Rimekey2), the effective shift k_i is a function of s_i alone, so at
\\ most 26 distinct (s -> k) associations exist and every position with the same s uses the same k.
\\ Here we count, over a long message, how many DISTINCT effective substitutions occur AT A FIXED
\\ feedback value -- for a fixed alphabet this is exactly 1; self-modifying should be many.
\\ effshift[i] = (c_i - p_i) mod 26 = k_i.  feedback[i] = s_i.
setrand(7);
count_variety(mode, n) = my(msg=vector(n,i,random(26)), pr=[random(26),random(26)], c=rk4_enc(mode,msg,pr), maxv=0, seen); for(sval=0, 25, seen=Set([]); for(i=3, n, if(m26(c[i-1]+c[i-2])==sval, seen=setunion(seen, Set([m26(c[i]-msg[i])])))); if(#seen > maxv, maxv=#seen)); maxv;
va = count_variety("add", 400);
vs = count_variety("swap", 400);
printf("     [variety] additive : max distinct shifts at a single feedback value = %d (fixed=1)\n", va);
printf("     [variety] nonlinear: max distinct shifts at a single feedback value = %d (fixed=1)\n", vs);
check(va > 1, "additive: >1 distinct substitution at some fixed feedback value (cribs do not pool)");
check(vs > 1, "nonlinear: >1 distinct substitution at some fixed feedback value (cribs do not pool)");

\\ Concrete pin matching Rocq rk4_add_shifts_differ_at_equal_feedback: positions 3,4 (0-based) of
\\ the HELLO additive run share feedback s=5 but use different shifts (7 vs 12). 1-based i=4,5.
s3 = m26(ct_add[3] + ct_add[2]); s4 = m26(ct_add[4] + ct_add[3]);   \\ feedback at 1-based pos 4,5
k3 = m26(ct_add[4] - msg_HELLO[4]); k4 = m26(ct_add[5] - msg_HELLO[5]);
check(s3 == s4 && k3 != k4, "HELLO crosswalk: equal feedback (s=5) yields differing shifts (7 vs 12)");

\\ ================================================================================================
\\ (4) ERROR WINDOW -- does a single ciphertext error resync (v1/v2) or propagate (state cost)?
\\ Inject a 1-symbol error at position j (0-based) and count how many decrypted positions PAST the
\\ lag-2 window [j..j+2] are still corrupted. v1/v2 -> 0 (resync); Rimekey4 -> many (unbounded).
setrand(11);
\\ j is 0-based; bump 1-based index j+1; count corrupted decrypted positions past j+3.
tail_corruption(mode, n, j) = my(msg=vector(n,i,random(26)), pr=[random(26),random(26)], c=rk4_enc(mode,msg,pr), cp, d, dp); cp=c; cp[j+1]=m26(c[j+1]+1); d=rk4_dec(mode,c,pr); dp=rk4_dec(mode,cp,pr); sum(i=1, n, (i-1 >= j+3) && (d[i] != dp[i]));
\\ average tail corruption over a sample, both families, error at position 2
tot_add = 0; tot_sw = 0; trials = 300;
for(t = 1, trials, \
  n = 12 + random(20); \
  tot_add += tail_corruption("add",  n, 2); \
  tot_sw  += tail_corruption("swap", n, 2));
mean_add = tot_add * 1.0 / trials; mean_sw = tot_sw * 1.0 / trials;
printf("     [error window] additive : mean corrupted positions past j+3 = %.2f (v1/v2 = 0.00)\n", mean_add);
printf("     [error window] nonlinear: mean corrupted positions past j+3 = %.2f (v1/v2 = 0.00)\n", mean_sw);
check(mean_add > 1.0, "additive: single error propagates far past lag-2 window (UNBOUNDED -- state cost)");
check(mean_sw  > 1.0, "nonlinear: single error propagates far past lag-2 window (UNBOUNDED -- state cost)");

\\ Concrete pin matching Rocq rk4_add_error_unbounded_forward / rk4_swap_error_unbounded_forward:
\\ msg_state, primer DO, error at 0-based position 2; additive corrupts decrypted pos 6, swap pos 7.
msg_state = [7,4,11,11,14,22,14,17,11,3,8,19];
cA = rk4_enc("add", msg_state, primer_DO); cAp = cA; cAp[3] = m26(cA[3]+1);
dA = rk4_dec("add", cA, primer_DO); dAp = rk4_dec("add", cAp, primer_DO);
check(dA[7] != dAp[7], "additive crosswalk: decrypted position 6 (0-based) corrupted past window");
cS = rk4_enc("swap", msg_state, primer_DO); cSp = cS; cSp[3] = m26(cS[3]+1);
dS = rk4_dec("swap", cS, primer_DO); dSp = rk4_dec("swap", cSp, primer_DO);
check(dS[8] != dSp[8], "nonlinear crosswalk: decrypted position 7 (0-based) corrupted past window");

\\ PREFIX still unaffected (backward half holds for both): positions before j are untouched.
check(sum(i=1, 2, dA[i] != dAp[i]) == 0 && sum(i=1, 2, dS[i] != dSp[i]) == 0, \
  "prefix (positions < j) unaffected by the error, both families (backward half holds)");

printf("\nrimekey4: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey4 self-modifying-alphabet witnesses failed"));
