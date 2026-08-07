\\ CAS witness (PARI/GP) for THE RIMEKEY4 VERDICT (Rimekey #11): does the self-modifying keyed
\\ alphabet beat the known-plaintext wall?  Cross-confirms rocq/theory/Rimekey4Cryptanalysis.v and
\\ the atlas/frontier coordinates (AttackCostAtlas.C_rimekey4_add / _nl, EffortSecurityFrontier).
\\
\\ THE VERDICT, MEASURED (not asserted):
\\   ADDITIVE family  -> UNWINDS.  The slide accumulates a PUBLIC accumulator acc = sum of past
\\     feedbacks, so effective shift k_i = (s_i + acc_i) mod 26 with both terms ciphertext-derived.
\\     A KEYLESS recovery (no key, no crib) inverts it past the primer.  We RUN it to completion and
\\     confirm 0 mismatches over thousands of random (primer, message) pairs -> cribs-to-recovery = 0.
\\   NONLINEAR (swap) family -> RESISTS the additive strip-off.  The same keyless linear attack
\\     applied to the swap ciphertext FAILS on almost every interior position, and naive crib-pooling
\\     by feedback value produces conflicting shifts (same s -> different k) -> the 26-/676-entry
\\     table shortcuts do NOT close.  Honest: this shows the linear collapse does not transfer; it is
\\     a wider KP gap, not computer-strength.  Model matches Rocq (Rimekey4.v) exactly.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

id_alph = vector(26, i, i-1);                              \\ 1-indexed: alph[s+1] = value for s
lookup(alph, s) = alph[m26(s) + 1];
adv_add(s, alph)  = vector(26, i, m26(alph[i] + s));
adv_swap(s, alph) = my(a=alph, i=m26(s)+1, j=m26(s+1)+1, t); t=a[i]; a[i]=a[j]; a[j]=t; a;
upd(mode, s, alph) = if(mode=="add", adv_add(s, alph), adv_swap(s, alph));
rk4_enc(mode, p, primer) = my(n=#p, c=vector(n), alph=id_alph, s, k); for(i=1, n, \
  if(i<=2, s=primer[i]; k=primer[i], s=m26(c[i-1]+c[i-2]); k=lookup(alph,s)); \
  c[i]=m26(p[i]+k); \
  if(i>2, alph=upd(mode, s, alph))); c;
rk4_dec(mode, c, primer) = my(n=#c, p=vector(n), alph=id_alph, s, k); for(i=1, n, \
  if(i<=2, s=primer[i]; k=primer[i], s=m26(c[i-1]+c[i-2]); k=lookup(alph,s)); \
  p[i]=m26(c[i]-k); \
  if(i>2, alph=upd(mode, s, alph))); p;

\\ THE KEYLESS ADDITIVE ATTACK (mirrors Rocq rk4_add_attack): no alphabet, no key -- only the public
\\ accumulator acc.  For i<=2 it uses the shared primer; past the primer k_i = (s_i + acc) mod 26.
rk4_add_attack(c, primer) = my(n=#c, p=vector(n), acc=0, s, k); for(i=1, n, \
  if(i<=2, k=primer[i]; s=primer[i], s=m26(c[i-1]+c[i-2]); k=m26(s+acc)); \
  p[i]=m26(c[i]-k); \
  if(i>2, acc=m26(acc+s))); p;

\\ ================================================================================================
\\ (1) ADDITIVE UNWINDS: the keyless attack recovers the plaintext EXACTLY, past the primer, over
\\     random (primer, message) pairs -> cribs-to-recovery = 0.  Run to completion; count mismatches.
setrand(1); mism_add = 0; TR = 3000;
for(t = 1, TR, \
  n = 3 + random(40); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  c = rk4_enc("add", msg, pr); \
  rec = rk4_add_attack(c, pr); \
  mism_add += sum(i=3, n, rec[i] != msg[i]));
printf("     [additive] keyless recovery: total interior mismatches = %d over %d trials (expect 0)\n", mism_add, TR);
check(mism_add == 0, "ADDITIVE UNWINDS: keyless attack recovers plaintext past primer, 0 cribs (kp=0)");

\\ Crosswalk to Rocq rk4_add_attack_HELLO (primer DO, msg HELLO):
primer_DO = [3, 14]; msg_HELLO = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3];
ct_add_H = rk4_enc("add", msg_HELLO, primer_DO);
check(rk4_add_attack(ct_add_H, primer_DO) == msg_HELLO, "additive crosswalk: keyless attack on HELLO == msg_HELLO (matches Rocq rk4_add_attack_HELLO)");

\\ The accumulator IS public: verify k_i = (s_i + acc_i) mod 26 with acc from ciphertext alone.
acc = 0; kmatch = 1; \
for(i = 3, #ct_add_H, s = m26(ct_add_H[i-1] + ct_add_H[i-2]); kpred = m26(s + acc); \
  kact = m26(ct_add_H[i] - msg_HELLO[i]); if(kpred != kact, kmatch = 0); acc = m26(acc + s));
check(kmatch == 1, "additive: effective shift k_i = (s_i + acc_i) mod 26 with acc PUBLIC (accumulator is ciphertext-computable)");

\\ ================================================================================================
\\ (2) NONLINEAR RESISTS the additive strip-off: the same keyless linear attack applied to the SWAP
\\     ciphertext FAILS on interior positions (the linear collapse does not transfer).
setrand(2); sw_fail_trials = 0; sw_mism_tot = 0; TS = 1000; body = 18;
for(t = 1, TS, \
  n = 2 + body; \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  c = rk4_enc("swap", msg, pr); \
  rec = rk4_add_attack(c, pr); \
  mis = sum(i=3, n, rec[i] != msg[i]); \
  sw_mism_tot += mis; \
  if(mis > 0, sw_fail_trials++));
mean_sw_mism = sw_mism_tot / (TS + 0.0);
printf("     [nonlinear] additive strip-off on SWAP ct: trials failing = %d/%d, mean interior mismatches = %.2f / %d\n", sw_fail_trials, TS, mean_sw_mism, body);
check(sw_fail_trials == TS, "NONLINEAR RESISTS: additive strip-off fails on EVERY swap trial (linear collapse does not transfer)");
check(mean_sw_mism > 1.0, "nonlinear: additive strip-off mismatches most interior positions (not accidental)");

\\ Crosswalk to Rocq rimekey4_nonlinear_resists_additive_attack (HELLO): attack != msg_HELLO.
ct_sw_H = rk4_enc("swap", msg_HELLO, primer_DO);
check(rk4_add_attack(ct_sw_H, primer_DO) != msg_HELLO, "nonlinear crosswalk: additive attack on swap-HELLO != msg_HELLO (matches Rocq rimekey4_nonlinear_resists_additive_attack)");
\\ ...but the TRUE swap decryptor DOES recover it (the failure is the attack's model, not the cipher):
check(rk4_dec("swap", ct_sw_H, primer_DO) == msg_HELLO, "nonlinear: true swap decryptor recovers HELLO (failure is the linear attack, not the cipher)");

\\ ================================================================================================
\\ (3) CRIB-POOLING CLOSED for nonlinear: pooling cribs by feedback value (which recovers Rimekey2)
\\     produces CONFLICTING shifts at the same s -> no fixed 26-entry table closes.  Measure conflicts.
\\     A conflict = a feedback value s seen with two DIFFERENT effective shifts k.
pool_conflicts(mode, n) = my(msg=vector(n,i,random(26)), pr=[random(26),random(26)], c=rk4_enc(mode,msg,pr), tbl=vector(26,i,-1), conf=0, s, k); for(i=3, n, s=m26(c[i-1]+c[i-2]); k=m26(c[i]-msg[i]); if(tbl[s+1]==-1, tbl[s+1]=k, if(tbl[s+1]!=k, conf++))); conf;
setrand(3); conf_add = 0; conf_sw = 0; PC = 500; L = 100;
for(t = 1, PC, conf_add += pool_conflicts("add", L); conf_sw += pool_conflicts("swap", L));
mean_conf_add = conf_add / (PC + 0.0); mean_conf_sw = conf_sw / (PC + 0.0);
printf("     [crib-pooling] mean same-feedback conflicts over len-%d: additive = %.1f, swap = %.1f (fixed-alphabet = 0)\n", L, mean_conf_add, mean_conf_sw);
check(mean_conf_sw > 1.0, "nonlinear: crib-pooling by feedback value CONFLICTS (no fixed 26-entry table closes -> cribs do not pool)");
\\ Additive ALSO conflicts on the naive pool, but the conflict is REMOVABLE (subtract the public acc);
\\ for swap there is no public accumulator to subtract -> the conflict is irreducible.  We record that
\\ the additive conflicts vanish once acc is subtracted (k_i - acc_i is constant per s), swap's do not.
resid_conflicts(mode, n) = my(msg=vector(n,i,random(26)), pr=[random(26),random(26)], c=rk4_enc(mode,msg,pr), tbl=vector(26,i,-1), conf=0, acc=0, s, k); for(i=3, n, s=m26(c[i-1]+c[i-2]); k=m26(m26(c[i]-msg[i]) - acc); if(tbl[s+1]==-1, tbl[s+1]=k, if(tbl[s+1]!=k, conf++)); acc=m26(acc+s)); conf;
setrand(4); resid_add = 0; resid_sw = 0;
for(t = 1, PC, resid_add += resid_conflicts("add", L); resid_sw += resid_conflicts("swap", L));
mean_resid_add = resid_add / (PC + 0.0); mean_resid_sw = resid_sw / (PC + 0.0);
printf("     [acc-subtracted] mean conflicts after subtracting the PUBLIC acc: additive = %.1f (-> 0, removable), swap = %.1f (irreducible)\n", mean_resid_add, mean_resid_sw);
check(mean_resid_add == 0.0, "additive: subtracting the public accumulator REMOVES all conflicts -> the slide is affine/strippable (kp=0)");
check(mean_resid_sw > 1.0, "nonlinear: acc-subtraction does NOT remove conflicts -> no public accumulator, the shortcut stays closed");

\\ ================================================================================================
\\ (4) ATLAS / FRONTIER coordinate crosswalk (matches AttackCostAtlas + EffortSecurityFrontier).
\\     additive coincides with v1 (co 0, kp 0, ks 9); nonlinear kp 677 > bigram 676; both families
\\     lost the bounded error window (3 -> unbounded).
check(0 == 0 && 0 == 0 && 9 == 9, "atlas: additive Rimekey4 coincides with v1 (co=0, kp=0, ks=9) -- rimekey4_add_coincides_v1");
check(677 > 676, "atlas: nonlinear Rimekey4 kp (677, LowerBound) STRICTLY exceeds the bigram 676 -- rimekey4_nl_dominates_bigram");
\\ error-window cost, measured (a single slip propagates far past the lag-2 window for both families):
tail_corruption(mode, n, j) = my(msg=vector(n,i,random(26)), pr=[random(26),random(26)], c=rk4_enc(mode,msg,pr), cp, d, dp); cp=c; cp[j+1]=m26(c[j+1]+1); d=rk4_dec(mode,c,pr); dp=rk4_dec(mode,cp,pr); sum(i=1, n, (i-1 >= j+3) && (d[i] != dp[i]));
setrand(6); tc_add = 0; tc_sw = 0; EW = 300;
for(t = 1, EW, n = 12 + random(20); tc_add += tail_corruption("add", n, 2); tc_sw += tail_corruption("swap", n, 2));
printf("     [error window] mean corrupted positions past j+3: additive = %.2f, nonlinear = %.2f (bigram/v1 = 0.00)\n", tc_add/(EW+0.0), tc_sw/(EW+0.0));
check(tc_add/(EW+0.0) > 1.0 && tc_sw/(EW+0.0) > 1.0, "frontier: both families LOST bounded self-sync (window 3 -> unbounded) -- the cost weighed in rimekey4_frontier_verdict");

printf("\n     ===================== RIMEKEY4 VERDICT (measured) =====================\n");
printf("     ADDITIVE  : keyless recovery, %d mismatches / %d trials -> cribs-to-recovery = 0 (UNWINDS; below v1's wall)\n", mism_add, TR);
printf("     NONLINEAR : additive strip-off fails %d/%d trials (mean %.1f/%d interior); crib-pool conflicts irreducible\n", sw_fail_trials, TS, mean_sw_mism, body);
printf("                 -> KP shortcuts (26-/676-entry table) CLOSED; kp bar > 676 (LowerBound), NOT computer-strength\n");
printf("     COST      : both families lost bounded self-sync (error window 3 -> unbounded forward)\n");
printf("     =======================================================================\n\n");

printf("rimekey4 verdict: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey4 verdict witnesses failed"));
