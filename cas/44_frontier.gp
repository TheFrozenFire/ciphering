\\ CAS witness (PARI/GP) for the (EFFORT, SECURITY) PARETO FRONTIER (task #48 / vision #7).
\\ Cross-confirms the plane that rocq/theory/EffortSecurityFrontier.v proves: each cipher is an
\\ (effort, security) point, and the Rocq file proves which points are Pareto-optimal, the ladder's
\\ pairwise incomparabilities, and the impossibility ceilings. This file is the independent
\\ arithmetic check that the concrete coordinates and the Pareto/incomparability verdicts agree.
\\
\\ Honest split (mirrors the Rocq file's flags):
\\   PROVEN (Rocq owns them):  err_window = 3 (the {j,j+1,j+2} resync window); the ORDER structure
\\                             (who Pareto-dominates whom, which points are optimal).
\\   MODELED (this file only confirms the arithmetic of the placement):
\\                             lookups (procedure cell-read counts), memload (= atlas ks bits),
\\                             the OTP sentinel, the Vigenere=Caesar security placement.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ================================================================================================
\\ (1) THE PLANE. Each point = [ effort = [lookups, memload, err_window],
\\                                security = [co, kp, ks, trail] ].  Coordinates match the Rocq
\\ definitions E_* / C_* exactly.
OTPMEM = 1000;   \\ OTP sentinel (message-length key; modeling cap)

\\                       effort                 security
P_vig     = [[1, 10, 1],       [0, 1, 4, 0]];        \\ Vigenere (security = Caesar placement)
P_otp     = [[1, OTPMEM, 1],   [OTPMEM,OTPMEM,OTPMEM,0]];  \\ OTP (top-security corner)
P_v1      = [[2, 9, 3],        [0, 0, 9, 0]];        \\ Rimekey v1 (broken; public keystream)
P_r2      = [[3, 88, 3],       [1, 26, 88, 0]];      \\ Rimekey2  (the sweet spot)
P_nonaff  = [[3, 88, 3],       [1, 26, 88, 0]];      \\ non-affine (coincides with Rimekey2)
P_bigram  = [[4, 88, 3],       [1, 676, 88, 0]];     \\ bigram (KP bar 26->676 for +1 lookup)

geff(P) = P[1];
gsec(P) = P[2];
glook(P) = P[1][1];
gmem(P)  = P[1][2];
gerr(P)  = P[1][3];
gco(P)   = P[2][1];
gkp(P)   = P[2][2];
gks(P)   = P[2][3];
gtr(P)   = P[2][4];

\\ (1a) memload = round(log2(|K|)) -- same scale as the atlas ks axis.
l2(x) = log(x) / log(2.0);
check(round(l2(26^2)) == gmem(P_v1), "memload v1  = round(log2(26^2)) = 9 (primer)");
check(round(l2(26!)) == gmem(P_r2),  "memload r2  = round(log2(26!)) = 88 (keyed alphabet)");
check(gmem(P_r2) == gmem(P_nonaff), "memload non-affine ties Rimekey2 (same keyed alphabet)");

\\ (1b) lookups: the procedure cell-read counts from notes/rimekey-worked-examples.md (modeled).
\\ Ladder rungs each cost exactly +1 lookup over the previous working rung.
check(glook(P_v1) == 2, "lookups v1 = 2 (two square reads: feedback sum + shift cell)");
check(glook(P_r2) == glook(P_v1) + 1, "lookups: v1 -> Rimekey2 is +1 (extra keyed-strip read)");
check(glook(P_bigram) == glook(P_nonaff) + 1, "lookups: non-affine -> bigram is +1 (2nd strip read)");
check(glook(P_vig) == 1 && glook(P_otp) == 1, "lookups Vigenere = OTP = 1 (single square read, no feedback)");

\\ (1c) err_window: PROVEN 3 for the feedback family, 1 for memoryless refs.
check(gerr(P_v1) == 3 && gerr(P_r2) == 3 && gerr(P_bigram) == 3, \
  "err_window = 3 for the Rimekey family (PROVEN {j,j+1,j+2} resync window)");
check(gerr(P_vig) == 1 && gerr(P_otp) == 1, "err_window = 1 for memoryless refs (Vigenere/OTP)");

\\ ================================================================================================
\\ (2) THE ORDER RELATIONS. effort_leq is <= on all three effort coords (cheaper/more-robust is the
\\ <= direction). weak security dominance is >= on all four security coords. Pareto-dominance =
\\ both, strict on one.
eff_leq(P, Q)    = glook(P) <= glook(Q) && gmem(P) <= gmem(Q) && gerr(P) <= gerr(Q);
sec_wdom(P, Q)   = gco(P) >= gco(Q) && gkp(P) >= gkp(Q) && gks(P) >= gks(Q) && gtr(P) >= gtr(Q);
eff_strict(P, Q) = glook(P) < glook(Q) || gmem(P) < gmem(Q) || gerr(P) < gerr(Q);
sec_strict(P, Q) = gco(P) > gco(Q) || gkp(P) > gkp(Q) || gks(P) > gks(Q) || gtr(P) > gtr(Q);
\\ P Pareto-dominates Q: no worse effort, no worse security, strictly better somewhere.
pdom(P, Q) = eff_leq(P, Q) && sec_wdom(P, Q) && (eff_strict(P, Q) || sec_strict(P, Q));

corpus = [P_otp, P_vig, P_v1, P_r2, P_nonaff, P_bigram];
optimal(P) = { my(v = 1); for(i = 1, #corpus, if(pdom(corpus[i], P), v = 0)); v; }

\\ (2a) Pareto-optimality verdicts -- must match the Rocq *_pareto_optimal theorems.
check(optimal(P_vig)    == 1, "Pareto-optimal: Vigenere (vigenere_pareto_optimal)");
check(optimal(P_otp)    == 1, "Pareto-optimal: OTP (otp_pareto_optimal)");
check(optimal(P_v1)     == 1, "Pareto-optimal: Rimekey v1 (v1_pareto_optimal)");
check(optimal(P_r2)     == 1, "Pareto-optimal: Rimekey2 -- the sweet spot (rimekey2_pareto_optimal)");
check(optimal(P_bigram) == 1, "Pareto-optimal: bigram (bigram_pareto_optimal)");

\\ (2b) The ladder rungs are pairwise INCOMPARABLE (each higher rung costs a lookup) -- both stay on
\\ the frontier. Matches v1_rimekey2_pareto_incomparable / rimekey2_bigram_pareto_incomparable.
check(!pdom(P_r2, P_v1) && !pdom(P_v1, P_r2), \
  "incomparable: v1 vs Rimekey2 (v1 cheaper, Rimekey2 more secure) -- both on frontier");
check(!pdom(P_bigram, P_r2) && !pdom(P_r2, P_bigram), \
  "incomparable: Rimekey2 vs bigram (Rimekey2 cheaper, bigram more secure) -- both on frontier");

\\ (2c) The non-affine rung COINCIDES with Rimekey2 on this grid (equal effort+security coords).
check(geff(P_nonaff) == geff(P_r2) && gsec(P_nonaff) == gsec(P_r2), \
  "non-affine coincides with Rimekey2 on the grid (nonaff_coincides_rimekey2)");

\\ (2d) Against an AFFINE-alphabet variant (kp 2, like Caesar/affine placement) the non-affine rung
\\ Pareto-DOMINATES: equal effort, strictly better security (kp 2 -> 26). matches
\\ nonaff_pareto_dominates_affine_alpha.
P_affalpha = [[3, 88, 3], [0, 2, 8, 0]];   \\ non-affine effort, AFFINE security (kp 2)
check(pdom(P_nonaff, P_affalpha), \
  "non-affine Pareto-dominates the affine-alphabet variant (kp 2 -> 26, equal effort)");

\\ ================================================================================================
\\ (3) THE IMPOSSIBILITY CEILINGS -- effort cannot buy back security.
\\ (3a) Public keystream is broken (co = 0) at ANY effort: co(v1) stays 0 whatever the lookups.
broken_at = (gco(P_v1) == 0);
check(broken_at, "public keystream broken co = 0 at any effort (public_keystream_broken_at_any_effort)");

\\ (3b) Monoalphabetic feedback caps kp at 26 across the family (v1/Rimekey2/non-affine), flat in
\\ effort; only the bigram (2-D feedback, +1 lookup) breaks the ceiling to 676.
check(gkp(P_v1) <= 26 && gkp(P_r2) <= 26 && gkp(P_nonaff) <= 26, \
  "kp <= 26 across the monoalphabetic family regardless of lookups (kp ceiling flat)");
check(gkp(P_r2) == gkp(P_nonaff), "Rimekey2 and non-affine tie on kp (26) despite differing nonlinearity");
check(gkp(P_bigram) > 26 && glook(P_bigram) == glook(P_nonaff) + 1, \
  "only bigram (2-D feedback, +1 lookup) lifts kp past 26 (to 676)");

\\ ================================================================================================
printf("\nfrontier: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Effort-security frontier coordinate witnesses failed"));
