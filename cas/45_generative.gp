\\ CAS witnesses (PARI/GP) — PROVER-IN-THE-LOOP GENERATIVE CIPHER DESIGN (THEORY.md sec 8 checklist).
\\ Cross-confirms the design-constraint SCORES that the search loop uses to ACCEPT / REFUTE candidate
\\ constructions, and the Rocq DECIDABLE predicates in ciphering/rocq/theory/DesignConstraints.v.
\\
\\ The sec 8 checklist, turned into machine-checkable predicates:
\\   (1) CONFUSION nonlinear  <=> du(f, m) < m           (affine and x^2/even-m sit at the ceiling m)
\\       + linear-resistant   <=> lin_best(f, m) < m
\\   (2) DIFFUSION branch>=2  <=> a single active input reaches >= 2 outputs (spread >= 2)
\\       (a branch-1 permutation reaches exactly 1 -> no avalanche)
\\   (4) KEYSTREAM keyed (not a public linear map)       (declared flag)
\\
\\ This witness recomputes, INDEPENDENTLY of Rocq and of the Python driver:
\\   - du / lin_best of the candidate S-boxes (sbox8, kwperm, affine 5x+3, x^2, identity);
\\   - the one-symbol SPREAD of the two mixing layers (MixColumns vs the branch-1 permutation);
\\   - the composite candidate_accept verdict for the spot candidates DesignConstraints.v pins,
\\ and ASSERTS the accept/reject verdicts match, so the loop's decisions are cross-confirmed.
\\
\\ VALIDATION (both checked below): rediscovers the KNOWN failures (branch-1 permutation gives no
\\ avalanche; x^2 over the even modulus 26 is differentially degenerate, DU=26), and ACCEPTS the
\\ non-trivial Glacis-2 construction (nonlinear sbox8 + branch>=2 MixColumns + keyed feedback).
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).  PARI vectors are 1-based; the model is
\\ 0-based, so we add 1 only when indexing a PARI vector.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

m26(x) = ((x % 26) + 26) % 26;
md(x, m) = ((x % m) + m) % m;

\\ ---- generic DU / linear-proxy over Z/m (mirrors RocqProofs.DifferentialCryptanalysis) ----------
ddtcell(f, m, dx, dy) = sum(x = 0, m - 1, md(f(md(x + dx, m)) - f(x), m) == dy);
ddu(f, m)      = vecmax(vector(m - 1, dx, vecmax(vector(m, dy, ddtcell(f, m, dx, dy - 1)))));
lincount(f, m, a, b, c) = sum(x = 0, m - 1, md(b * f(x) - a * x, m) == c);
linbest(f, m)  = vecmax(vector(m, a, vecmax(vector(m - 1, b, \
                   vecmax(vector(m, c, lincount(f, m, a - 1, b, c - 1)))))));

\\ ---- the candidate S-boxes (functions Z/26 -> Z/26) ----------------------------------------------
SBOX8  = [7,19,2,25,11,0,17,9,22,4,14,1,20,13,6,24,3,15,8,23,10,21,5,18,12,16];
KWPERM = [2,8,15,7,4,17,10,24,0,1,3,5,6,9,11,12,13,14,16,18,19,20,21,22,23,25];
fs(x)  = SBOX8[m26(x) + 1];       \\ Glacis sbox8
fk(x)  = KWPERM[m26(x) + 1];      \\ keyed-lookup alphabet
fa(x)  = m26(5 * x + 3);          \\ affine 5x+3
fq(x)  = m26(x * x);              \\ x^2 (even-modulus collapse)
fi(x)  = m26(x);                  \\ identity (affine a=1,b=0)

\\ ---- constraint (1): nonlinear <=> DU < m ;  linear-resistant <=> lin_best < m -------------------
du_s = ddu(fs, 26); du_k = ddu(fk, 26); du_a = ddu(fa, 26); du_q = ddu(fq, 26); du_i = ddu(fi, 26);
lb_s = linbest(fs, 26); lb_a = linbest(fa, 26);
printf("\n  [confusion scores]  DU: sbox8=%d kwperm=%d affine=%d x^2=%d id=%d   (m=26 = ceiling)\n", \
  du_s, du_k, du_a, du_q, du_i);

check(du_s == 5,   "sbox8 DU = 5 < 26  (matches Rocq sbox8_du; sbox_nonlinear = true)");
check(du_k == 10,  "kwperm DU = 10 < 26 (matches Rocq kwperm_du; sbox_nonlinear = true)");
check(du_a == 26,  "affine 5x+3 DU = 26 = m (affine_du_max; sbox_nonlinear = FALSE, rediscovered)");
check(du_q == 26,  "x^2 mod 26 DU = 26 = m (EVEN-MODULUS COLLAPSE, sq_du_26; sbox_nonlinear = FALSE)");
check(du_i == 26,  "identity DU = 26 = m (affine a=1; sbox_nonlinear = FALSE)");
check(lb_s == 16,  "sbox8 lin_best = 16 < 26 (sbox_lin_resistant = true)");
check(lb_a == 26,  "affine 5x+3 lin_best = 26 = m (affine_lin_best_max; sbox_lin_resistant = FALSE)");

\\ confusion_ok = (DU < m) && (lin_best < m)
conf(f) = (ddu(f, 26) < 26) && (linbest(f, 26) < 26);
check(conf(fs) == 1, "confusion_ok(sbox8) = true  (matches Rocq sbox8_confusion_ok)");
check(conf(fa) == 0, "confusion_ok(affine) = false (matches Rocq affine_confusion_fail)");
check(conf(fq) == 0, "confusion_ok(x^2)    = false (matches Rocq sq26_confusion_fail)");

\\ ---- constraint (2): branch>=2 <=> one-symbol SPREAD >= 2 ----------------------------------------
\\ MixColumns layer: consecutive 2-symbol columns (x,y) -> ((x+y)%26, (x+2y)%26).  0-based model.
mixcol(b) = my(n = #b, out = vector(n)); \
  my(i = 1); while(i + 1 <= n, \
    my(x = b[i], y = b[i + 1]); out[i] = m26(x + y); out[i + 1] = m26(x + 2 * y); i += 2); \
  if(i <= n, out[i] = b[i]); out;
\\ Position permutation apply_perm 0 diff8 (the branch-1 KNOWN-BAD diffusion).  0-based DIFF indices.
DIFF8 = [3,7,0,5,1,6,2,4];
permlayer(b) = vector(#DIFF8, k, if(DIFF8[k] < #b, b[DIFF8[k] + 1], 0));

PROBE8 = [3,7,2,5,11,0,17,9];              \\ matches DesignConstraints.probe8
flip0(b) = my(c = b); c[1] = m26(c[1] + 1); c;   \\ flip input position 0 (1-based head)
spread(layer, base) = my(a = layer(base), b = layer(flip0(base))); sum(k = 1, #a, a[k] != b[k]);

sp_mix  = spread(mixcol, PROBE8);
sp_perm = spread(permlayer, PROBE8);
printf("\n  [diffusion scores]  spread: MixColumns=%d  permutation=%d  (>=2 = branch>=2)\n", sp_mix, sp_perm);
check(sp_mix == 2,  "MixColumns spread = 2 (one active in -> two out; mixing_spreads = true) [mixcol_branch_two]");
check(sp_perm == 1, "permutation spread = 1 (one active in -> ONE out; mixing_spreads = FALSE) [branch-1, rediscovered]");

\\ ---- constraint (4): keystream keyed (declared) --------------------------------------------------
ks_ok(kind) = (kind == "keyed");

\\ ---- composite candidate_accept = confusion_ok && (spread>=2) && keystream_ok -------------------
\\ Spot candidates that DesignConstraints.v pins by vm_compute.
accept(f, layer, kind) = conf(f) && (spread(layer, PROBE8) >= 2) && ks_ok(kind);

check(accept(fs, mixcol, "keyed") == 1, \
  "ACCEPT sbox8 + MixColumns + keyed  (Rocq glacis2_candidate_accepted = true)  <-- non-trivial construction");
check(accept(fk, mixcol, "keyed") == 1, \
  "ACCEPT kwperm + MixColumns + keyed (Rocq kwperm_candidate_accepted = true)");
check(accept(fs, permlayer, "keyed") == 0, \
  "REFUTE sbox8 + PERMUTATION + keyed  (branch-1, no avalanche; Rocq perm_diffusion_candidate_refuted = false)");
check(accept(fs, mixcol, "public") == 0, \
  "REFUTE sbox8 + MixColumns + PUBLIC-LINEAR keystream (Rocq public_keystream_candidate_refuted = false)");
check(accept(fq, mixcol, "keyed") == 0, \
  "REFUTE x^2 + MixColumns + keyed  (even-modulus collapse; Rocq sq26_candidate_refuted = false)");
check(accept(fa, mixcol, "keyed") == 0, \
  "REFUTE affine + MixColumns + keyed (affine ceiling; Rocq affine_candidate_refuted = false)");

\\ ---- validation TALLY: known failures rediscovered + >=1 non-trivial acceptance -----------------
n_known_fail = (du_q == 26) + (du_a == 26) + (sp_perm == 1);   \\ x^2, affine, branch-1 perm
n_accept     = accept(fs, mixcol, "keyed") + accept(fk, mixcol, "keyed");
printf("\n  validation: %d/3 known failures rediscovered, %d non-trivial constructions accepted\n", \
  n_known_fail, n_accept);
check(n_known_fail == 3, "all 3 KNOWN failures rediscovered (x^2/even-m, affine, branch-1 permutation)");
check(n_accept >= 1,     "at least one NON-TRIVIAL construction accepted with a real certificate");

printf("\ngenerative: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS generative-design witnesses failed"));
