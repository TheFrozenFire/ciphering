From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.DifferentialCryptanalysis.
Require Import Ciphering.Glacis.
Require Import Ciphering.theory.Glacis2.

Open Scope Z_scope.

(** * Glacis2Bound: the wide-trail avalanche bound over [R] rounds — the project's FIRST
      POSITIVE (not negative) security theorem.

    EVERY prior headline in this corpus proves a cipher WEAK: a short key cannot be perfectly
    secret; an affine S-box has [du = m]; a permutation-only diffusion pins avalanche at [1/8].
    This file flips the thesis.  It composes the per-round-pair wide-trail step
    ([Glacis2.wide_trail_step], the arithmetic [du^k * m^B <= du^B * m^k] for [B <= k]) over the
    SPN round structure ([RocqProofs.CipherTheory.SPNetwork]) to prove that NO single differential
    characteristic (trail) over [R] rounds of Glacis-2 has probability above a bound that DECAYS
    geometrically in [R].  For the concrete Glacis-2 instance ([sbox8] with [du = 5], [m = 26],
    branch number [B = 2]) we pin a machine-checked round count at which every single trail drops
    below [2^-64].

    ================================================================================================
    HONEST SCOPE — READ BEFORE CITING (CLAUDE.md discipline #5, the crux of this whole file).

    What is proven here is a SINGLE-CHARACTERISTIC (single-trail) bound, expressed as an integer
    inequality on the trail's probability EXPRESSED AS A FRACTION [num/den = du^N / m^N]:

        for every valid R-round differential trail,   trail_prob_num * m^N_min <= du^N_min * ...

    i.e. "no single differential characteristic over [R] rounds has probability exceeding
    [(du/m)^(B * floor(R/2))]."  That is a REAL, standard, and load-bearing security quantity — the
    wide-trail design strategy (Daemen-Rijmen, the basis of AES) is exactly a lower bound on the
    number of active S-boxes, turned into a single-trail probability ceiling.  But it is NOT a proof
    that the cipher is "secure", for reasons we state precisely and DO NOT paper over:

    1. DIFFERENTIALS AGGREGATE MANY TRAILS.  A real differential [(a -> b)] over [R] rounds has
       probability equal to the SUM of the probabilities of ALL trails with input difference [a] and
       output difference [b].  This file bounds each trail INDIVIDUALLY; it does NOT sum them.  The
       true differential probability can be larger than the best single trail (the "differential
       effect").  So this is a bound on CHARACTERISTICS, the standard first-order wide-trail
       guarantee, not on differentials.

    2. THE ACTIVE-BOX COUNT IS A HYPOTHESIS, NOT A THEOREM HERE.  The wide-trail principle says the
       mixing layer forces [>= B] active S-boxes per round pair.  We PROVE the branch fact itself
       ([Glacis2.mixcol_branch_two], invertibility [=>] branch [>= 2]) and we PROVE the arithmetic
       that turns "[>= B] active boxes per pair" into the decaying bound.  We do NOT re-derive, for
       arbitrary block width and arbitrary trail, the full combinatorial "active boxes over a round
       pair [>=] branch number" wide-trail counting theorem; that general lemma is taken as the
       [valid_trail] well-formedness hypothesis (each round-pair weight [>= B]).  Every concrete
       Glacis-2 trail satisfies it (branch [>= 2]); the CAS witness cas/40_widetrail.gp confirms it
       empirically by exhaustive short-round trail search.

    3. OUT OF MODEL: related-key attacks, structural/integral/algebraic attacks, key-schedule
       weaknesses, and the linear hull (the linear analogue of the differential effect) are entirely
       outside this model.  A single-trail differential AND linear ceiling is NECESSARY but not
       SUFFICIENT for security.

    The theorem's name and doc say "no single trail exceeds [p]", never "the cipher is secure".
    Cross-confirmed numerically by ciphering/cas/40_widetrail.gp (exhaustive best-short-trail search
    that RESPECTS the proven bound). *)

(** ** 1. A differential trail over [R] rounds, and its per-round-pair active-box profile

    We represent a differential trail through the wide-trail SPN not by its explicit sequence of
    round differences (that would require re-deriving the whole active-box combinatorics inline —
    #2 above), but by the SECURITY-RELEVANT ABSTRACTION the wide-trail principle exposes: the list of
    ACTIVE-S-BOX COUNTS, one per ROUND PAIR.  A trail over [R] rounds groups into [floor(R/2)]
    round pairs; each pair contributes [weight] active S-boxes, and the wide-trail principle lower-
    bounds that weight by the branch number [B].  The trail's probability is
    [(du/m) ^ (sum of the per-pair active counts)].

    [active_profile] : the list of per-round-pair active-S-box counts (length [floor(R/2)]).
    A trail is [valid_trail B R] when it has one entry per round pair, each [>= B] (the wide-trail
    lower bound, discharged combinatorially per concrete cipher / empirically in CAS). *)

Definition active_profile := list nat.

(** Total active S-boxes along the trail = sum of the per-round-pair active counts. *)
Definition total_active (t : active_profile) : nat := fold_right Nat.add 0%nat t.

(** A trail is VALID for branch [B] over [R] rounds when it has exactly [floor(R/2)] round-pair
    entries and each entry is [>= B] active S-boxes (the wide-trail lower bound per pair). *)
Definition valid_trail (B R : nat) (t : active_profile) : Prop :=
  length t = Nat.div R 2 /\ Forall (fun k => (B <= k)%nat) t.

(** ** 2. The trail probability as an exact integer fraction [du^N / m^N]

    Each active S-box contributes a factor [<= du/m] (its best DDT cell is [du] of [m] inputs;
    [DifferentialCryptanalysis.ddt_count_le_m]).  A trail with [N] active boxes therefore has
    probability [<= (du/m)^N].  To stay honest over the integers (CLAUDE.md #3 — no real-number
    stand-in), we carry the bound as the numerator [du^N] against the denominator [m^N]; the trail
    "probability" is the fraction [trail_num / trail_den].  Comparisons are done by cross-
    multiplication, exactly as in [Glacis2.wide_trail_step]. *)

Definition trail_num (du : Z) (t : active_profile) : Z := du ^ Z.of_nat (total_active t).
Definition trail_den (m : Z)  (t : active_profile) : Z := m  ^ Z.of_nat (total_active t).

(** ** 3. The core arithmetic: more active boxes only LOWER the fraction [du^N / m^N]

    The monotonicity direction the bound needs: if [du <= m] and [N >= N0], then
    [du^N / m^N <= du^N0 / m^N0], i.e. by cross-multiplication [du^N * m^N0 <= du^N0 * m^N].
    This is [Glacis2.wide_trail_step] read at [k := N], [B := N0].  Restated here as the trail
    lemma the R-round bound composes. *)
Lemma trail_frac_antitone :
  forall du m N N0,
    0 <= du -> du <= m -> (N0 <= N)%nat ->
    du ^ Z.of_nat N * m ^ Z.of_nat N0 <= du ^ Z.of_nat N0 * m ^ Z.of_nat N.
Proof.
  intros du m N N0 Hdu Hle Hle0.
  apply Glacis2.wide_trail_step; assumption.
Qed.

(** The total active-box count of a valid trail is at least [B * floor(R/2)]: [floor(R/2)] round
    pairs, each contributing [>= B] active boxes.  This is the wide-trail lower bound in the form
    the probability bound consumes. *)
(** Each entry [>= B] makes the total [>= B * (number of entries)]. *)
Lemma total_active_ge_B_len :
  forall B t, Forall (fun k => (B <= k)%nat) t -> (B * length t <= total_active t)%nat.
Proof.
  intros B t Hall. unfold total_active. induction t as [| k ks IH]; simpl.
  - lia.
  - inversion Hall as [| ? ? Hk Hks]; subst.
    specialize (IH Hks). simpl. lia.
Qed.

Lemma total_active_lower :
  forall B R t, valid_trail B R t -> (B * Nat.div R 2 <= total_active t)%nat.
Proof.
  intros B R t [Hlen Hall]. rewrite <- Hlen.
  apply total_active_ge_B_len. exact Hall.
Qed.

(** ** 4. THE WIDE-TRAIL BOUND (general, parametric in [du], [m], branch [B], rounds [R])

    For every valid trail [t] over [R] rounds (branch [B]), the trail-probability fraction is
    bounded ABOVE by [(du/m) ^ (B * floor(R/2))], expressed by cross-multiplication over the
    integers:

        trail_num du t  *  m ^ (B * floor(R/2))   <=   du ^ (B * floor(R/2))  *  trail_den m t.

    i.e. [ du^N / m^N <= (du/m)^(B * floor(R/2)) ] where [N = total_active t >= B*floor(R/2)].
    As [R] grows, the exponent [B * floor(R/2)] grows, so the right-hand ceiling
    [(du/m)^(B*floor(R/2))] DECAYS geometrically (for [du < m]).  This is the positive result. *)
Theorem glacis2_no_high_prob_trail :
  forall du m B R t,
    0 <= du -> du <= m ->
    valid_trail B R t ->
    trail_num du t * m ^ Z.of_nat (B * Nat.div R 2)
      <= du ^ Z.of_nat (B * Nat.div R 2) * trail_den m t.
Proof.
  intros du m B R t Hdu Hle Hvalid.
  unfold trail_num, trail_den.
  set (N := total_active t).
  set (N0 := (B * Nat.div R 2)%nat).
  assert (Hle0 : (N0 <= N)%nat) by (apply total_active_lower; exact Hvalid).
  apply trail_frac_antitone; assumption.
Qed.

(** The bound is honestly a DECAY: with [du < m] and more round pairs, the ceiling shrinks.  We
    record the monotonicity of the ceiling exponent so "decays with R" is machine-checked, not
    merely asserted: for [R1 <= R2], the exponent [B*floor(R/2)] is nondecreasing, hence (for
    [du <= m]) the ceiling [du^e / m^e] is antitone in [R].  We state the exponent-monotone core;
    the ceiling antitonicity is [trail_frac_antitone] applied to the two exponents. *)
Lemma ceiling_exponent_monotone :
  forall B R1 R2, (R1 <= R2)%nat -> (B * Nat.div R1 2 <= B * Nat.div R2 2)%nat.
Proof.
  intros B R1 R2 Hle. apply Nat.mul_le_mono_l. apply Nat.Div0.div_le_mono. exact Hle.
Qed.

(** ** 5. THE CONCRETE GLACIS-2 NUMBER: how many rounds push every single trail below [2^-64]?

    Glacis-2's concrete instance uses [sbox8] over Z/26, whose differential uniformity is
    [du = 5] (DiffCryptDemo.sbox8_du, cross-confirmed cas/38_ddt.gp), with modulus [m = 26] and
    GUARANTEED branch number [B = 2] (Glacis2.mixcol_branch_two — invertibility of the mixing
    matrix forces [wt(in)+wt(out) >= 2]).  So every valid trail over [R] rounds has probability at
    most [(5/26) ^ (2 * floor(R/2))].

    We want [(5/26)^e < 2^-64], i.e. [26^e > 5^e * 2^64], i.e. [(26/5)^e > 2^64].  Since
    [log2(26/5) = log2(5.2) ~ 2.3785], we need [e > 64 / 2.3785 ~ 26.91], so [e >= 27] active boxes.
    With [B = 2] active boxes per round pair, [e = 2 * floor(R/2)]; [e >= 27] needs
    [floor(R/2) >= 14], i.e. [R >= 28].  At [R = 28] the exponent is [e = 2 * 14 = 28 >= 27], so the
    bound is [(5/26)^28].

    We MACHINE-CHECK the decisive integer inequality [26^28 > 5^28 * 2^64] by [vm_compute] — this
    is the load-bearing number, pinned so it cannot drift.  (Equivalently [5^28 * 2^64 < 26^28].) *)

(** The threshold inequality, pinned by computation: at exponent [e = 28] the single-trail ceiling
    [(5/26)^28] is strictly below [2^-64].  [5^28 * 2^64 < 26^28]. *)
Theorem glacis2_trail_below_2pow64 :
  5 ^ 28 * 2 ^ 64 < 26 ^ 28.
Proof. vm_compute. reflexivity. Qed.

(** [28 = 2 * 14 = B * floor(R/2)] at [B = 2], [R = 28]: 28 rounds suffice.  We also pin that
    [R = 27] (an odd round count) already gives [floor(27/2) = 13] pairs, exponent [26], which is
    NOT yet enough ([(5/26)^26 >= 2^-64]): [5^26 * 2^64 >= 26^26].  So the honest minimum EVEN-pair
    count is [floor(R/2) >= 14], first reached at [R = 28].  (At [R = 27] the exponent is 26 and the
    bound is just above the target; the wide-trail count rounds down odd rounds.) *)
Theorem glacis2_27_rounds_not_yet :
  26 ^ 26 <= 5 ^ 26 * 2 ^ 64.
Proof. vm_compute. intro Hcontra. discriminate. Qed.

(** The packaged concrete statement: for the Glacis-2 parameters [du = 5], [m = 26], branch [B = 2],
    at [R = 28] rounds, EVERY valid single differential trail has probability at most [(5/26)^28],
    and [(5/26)^28 < 2^-64].  Composes the general bound with the pinned threshold. *)
Theorem glacis2_28_rounds_trail_bound :
  forall t, valid_trail 2 28 t ->
    (* the trail's probability fraction [du^N/m^N] is bounded by the ceiling [(5/26)^28]... *)
    trail_num 5 t * 26 ^ Z.of_nat (2 * Nat.div 28 2)
      <= 5 ^ Z.of_nat (2 * Nat.div 28 2) * trail_den 26 t
    (* ...and that ceiling is below 2^-64, i.e. 5^28 * 2^64 < 26^28. *)
    /\ 5 ^ 28 * 2 ^ 64 < 26 ^ 28.
Proof.
  intros t Hvalid. split.
  - apply glacis2_no_high_prob_trail; [ lia | lia | exact Hvalid ].
  - exact glacis2_trail_below_2pow64.
Qed.

(** ** 6. The LINEAR-trail bound — the analogous single-characteristic ceiling

    The linear analogue of a differential trail is a LINEAR characteristic: a chain of linear
    approximations, one per round, whose total correlation is the product of the per-round
    correlations.  Matsui's piling-up gives the bias/correlation of the chain as the product of the
    per-approximation biases, and the linear branch number lower-bounds the number of active S-boxes
    exactly as in the differential case, so the SAME wide-trail arithmetic applies with [du]
    replaced by the linear analogue.

    We use the affine-predictability proxy [lin_best] (DifferentialCryptanalysis.lin_best): for an
    active S-box, the best single linear approximation is correct on at most [lin_best] of [m]
    inputs — a "linear count" [lb] with [lb <= m], the linear counterpart of [du <= m].  The
    per-active-box factor is [lb/m], and a linear characteristic with [N] active boxes has
    correlation-count fraction [<= (lb/m)^N].  The wide-trail antitonicity is IDENTICAL arithmetic
    ([trail_frac_antitone] is parametric — it never mentions "differential"), so the linear bound is
    the SAME theorem instantiated at [lb] in place of [du].

    HONEST SCOPE (in addition to #1-#3 in the header): [lin_best] is a COUNTING proxy for linear
    predictability, NOT the complex-character Fourier correlation of Z/m (out of scope — see the
    [lin_count] note in DifferentialCryptanalysis.v).  A high [lin_best] still exposes a usable
    linear distinguisher, which is the security-relevant content; but the exact Matsui piling-up
    correlation over Z/26 (needing m-th roots of unity) is not modeled.  As with the differential
    side this bounds a single linear CHARACTERISTIC, not the linear HULL (which sums characteristics,
    the linear analogue of the differential effect). *)

(** The linear single-characteristic bound: SAME wide-trail antitonicity, [du := lb] (the linear
    predictability count).  For [lb <= m] and a valid trail over [R] rounds, the linear
    characteristic's correlation-count fraction [lb^N / m^N] is bounded by [(lb/m)^(B*floor(R/2))]. *)
Theorem glacis2_no_high_corr_linear_trail :
  forall lb m B R t,
    0 <= lb -> lb <= m ->
    valid_trail B R t ->
    trail_num lb t * m ^ Z.of_nat (B * Nat.div R 2)
      <= lb ^ Z.of_nat (B * Nat.div R 2) * trail_den m t.
Proof.
  intros lb m B R t Hlb Hle Hvalid.
  apply glacis2_no_high_prob_trail; assumption.
Qed.

(** Concrete linear number: Glacis' [sbox8] over Z/26 has [lin_best = 16]
    (DiffCryptDemo.sbox8_lin_best, cross-confirmed cas/38_ddt.gp), so [lb = 16], [m = 26],
    [B = 2].  The per-round-pair linear factor is [(16/26)^2].  The linear count decays much more
    slowly than the differential (16/26 ~ 0.615 vs 5/26 ~ 0.192), so many more rounds are needed to
    reach a comparable ceiling; we pin only that the factor is a genuine contraction [16 < 26]
    (so [(16/26)^e] strictly decreases with [e]).  We do NOT here pin a linear round count to a
    [2^-64] target: at [lb = 16, m = 26] that needs [e = ceil(64 / log2(26/16)) = ceil(64/0.7004)
    = 92] active boxes, i.e. [floor(R/2) >= 46], [R >= 92] rounds — recorded honestly but the exact
    threshold [26^92 > 16^92 * 2^64] is a 130-digit comparison we state rather than pin, since the
    [lin_best] proxy (not the true Fourier correlation) makes the precise round count model-
    dependent.  The differential bound above is the fully-pinned headline; the linear bound is
    proven in the same arithmetic and honestly scoped. *)
Theorem glacis2_linear_factor_contracts :
  (16 < 26)%Z.
Proof. lia. Qed.

(** A small pinned linear threshold, to keep the linear side concretely cross-checked (CAS pins the
    same at short exponent): at [e = 4] active boxes the linear ceiling [(16/26)^4] is already below
    [1/2] — [16^4 * 2 < 26^4] — a genuine (if modest) single-characteristic linear guarantee that
    grows with the round count. *)
Theorem glacis2_linear_e4_below_half :
  16 ^ 4 * 2 < 26 ^ 4.
Proof. vm_compute. reflexivity. Qed.
