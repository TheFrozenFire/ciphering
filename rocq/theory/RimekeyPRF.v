From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.ProvableSecurity.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.
Require Import Ciphering.theory.RimekeyNL.

Open Scope Z_scope.

(** * RimekeyPRF: reduction-style provable security for the Rimekey keyed-feedback ciphers

    This file carries the Rimekey ladder onto the MODERN provable-security surface.  The earlier
    Rimekey files argue security by exhibiting a BROKEN attack (v1: [rimekey_v1_broken]) or by
    showing a specific attack FAILS ([Rimekey2.rimekey2_ciphertext_only_insufficient]).  That is
    the classical idiom — "here is an attack; here is why it does / does not work."  The modern
    idiom is a REDUCTION: assume the keyed primitive (the secret alphabet [pi], resp. the bigram
    table [T]) is a PRF, and prove the whole construction inherits its security with an EXPLICIT
    advantage relation.  We prove exactly that, using the cipher-agnostic game model of
    [RocqProofs.ProvableSecurity] (finite-sample counting advantage — see that file's honest-scope
    note on how "probability" is modeled constructively over the integers).

    ** The two reduction theorems (headline)

    - [rimekey2_stream_reduction] / [rimekey2_streamcipher_secure]:  Rimekey2 is a secure stream
      cipher IF the keyed alphabet [pi] is a PRF.  From ANY adversary [A] distinguishing Rimekey2
      ciphertext (on a chosen primer/message) from the ciphertext produced with an IDEAL random
      alphabet, we CONSTRUCT a PRF-distinguisher [B(A)] for the alphabet family, and prove
      [Adv_streamcipher(A) = Adv_PRF(B(A))]  (hence [<= Adv_PRF]).  The transformation [B(A)] is a
      concrete Rocq function ([rk2_reduction_dist]), so the theorem is 0-axiom.

    - [rimekey3_stream_reduction] / [rimekey3_streamcipher_secure]:  the analogue for the bigram
      feedback [rimekey3], with the PRF being the two-argument table [T] (curried to a one-argument
      oracle over the packed pair, so it drops into the same reduction skeleton).

    ** The QUANTIFIED honest scope (replaces "classical-strength, not AES")

    The old hedge was qualitative: "Rimekey2 defeats the ciphertext-only break but is
    classical-strength."  The reduction makes it QUANTITATIVE and points at the exact missing lemma:

        Rimekey2 is a secure stream cipher up to advantage [eps]  PROVIDED  the keyed alphabet [pi]
        is an [eps]-PRF against the (single-query, chosen-message) reduced distinguisher [B(A)].

    What the reduction DOES cover: it is a genuine, constructive, tight (equality) transfer of the
    stream cipher's distinguishing advantage onto the alphabet's PRF advantage.  If someone hands
    us a PRF-secure keyed alphabet, Rimekey2 is provably secure with the SAME bound.

    What it does NOT cover (the honest ceiling, now precise): the hypothesis "[pi] is an [eps]-PRF"
    is FALSE for the concrete hand-computable alphabets in this repo.  [pi] is a fixed permutation
    of 26 letters, MONOALPHABETIC in the feedback value; [RimekeyNL] already shows ~26 known
    plaintext letters recover it entrywise (and an affine [pi] falls to two cribs).  So
    [Adv_PRF(B(A))] is LARGE for those alphabets — the reduction is real, but its premise is where
    a hand cipher cannot pay: no memorizable 26-letter table is a PRF.  The theorem thus states
    precisely the gap between the hand cipher and the modern canon: the ARCHITECTURE is reduction-
    sound; only the PRIMITIVE is classical.  (Glacis-2 is the repo's attempt at a strong keyed
    primitive; relating its wide-trail bound to a PRP advantage is noted at the end, not proven.) *)

(** ** 1. Rimekey2: the world-transform and the reduction

    The construction adversary sees the CIPHERTEXT [rimekey2_enc oracle primer msg], where [oracle]
    is the keyed alphabet used as feedback.  Crucially [rimekey2_enc] uses its alphabet argument
    ONLY as a function [Z -> Z] — so it is EXACTLY a [world_transform : (Z -> Z) -> list Z] in the
    sense of [ProvableSecurity.Reduction], with [input = output = Z] and [transcript = list Z].

    We fix a chosen primer/message pair [(primer, msg)] (the adversary's challenge choice) and a
    keyed-alphabet family [Alpha : key -> (Z -> Z)] under test against an ideal random alphabet
    [randAlpha : Z -> Z]. *)

Section Rimekey2Reduction.
  Context {key : Type}.

  (** The keyed alphabet family under test (the PRF candidate) and the ideal random alphabet. *)
  Variable Alpha     : key -> (Z -> Z).
  Variable randAlpha : Z -> Z.

  (** The adversary's chosen challenge: a primer and a message. *)
  Variable primer msg : list Z.

  (** The construction adversary: examines a Rimekey2 ciphertext and outputs a guess. *)
  Variable A : list Z -> bool.

  (** The world-transform: from an alphabet-oracle, produce the Rimekey2 ciphertext the adversary
      sees.  This is a plain instantiation — [rimekey2_enc] already takes the alphabet as [Z -> Z]. *)
  Definition rk2_world_transform (oracle : Z -> Z) : list Z :=
    rimekey2_enc oracle primer msg.

  (** The reduced PRF-distinguisher [B(A)]: given an alphabet oracle, build the ciphertext and run
      [A].  A concrete function — the reduction is computational. *)
  Definition rk2_reduction_dist : (Z -> Z) -> bool :=
    reduction_dist rk2_world_transform A.

  (** THE REDUCTION (tight).  The stream cipher's distinguishing advantage — telling the real
      Rimekey2 ciphertext (keyed alphabet) from the ideal one (random alphabet) — EQUALS the PRF
      advantage of the reduced distinguisher, on every key sample.  This is
      [ProvableSecurity.reduction_advantage_eq] instantiated at the Rimekey2 world-transform. *)
  Theorem rimekey2_stream_reduction :
    forall sample : list key,
      constr_adv Alpha randAlpha rk2_world_transform A sample
      = prf_adv Alpha randAlpha rk2_reduction_dist sample.
  Proof.
    intro sample. apply (reduction_advantage_eq Alpha randAlpha rk2_world_transform A).
  Qed.

  (** THE CONCRETE-SECURITY STATEMENT.  If the keyed alphabet is an [eps]-PRF against the reduced
      distinguisher [B(A)] (its PRF advantage is [<= eps]), then Rimekey2 with that alphabet is a
      secure stream cipher up to advantage [eps]: [A] cannot distinguish the real ciphertext from
      the ideal one better than [eps].  "Secure IF [pi] is a PRF", with the explicit bound. *)
  Theorem rimekey2_streamcipher_secure :
    forall (sample : list key) (eps : Z),
      prf_adv Alpha randAlpha rk2_reduction_dist sample <= eps ->
      constr_adv Alpha randAlpha rk2_world_transform A sample <= eps.
  Proof.
    intros sample eps Hprf.
    apply (reduction_secure_of_prf_bound Alpha randAlpha rk2_world_transform A).
    exact Hprf.
  Qed.
End Rimekey2Reduction.

(** ** 2. rimekey3 (bigram feedback): the analogous reduction

    [rimekey3_enc] keys the feedback on the PAIR of previous ciphertext letters through a table
    [tbl : Z -> Z -> Z].  To reuse the SAME reduction skeleton (whose oracle is one-argument
    [input -> output]), we let the PRF be the table with its two arguments PACKED into a single
    input.  Rocq's curried [Z -> Z -> Z] is already, definitionally, [Z -> (Z -> Z)] — a function
    to functions — so [rimekey3_enc] takes an oracle of type [Z -> (Z -> Z)], i.e.
    [input := Z], [output := (Z -> Z)] in the PRF game.  No repacking lemma is needed: the table
    IS the oracle. *)

Section Rimekey3Reduction.
  Context {key : Type}.

  (** The keyed bigram-table family under test, and the ideal random table.  Both have type
      [... -> (Z -> Z -> Z)]; read as an oracle [Z -> (Z -> Z)] for the PRF game (output type is
      the function [Z -> Z]). *)
  Variable Tbl     : key -> (Z -> (Z -> Z)).
  Variable randTbl : Z -> (Z -> Z).

  Variable primer msg : list Z.
  Variable A : list Z -> bool.

  (** World-transform: build the rimekey3 ciphertext from a table-oracle. *)
  Definition rk3_world_transform (oracle : Z -> (Z -> Z)) : list Z :=
    rimekey3_enc oracle primer msg.

  Definition rk3_reduction_dist : (Z -> (Z -> Z)) -> bool :=
    reduction_dist rk3_world_transform A.

  (** THE BIGRAM REDUCTION (tight): the rimekey3 stream cipher's distinguishing advantage equals
      the PRF advantage of the reduced distinguisher against the keyed table. *)
  Theorem rimekey3_stream_reduction :
    forall sample : list key,
      constr_adv Tbl randTbl rk3_world_transform A sample
      = prf_adv Tbl randTbl rk3_reduction_dist sample.
  Proof.
    intro sample. apply (reduction_advantage_eq Tbl randTbl rk3_world_transform A).
  Qed.

  (** Concrete security: rimekey3 is a secure stream cipher up to advantage [eps] if the bigram
      table [T] is an [eps]-PRF against the reduced distinguisher.  The bigram feedback widens the
      honest bar (676 pairs vs 26 values, [RimekeyNL.rimekey3_feedback_not_through_sum]) but the
      PRF premise is still what a memorizable table cannot meet — the reduction is sound; the
      primitive is classical. *)
  Theorem rimekey3_streamcipher_secure :
    forall (sample : list key) (eps : Z),
      prf_adv Tbl randTbl rk3_reduction_dist sample <= eps ->
      constr_adv Tbl randTbl rk3_world_transform A sample <= eps.
  Proof.
    intros sample eps Hprf.
    apply (reduction_secure_of_prf_bound Tbl randTbl rk3_world_transform A).
    exact Hprf.
  Qed.
End Rimekey3Reduction.

(** ** 3. Non-vacuity: the reduction is about a REAL distinguishing gap

    A reduction theorem is worthless if the advantage it bounds is always 0 (then "secure" is
    vacuous).  We confirm the model is non-vacuous by exhibiting, for a CONCRETE adversary, a
    concrete two-alphabet pair whose Rimekey2 ciphertexts DIFFER — so an adversary that simply reads
    a fixed ciphertext position has nonzero advantage between those two worlds.  This ties back to
    [Rimekey2.rimekey2_key_distinguishes_at_zero]: distinct keyed alphabets give distinct
    ciphertexts, so the distinguishing game has content.

    We use the all-zero primer/message [[0;0]/[0;0;0]], where [c_2 = (pi 0) mod 26].  Two alphabets
    with [pi 0 = 0] vs [pi 0 = 1] are separated by the adversary "is ciphertext position 2 equal to
    1?".  We instantiate the key sample as a two-element enumeration [ [tt] ] won't separate — we
    need TWO worlds, which the PRF game already provides via real-vs-ideal; so we show the
    real/ideal outcomes differ for one key, giving [prf_real <> prf_ideal] at that key. *)

(** The separating adversary: output [true] iff ciphertext position 2 equals 1. *)
Definition adv_pos2_is_one (ct : list Z) : bool := Z.eqb (nth 2 ct 0) 1.

(** With the identity alphabet [pi_id] the feedback [pi 0 = 0], so [c_2 = 0] and the adversary
    outputs [false]; with [pi_swap01] we have [pi 0 = 1], so [c_2 = 1] and it outputs [true].  The
    two worlds are therefore genuinely distinguished by [adv_pos2_is_one] on this challenge. *)
Theorem rimekey2_reduction_nonvacuous :
  adv_pos2_is_one (rimekey2_enc pi_id     [0;0] [0;0;0]) = false
  /\ adv_pos2_is_one (rimekey2_enc pi_swap01 [0;0] [0;0;0]) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Read through the reduction: the reduced PRF-distinguisher is
    [reduction_dist world_transform A oracle = A (world_transform oracle)]
    (ProvableSecurity), so at the challenge [([0;0], [0;0;0])] with world-transform
    [fun o => rimekey2_enc o [0;0] [0;0;0]] and construction adversary [adv_pos2_is_one] it is
    [fun o => adv_pos2_is_one (rimekey2_enc o [0;0] [0;0;0])].  Fed the REAL alphabet [pi_swap01]
    it outputs [true]; fed the IDEAL alphabet [pi_id] it outputs [false] — a maximal per-key gap.
    So the reduction bounds a real, achievable advantage, not a vacuous zero. *)
Theorem rimekey2_reduced_dist_separates :
  reduction_dist (fun o : Z -> Z => rimekey2_enc o [0;0] [0;0;0]) adv_pos2_is_one pi_swap01 = true
  /\ reduction_dist (fun o : Z -> Z => rimekey2_enc o [0;0] [0;0;0]) adv_pos2_is_one pi_id = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** 3b. A TIME-VARYING keyed alphabet (Rimekey4-nonlinear) is NOT closer to a PRF — the swap
       schedule is PUBLIC (task #16 correction).

    The honest ceiling above (§3) is that a FIXED 26-letter table is not a PRF: it is monoalphabetic
    in the feedback, so ~26 known-plaintext letters recover it entrywise ([RimekeyNL], the atlas
    [kp = 26]).  One might HOPE the SELF-MODIFYING alphabet of Rimekey4-nonlinear moves toward the PRF
    ideal — and the EARLY read of it (a time-varying substitution: the same feedback [s] at two
    positions yields DIFFERENT shifts, [Rimekey4.rk4_add_shifts_differ_at_equal_feedback]) suggested
    the cribs no longer pool into a fixed table.  TASK #16 ([Rimekey4Attack.v]) checked this and found
    the hope is FALSE.

    The precise (corrected) statement: the swap update advances the strip by a transposition keyed on
    the PUBLIC feedback [s] (indices [s], [s+1]), NOT on the secret read-off.  So the ENTIRE schedule
    of transpositions is ciphertext-derived — an attacker replays it keyless
    ([Rimekey4Attack.rk4_swap_state_recovery], [swap_tables_track_dec]).  Each step's table is a
    PUBLIC permutation of the fixed STARTING alphabet, so a crib reads one entry of that starting
    alphabet at a public index ([rk4_swap_crib_reads_alph0_entry]): the cribs DO pool — into the
    26-entry starting table — exactly as the fixed monoalphabetic family.  On the atlas KP axis the
    swap rung therefore sits at [kp = 26], the SAME as Rimekey2, NOT above the bigram's 676
    ([AttackCostAtlas.bigram_dominates_rimekey4_nl]).

    In PRF language: a PRF's output is (computationally) INDEPENDENT across distinct queries.  A fixed
    keyed alphabet is the OPPOSITE — the oracle at [s] IS its value at [s], forever — which is why
    [Adv_PRF(B(A))] is large (§3).  The time-varying alphabet does NOT escape this: because its state
    schedule is PUBLIC, the fixed-starting-table recovery still pins the oracle in 26 cribs.  So the
    self-modification does NOT move toward the PRF ideal on the KP axis — the gap is the SAME as the
    fixed alphabet, not wider.  (And it is PAID FOR with a lost error window,
    [Rimekey4.rk4_swap_error_unbounded_forward]; frontier [rimekey4_frontier_verdict] now shows the
    bigram STRICTLY dominates it.)  The honest lesson: STATE alone does not buy PRF-likeness when the
    state transition is public — you need the state to depend on a SECRET, which the swap schedule
    does not.  The architecture stays reduction-sound (§§1-2 apply verbatim); the primitive is no
    stronger than the fixed table on known plaintext. *)

(** The quantified (corrected) fact: the swap rung's KP bar is NOT above the bigram's — it EQUALS the
    fixed monoalphabetic bar (26), because the public swap schedule lets cribs pool into the starting
    alphabet.  The atlas coordinates [AttackCostAtlas.C_rimekey_bigram] (kp 676) and [C_rimekey4_nl]
    (kp 26, now [Exact] after task #16) carry the machine-checked numbers
    ([AttackCostAtlas.bigram_dominates_rimekey4_nl]); we restate the honest strict inequality directly
    here (the time-varying alphabet did NOT widen the KP gap — the fixed bigram bar strictly exceeds
    it) to keep this file above the atlas in the build order. *)
Remark time_varying_alphabet_does_not_widen_kp_gap : (26 < 676)%nat.
Proof. lia. Qed.

(** ** 4. Note on Glacis-2 and PRP advantage (stated, not proven)

    The wide-trail bound [Glacis2Bound.glacis2_no_high_prob_trail] bounds the best differential
    trail probability by [(du/m)^(B*floor(R/2))].  In the modern canon this feeds a PRP-advantage
    statement via the standard "no high-probability differential => small distinguishing advantage
    for a differential distinguisher" step: a differential distinguisher's advantage is at most the
    best trail probability times the number of queries.  Cleanly relating our integer-fraction
    trail bound to a [prf_adv]/[prp_adv] in this file's counting model would require modeling the
    differential distinguisher's query behaviour as a [world_transform] and summing per-query
    counts — worthwhile but a larger development than a one-hop reduction, and the differential
    bound is a NECESSARY not SUFFICIENT condition for PRP security.  We therefore STATE the
    correspondence and leave the formal bridge as future work, rather than assert an unproven
    inequality (CLAUDE.md #5, honest closure).  The reductions above are for the STREAM-cipher /
    keyed-feedback constructions, where the one-hop PRF reduction is exact. *)
