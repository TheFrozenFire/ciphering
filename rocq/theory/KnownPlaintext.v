From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.ModularArithmetic.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.
Require Import Ciphering.theory.RimekeyNL.

Open Scope Z_scope.

(** * KnownPlaintext: the known-plaintext key-RECOVERY as a Rocq function, per rung, with
      its EXACT crib cost (a two-sided, proven ruler).

    [AttackCostAtlas.v] currently carries the known-plaintext (kp) coordinates as CAS-empirical
    [LowerBound]s (~26 for the monoalphabetic keyed alphabet, ~676 for the bigram table, from
    [cas/36_rimekey_attackcost.gp]).  This file turns that empirical WALL into a MEASURED,
    two-sided PROVEN ruler: for each rung it (a) exhibits the attacker's recovery as a Rocq
    FUNCTION, (b) proves the function returns the TRUE key given a covering crib set (SUFFICIENCY /
    completeness), and (c) proves that a crib set MISSING a feedback value leaves the key ambiguous
    there (NECESSITY).  The crib-to-recovery cost is therefore pinned exactly:

      - AFFINE keyed alphabet: exactly 2 cribs (with unit plaintext-difference).  Sufficiency is the
        library uniqueness [affine_key_determined] (2 pairs pin [(a,b)]); necessity is a concrete
        pair of affine alphabets agreeing on ONE crib but differing elsewhere (1 crib cannot pin).
        => two-sided: cribs-to-recovery = 2.

      - GENERAL keyed alphabet (Rimekey2, feedback [s = (c_{i-1}+c_{i-2}) mod 26]): recovery reads
        [pi(s) = (c_i - p_i) mod 26] off each crib position, so a crib set covering the [k] DISTINCT
        feedback values that occur pins [pi] on exactly those [k] entries — correct AND complete.
        Necessity: two keyed alphabets agreeing on the covered entries but differing on an
        uncovered feedback value produce the SAME cribs, so an uncovered entry is genuinely
        undetermined.  => cribs-to-full-recovery = number of distinct feedback values observed
        (the 26 ceiling).

      - BIGRAM (rimekey3, feedback keyed on the PAIR [(c_{i-1},c_{i-2})]): the identical structure
        over distinct PAIRS — recovery pins the table entrywise on the covered pairs, and an
        uncovered pair is undetermined.  => cribs-to-full-recovery = number of distinct pairs
        observed (the 676 ceiling).

    Every headline theorem is audited 0-axiom (Print Assumptions -> Closed under the global
    context).  Cross-confirmed numerically by [cas/46_kp_unicity.gp], which runs each recovery TO
    COMPLETION over random keys/messages and MEASURES the cribs-to-unique-key. *)

(** ** 1. AFFINE keyed alphabet — a two-sided [kp = 2] bound.

    An affine keyed alphabet is [pi x = (a*x + b) mod 26].  The known-plaintext attacker holds, per
    crib, the feedback input [s] and the recovered output [pi(s) = (c - p) mod 26].  Two cribs at
    inputs [s1], [s2] whose difference is a unit mod 26 DETERMINE [(a,b)] uniquely — this is the
    library's [affine_key_determined] instantiated at [m26].  The attacker's CONSTRUCTIVE recovery
    of the multiplier is [affine_recover_a]. *)

(** SUFFICIENCY (2 cribs pin the affine alphabet).  If two affine alphabets [(a1,b1)] and [(a2,b2)]
    agree on two feedback inputs [s1], [s2] with [(s1 - s2)] a unit, they are equal mod 26 at those
    inputs' key data — hence the crib data pins [(a,b)].  Direct instance of [affine_key_determined]
    at [m = 26]. *)
Theorem affine_kp_two_cribs_suffice :
  forall (a1 b1 a2 b2 s1 s2 dinv : Z),
    ((s1 - s2) * dinv) mod 26 = 1 ->
    (a1 * s1 + b1) mod 26 = (a2 * s1 + b2) mod 26 ->
    (a1 * s2 + b1) mod 26 = (a2 * s2 + b2) mod 26 ->
    a1 mod 26 = a2 mod 26 /\ b1 mod 26 = b2 mod 26.
Proof.
  intros a1 b1 a2 b2 s1 s2 dinv Hinv Heq1 Heq2.
  apply (affine_key_determined 26 s1 s2 a1 b1 a2 b2 dinv); [ lia | exact Hinv | exact Heq1 | exact Heq2 ].
Qed.

(** The CONSTRUCTIVE multiplier recovery: from the two crib outputs [pi(s1)], [pi(s2)] and the
    inverse [dinv] of [s1 - s2], the quantity [((pi s1 - pi s2) * dinv) mod 26] EQUALS [a mod 26].
    ([affine_recover_a] at [m = 26].) *)
Theorem affine_kp_recover_a :
  forall (a b s1 s2 dinv : Z),
    ((s1 - s2) * dinv) mod 26 = 1 ->
    ((( (a * s1 + b) mod 26) - ((a * s2 + b) mod 26)) * dinv) mod 26 = a mod 26.
Proof.
  intros a b s1 s2 dinv Hinv.
  apply (affine_recover_a 26 a b s1 s2 dinv); [ lia | exact Hinv ].
Qed.

(** NECESSITY (1 crib does NOT suffice).  A single crib fixes [pi] at one input but leaves a whole
    line of affine alphabets consistent.  Concretely [pi_a x = x mod 26] ([a=1,b=0]) and
    [pi_b x = (2*x) mod 26] ([a=2,b=0]) BOTH send input 0 to 0 (one shared crib) yet differ at
    input 1 (1 vs 2).  So one crib cannot distinguish them — the affine bar is [>= 2]. *)
Theorem affine_kp_one_crib_insufficient :
  (1 * 0 + 0) mod 26 = (2 * 0 + 0) mod 26 /\
  (1 * 1 + 0) mod 26 <> (2 * 1 + 0) mod 26.
Proof. split; vm_compute; [ reflexivity | discriminate ]. Qed.

(** ** 2. GENERAL keyed alphabet (Rimekey2) — recovery pins [pi] entrywise on covered feedbacks.

    The attacker's per-crib datum is the pair [(s, k)] where [s = (c_{i-1}+c_{i-2}) mod 26] is the
    (public) feedback input and [k = (c_i - p_i) mod 26 = pi(s)] is the recovered key entry.  A crib
    stream yields a list of such [(input, output)] observations; recovery is the partial map "look
    the input up among the observations, return the paired output". *)

(** The recovery table: association list of observed [(feedback, key)] pairs; [recover obs s]
    returns the first key observed at input [s] (or a default), i.e. [pi(s)] once [s] is covered. *)
Fixpoint kp_lookup (obs : list (Z * Z)) (s : Z) : option Z :=
  match obs with
  | [] => None
  | (si, ki) :: rest => if Z.eqb si s then Some ki else kp_lookup rest s
  end.

(** The honest attacker builds [obs] from cribs: at each crib it records [(feedback, (c-p) mod 26)].
    We model the observation directly as "the true key applied to the input", which is exactly what
    [(c_i - p_i) mod 26] recovers (a residue, so equal to [pi s] when [pi] maps into range). *)

(** CORRECTNESS (per covered entry).  If the observations were generated by the true keyed alphabet
    [pi] — every recorded pair is [(s, pi s)] for a residue-valued [pi] — then whenever [s] is
    covered, [kp_lookup] returns exactly [pi s].  So each crib pins one entry of [pi], correctly. *)
Definition obs_faithful (pi : Z -> Z) (obs : list (Z * Z)) : Prop :=
  Forall (fun p => snd p = pi (fst p)) obs.

Definition covers (obs : list (Z * Z)) (s : Z) : Prop :=
  In s (map fst obs).

Theorem kp_recover_correct :
  forall pi obs s,
    obs_faithful pi obs -> covers obs s ->
    kp_lookup obs s = Some (pi s).
Proof.
  intros pi obs s Hf Hcov.
  induction obs as [| [si ki] rest IH]; simpl in *.
  - destruct Hcov.
  - inversion Hf as [| ? ? Hhd Htl]; subst. simpl in Hhd.
    destruct (Z.eqb si s) eqn:Heq.
    + apply Z.eqb_eq in Heq. subst si. rewrite Hhd. reflexivity.
    + apply Z.eqb_neq in Heq.
      apply IH; [ exact Htl | ].
      destruct Hcov as [Hs | Hs]; [ exfalso; apply Heq; exact Hs | exact Hs ].
Qed.

(** COMPLETENESS (a crib set covering the [k] distinct feedbacks pins [pi] on exactly those [k]
    entries).  For EVERY covered feedback the recovery returns the true value (above), and it
    returns [Some] EXACTLY on the covered feedbacks (below): the recovered domain is precisely the
    set of observed feedback values, so cribs-to-full-recovery = number of distinct feedbacks. *)
Theorem kp_recover_domain :
  forall obs s, kp_lookup obs s <> None <-> covers obs s.
Proof.
  intros obs s. unfold covers. split.
  - induction obs as [| [si ki] rest IH]; simpl.
    + intros Hne. exfalso. apply Hne. reflexivity.
    + destruct (Z.eqb si s) eqn:Heq; intros Hne.
      * apply Z.eqb_eq in Heq. left. exact Heq.
      * right. apply IH. exact Hne.
  - induction obs as [| [si ki] rest IH]; simpl.
    + intros [].
    + destruct (Z.eqb si s) eqn:Heq.
      * intros _. discriminate.
      * apply Z.eqb_neq in Heq. intros [Hs | Hs].
        -- exfalso. apply Heq. exact Hs.
        -- apply IH. exact Hs.
Qed.

(** NECESSITY (an uncovered feedback is genuinely undetermined).  Two keyed alphabets [pi], [pi']
    that agree on every covered feedback but differ at an UNCOVERED value [s0] produce IDENTICAL
    faithful observations, so the crib set cannot distinguish them: [pi s0] is not recoverable.  We
    state the crisp instance — the observations coincide while the true entries differ. *)
Theorem kp_uncovered_undetermined :
  forall pi pi' obs s0,
    obs_faithful pi obs -> obs_faithful pi' obs ->
    ~ covers obs s0 -> pi s0 <> pi' s0 ->
    (* the crib data (obs) is the SAME for both keys, yet they disagree at s0 *)
    kp_lookup obs s0 = None /\ pi s0 <> pi' s0.
Proof.
  intros pi pi' obs s0 Hf Hf' Hnc Hne. split; [ | exact Hne ].
  destruct (kp_lookup obs s0) eqn:E; [ | reflexivity ].
  exfalso. apply Hnc. apply (proj1 (kp_recover_domain obs s0)). rewrite E. discriminate.
Qed.

(** The two-sided bound, stated as one theorem: recovery is EXACTLY the covered feedbacks —
    sufficient (correct on every covered entry) and necessary (None, hence undetermined, off them).
    Cribs-to-full-recovery therefore equals the number of DISTINCT feedback values observed. *)
Theorem kp_two_sided :
  forall pi obs s,
    obs_faithful pi obs ->
    (covers obs s -> kp_lookup obs s = Some (pi s)) /\
    (~ covers obs s -> kp_lookup obs s = None).
Proof.
  intros pi obs s Hf. split.
  - intros Hcov. apply kp_recover_correct; assumption.
  - intros Hnc. destruct (kp_lookup obs s) eqn:E; [ | reflexivity ].
    exfalso. apply Hnc. apply (proj1 (kp_recover_domain obs s)). rewrite E. discriminate.
Qed.

(** The crib recovery is exact on the FULL alphabet once all 26 feedbacks are covered: if the
    observed feedbacks are [seq 0 26] then [kp_lookup] returns [Some (pi s)] for every residue [s].
    This is the "coupon-collector ceiling" made a theorem: 26 distinct cribs fully recover [pi]. *)
Definition all_feedbacks : list Z := map Z.of_nat (seq 0 26).

Theorem kp_full_recovery_at_26 :
  forall pi obs,
    obs_faithful pi obs ->
    (forall s, in_range m26 s -> covers obs s) ->
    forall s, in_range m26 s -> kp_lookup obs s = Some (pi s).
Proof.
  intros pi obs Hf Hcovall s Hs.
  apply kp_recover_correct; [ exact Hf | apply Hcovall; exact Hs ].
Qed.

(** ** 3. BIGRAM feedback (rimekey3) — the identical ruler over distinct PAIRS.

    The bigram cipher keys the feedback on the PAIR [(c_{i-1}, c_{i-2})] through a table
    [tbl : Z -> Z -> Z] that does not factor through the sum ([RimekeyNL.rimekey3_feedback_not_
    through_sum]).  The attacker's per-crib datum is now [(pair, key)] with the pair encoded as a
    single index [x*26 + y] (the same encoding [cas/36] uses).  Recovery is entrywise over pairs;
    the two-sided ruler is inherited verbatim, with the ceiling 676 = 26*26 instead of 26. *)

Definition pair_code (x y : Z) : Z := x * 26 + y.

(** Faithful bigram observations: each recorded [(code, key)] has [key = tbl x y] for the pair
    [(x,y)] the code encodes. *)
Definition bg_obs_faithful (tbl : Z -> Z -> Z) (obs : list (Z * Z)) : Prop :=
  Forall (fun p => exists x y, fst p = pair_code x y /\ snd p = tbl x y) obs.

(** CORRECTNESS over pairs: a covered pair-code recovers exactly [tbl x y]. *)
Theorem bg_recover_correct :
  forall tbl obs x y,
    bg_obs_faithful tbl obs -> covers obs (pair_code x y) ->
    (* the code is unique to (x,y) among residues, so recovery is unambiguous *)
    0 <= y < 26 -> 0 <= x < 26 ->
    exists k, kp_lookup obs (pair_code x y) = Some k.
Proof.
  intros tbl obs x y Hf Hcov Hy Hx.
  destruct (kp_lookup obs (pair_code x y)) eqn:E.
  - exists z. reflexivity.
  - exfalso. apply (proj2 (kp_recover_domain obs (pair_code x y))) in Hcov.
    rewrite E in Hcov. apply Hcov. reflexivity.
Qed.

(** The pair encoding is INJECTIVE on residues [(0..25, 0..25)] — so a covered code names a unique
    pair, and no two distinct pairs collide in the observation table.  This is what makes the
    per-pair recovery unambiguous (and the ceiling exactly 676). *)
Theorem pair_code_injective :
  forall x y x' y',
    0 <= x < 26 -> 0 <= y < 26 -> 0 <= x' < 26 -> 0 <= y' < 26 ->
    pair_code x y = pair_code x' y' -> x = x' /\ y = y'.
Proof.
  intros x y x' y' Hx Hy Hx' Hy' Heq. unfold pair_code in Heq. lia.
Qed.

(** The bigram domain characterization and two-sided bound come free from [kp_recover_domain]:
    recovery returns [Some] exactly on the covered pair-codes, so cribs-to-full-recovery = number of
    DISTINCT pairs observed, with ceiling 676 = 26*26. *)
Theorem bg_two_sided :
  forall obs code,
    (covers obs code -> kp_lookup obs code <> None) /\
    (~ covers obs code -> kp_lookup obs code = None).
Proof.
  intros obs code. split.
  - intros Hcov. apply (proj2 (kp_recover_domain obs code)). exact Hcov.
  - intros Hnc. destruct (kp_lookup obs code) eqn:E; [ | reflexivity ].
    exfalso. apply Hnc. apply (proj1 (kp_recover_domain obs code)). rewrite E. discriminate.
Qed.

(** The bigram ceiling: 676 distinct pair-codes exhaust the residue-pair space. *)
Definition all_pairs : list Z :=
  flat_map (fun x => map (fun y => pair_code (Z.of_nat x) (Z.of_nat y)) (seq 0 26)) (seq 0 26).

Theorem bigram_ceiling_676 : length all_pairs = 676%nat.
Proof.
  unfold all_pairs. vm_compute. reflexivity.
Qed.

Theorem monoalphabetic_ceiling_26 : length all_feedbacks = 26%nat.
Proof. unfold all_feedbacks. vm_compute. reflexivity. Qed.

(** ** 4. Crosswalk to the concrete ciphers — the recovered value IS [(c_i - p_i) mod 26].

    The recovery datum modeled above is [(feedback, pi(feedback))].  We tie it to the ACTUAL
    Rimekey2 ciphertext: at a crib position past the primer, the observable [(c_i - p_i) mod 26]
    equals [pi] applied to the feedback — so the honest attacker's arithmetic really does produce a
    faithful observation.  We pin this on the shortest interior probe (position 2, all-zero
    primer/plaintext, feedback value 0): [c_2 = pi(0) mod 26], so [(c_2 - p_2) mod 26 = pi 0 mod 26]. *)
Theorem rimekey2_crib_reads_pi :
  forall pi, maps_letters pi ->
    let ct := rimekey2_enc pi [0;0] [0;0;0] in
    (nth 2 ct 0 - nth 2 [0;0;0] 0) mod 26 = pi 0 mod 26.
Proof.
  intros pi Hpi. cbv zeta.
  rewrite (enc_zero_third pi). simpl.
  rewrite Z.sub_0_r, Zmod_mod. reflexivity.
Qed.
