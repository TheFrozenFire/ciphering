From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Permutation.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.PermutationCipher.
Require Import Ciphering.Substitution.

Open Scope Z_scope.

(** * Glacis: a novel iterated substitution-permutation network (SPN)

    Glacis is the culmination of the corpus: an iterated block cipher assembled from the
    formalized classical primitives and proven correct once, at any round depth, by
    INSTANTIATING the reusable [RocqProofs.CipherTheory] SPN framework (Section [SPNetwork]).
    Where [Nicodemus] was a single SP composite (substitute then transpose), Glacis stacks a
    full keyed SPN round [R] times and inherits round-trip correctness from [spn_roundtrip] —
    the correctness of the whole tower is one induction over the round count, discharged by the
    two per-round obligations [round_inverts] and [round_preserves].

    A Glacis block is a list of [n] residues in [0..25].  One round is the classic
    confusion-then-diffusion sandwich, keyed per round:

    - AddKey (subkey mixing): add the round key [rk i] position-wise, [mshift 26] per symbol.
      This is the [StreamShiftCipher] shift layer, keyed by round and position.
    - S-box (confusion): apply a fixed NONLINEAR keyed alphabet permutation [sbox] to every
      symbol via [Substitution.subst_symbol].  Deliberately nonlinear (not affine), so Glacis
      does NOT inherit Hill's linear-algebra breakability: a linear/affine S-box would let the
      whole tower collapse to a single matrix an attacker could solve from a few known pairs.
    - Diffuse (diffusion): permute the [n] positions by a spreading permutation [diff] via
      [PermutationCipher.apply_perm], so a one-symbol change propagates across the block.

    Decryption runs each round's inverses in reverse order,
    [addkey_inv . sbox_inv . diffuse_inv], and the SPN framework threads them through all [R]
    rounds automatically.

    Cross-confirmed numerically by ciphering/cas/24_glacis.gp (round-trip over random
    blocks/keys/depths, the fixed test vector, and an avalanche probe). *)

Section Glacis.
  Variable n : nat.
  Variable sbox : list nat.   Hypothesis Hsbox : is_perm sbox 26.
  Variable diff : list nat.   Hypothesis Hdiff : is_perm diff n.
  Variable rk : nat -> nat -> Z.

  (** A valid Glacis block: exactly [n] symbols, each a residue in [0..25]. *)
  Definition Pblk (b : list Z) : Prop := length b = n /\ Forall (in_range 26) b.

  (** ** The three layers and their inverses (all over [list Z]). *)

  (** AddKey: position-wise modular add of the round key.  Inverse: modular subtract. *)
  Definition addkey (i : nat) (b : list Z) : list Z :=
    mapi (fun j x => mshift 26 (rk i j) x) b.
  Definition addkey_inv (i : nat) (b : list Z) : list Z :=
    mapi (fun j x => munshift 26 (rk i j) x) b.

  (** S-box: keyed nonlinear alphabet permutation, applied per symbol.  Inverse via [inv_index]. *)
  Definition sbox_enc (b : list Z) : list Z := map (subst_symbol sbox) b.
  Definition sbox_dec (b : list Z) : list Z := map (subst_symbol (inv_index sbox 26)) b.

  (** Diffuse: gather the [n] positions through [diff].  Inverse gathers through [inv_index diff n]. *)
  Definition diffuse (b : list Z) : list Z := apply_perm 0%Z diff b.
  Definition diffuse_inv (b : list Z) : list Z := apply_perm 0%Z (inv_index diff n) b.

  (** ** One Glacis round and its inverse. *)
  Definition glacis_round_enc (i : nat) (b : list Z) : list Z :=
    diffuse (sbox_enc (addkey i b)).
  Definition glacis_round_dec (i : nat) (b : list Z) : list Z :=
    addkey_inv i (sbox_dec (diffuse_inv b)).

  (** ** The full iterated cipher: [R] rounds, via the SPN framework. *)
  Definition glacis_enc (R : nat) := spn_enc glacis_round_enc R.
  Definition glacis_dec (R : nat) := spn_dec glacis_round_dec R.

  (** ** Per-layer facts: each layer keeps a block valid (length [n], residues in [0..25]). *)

  Lemma addkey_length : forall i b, length (addkey i b) = length b.
  Proof. intros i b. unfold addkey. apply mapi_length. Qed.

  Lemma addkey_in_range :
    forall i b, Forall (in_range 26) (addkey i b).
  Proof.
    intros i b. unfold addkey.
    (* [mapi f b] = [mapi_from f 0 b]; each entry is [mshift 26 _ _], which lands in [0..26). *)
    unfold mapi. generalize 0%nat as i0. induction b as [| x xs IH]; intro i0; simpl.
    - apply Forall_nil.
    - apply Forall_cons.
      + apply mshift_in_range. lia.
      + apply IH.
  Qed.

  Lemma sbox_enc_length : forall b, length (sbox_enc b) = length b.
  Proof. intro b. unfold sbox_enc. apply List.length_map. Qed.

  Lemma sbox_enc_in_range :
    forall b, Forall (in_range 26) (sbox_enc b).
  Proof.
    intro b. unfold sbox_enc. apply Forall_map. apply Forall_forall.
    intros x _. unfold subst_symbol, in_range.
    (* [nth _ sbox 0 < 26] because [sbox] is a permutation of [0..25]; then [Z.of_nat] keeps it in range. *)
    pose proof (is_perm_indices_ok sbox 26 Hsbox) as [Hlen Hb].
    assert (Hlt : (nth (Z.to_nat x) sbox 0%nat < 26)%nat).
    { destruct (Nat.lt_ge_cases (Z.to_nat x) 26) as [Hx | Hx].
      - apply Hb. exact Hx.
      - rewrite nth_overflow by lia. lia. }
    lia.
  Qed.

  Lemma diffuse_length :
    forall b, length b = n -> length (diffuse b) = n.
  Proof.
    intros b Hlen. unfold diffuse. rewrite apply_perm_length.
    destruct Hdiff as (Hdl & _ & _). exact Hdl.
  Qed.

  (** Diffusion permutes positions, so every output element is some input element; hence it
      preserves [Forall (in_range 26)].  We use [apply_perm_is_permutation] + [Permutation]. *)
  Lemma diffuse_in_range :
    forall b, length b = n -> Forall (in_range 26) b -> Forall (in_range 26) (diffuse b).
  Proof.
    intros b Hlen Hfa. unfold diffuse.
    (* [apply_perm 0 diff b] is a [Permutation] of [b]; membership transfers, so range does too. *)
    assert (Hperm : Permutation (apply_perm 0%Z diff b) b)
      by (apply (apply_perm_is_permutation 0%Z diff b n); [ exact Hlen | exact Hdiff ]).
    rewrite Forall_forall in Hfa |- *.
    intros y Hy. apply Hfa. apply (Permutation_in _ Hperm). exact Hy.
  Qed.

  (** ** Round obligation 1: [glacis_round_enc i] preserves block validity [Pblk].

      Each of the three layers keeps [length = n] and [Forall (in_range 26)]; we thread the
      intermediate validity through the composition. *)
  Lemma glacis_round_preserves :
    forall i, round_preserves Pblk (glacis_round_enc i).
  Proof.
    intros i b [Hlen Hfa]. unfold glacis_round_enc, Pblk. split.
    - (* length: addkey and sbox_enc preserve length; diffuse sets it to [n]. *)
      apply diffuse_length. rewrite sbox_enc_length, addkey_length. exact Hlen.
    - (* range: sbox_enc always lands in [0..25]; diffuse (a permutation) keeps that. *)
      apply diffuse_in_range.
      + rewrite sbox_enc_length, addkey_length. exact Hlen.
      + apply sbox_enc_in_range.
  Qed.

  (** ** Round obligation 2: [glacis_round_dec i] inverts [glacis_round_enc i] on valid blocks.

      Compose the three cancellations in reverse; each needs its intermediate value valid, which
      the preservation facts supply:
      - [diffuse_inv . diffuse = id] via [perm_index_roundtrip] (needs [length = n]);
      - [sbox_dec . sbox_enc = id] via [Substitution.subst_roundtrip] (needs [Forall in_range]);
      - [addkey_inv . addkey = id] via [mshift_correct] pointwise (needs [Forall in_range]). *)
  Lemma glacis_round_inverts :
    forall i, round_inverts Pblk (glacis_round_enc i) (glacis_round_dec i).
  Proof.
    intros i b [Hlen Hfa].
    unfold glacis_round_enc, glacis_round_dec.
    (* Step 1: undo diffusion.  [diffuse_inv (diffuse (addkey-then-sbox block)) = that block]. *)
    assert (Hlen_sa : length (sbox_enc (addkey i b)) = n)
      by (rewrite sbox_enc_length, addkey_length; exact Hlen).
    unfold diffuse, diffuse_inv.
    rewrite (perm_index_roundtrip 0%Z diff (sbox_enc (addkey i b)) n Hlen_sa Hdiff).
    (* Step 2: undo the S-box.  [sbox_dec (sbox_enc (addkey block)) = addkey block], which is
       exactly [Substitution.subst_roundtrip] once the two [map]s are folded to [subst_enc]/[subst_dec]. *)
    assert (Hsub : sbox_dec (sbox_enc (addkey i b)) = addkey i b).
    { unfold sbox_dec, sbox_enc.
      change (map (subst_symbol sbox) (addkey i b)) with (subst_enc sbox (addkey i b)).
      change (map (subst_symbol (inv_index sbox 26)) (subst_enc sbox (addkey i b)))
        with (subst_dec sbox (subst_enc sbox (addkey i b))).
      apply subst_roundtrip; [ exact Hsbox | apply addkey_in_range ]. }
    rewrite Hsub.
    (* Step 3: undo AddKey pointwise via [mshift_correct]. *)
    unfold addkey, addkey_inv, mapi.
    apply (mapi_from_pointwise_inverse (in_range 26)
             (fun j x => mshift 26 (rk i j) x)
             (fun j x => munshift 26 (rk i j) x) b 0).
    + intros j x Hx. apply mshift_correct. exact Hx.
    + exact Hfa.
  Qed.

  (** ** Headline: decrypt inverts encrypt at ANY round depth [R].

      One instantiation of the framework's [spn_roundtrip] with the two per-round obligations —
      the whole [R]-round tower's correctness is inherited from a single induction over [R]. *)
  Theorem glacis_roundtrip :
    forall R b, Pblk b -> glacis_dec R (glacis_enc R b) = b.
  Proof.
    intros R b Hb. unfold glacis_dec, glacis_enc.
    apply (spn_roundtrip Pblk glacis_round_enc glacis_round_dec
             glacis_round_inverts glacis_round_preserves R b Hb).
  Qed.

  (** ** Encryption is injective on valid blocks (no two plaintexts collide). *)
  Theorem glacis_enc_injective :
    forall R b1 b2, Pblk b1 -> Pblk b2 ->
      glacis_enc R b1 = glacis_enc R b2 -> b1 = b2.
  Proof.
    intros R b1 b2 Hb1 Hb2 Henc.
    rewrite <- (glacis_roundtrip R b1 Hb1).
    rewrite <- (glacis_roundtrip R b2 Hb2).
    rewrite Henc. reflexivity.
  Qed.

End Glacis.

(** * A concrete Glacis instance: block width [n = 8]. *)

(** ** A concrete NONLINEAR keyed S-box: a scrambled permutation of [0..25].

    This is deliberately NOT affine — there is no pair [(a,b)] with [sbox8 x = (a*x+b) mod 26]
    for all [x] (verified exhaustively in ciphering/cas/24_glacis.gp).  A linear/affine S-box
    would let the entire round tower collapse to a single affine map an attacker could recover
    from a handful of known plaintext/ciphertext pairs (Hill's weakness); the scramble blocks
    that algebraic shortcut. *)
Definition sbox8 : list nat :=
  [7; 19; 2; 25; 11; 0; 17; 9; 22; 4; 14; 1; 20; 13; 6; 24; 3; 15; 8; 23; 10; 21; 5; 18; 12; 16]%nat.

Theorem sbox8_is_perm : is_perm sbox8 26.
Proof.
  unfold is_perm, sbox8. split; [| split].
  - reflexivity.
  - repeat (apply NoDup_cons;
      [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. do 26 (destruct j as [| j]; [ simpl; tauto |]). lia.
Qed.

(** ** A full-diffusion position permutation of [0..7] that spreads across the block. *)
Definition diff8 : list nat := [3; 7; 0; 5; 1; 6; 2; 4]%nat.

Theorem diff8_is_perm : is_perm diff8 8.
Proof.
  unfold is_perm, diff8. split; [| split].
  - reflexivity.
  - repeat (apply NoDup_cons;
      [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. do 8 (destruct j as [| j]; [ simpl; tauto |]). lia.
Qed.

(** ** A concrete round-key schedule: [rk8 i j = (7*i + 3*j + 1) mod 26]. *)
Definition rk8 (i j : nat) : Z := ((7 * Z.of_nat i + 3 * Z.of_nat j + 1) mod 26)%Z.

(** The instantiated 8-symbol cipher.  [glacis_enc] does not mention [n]; [glacis_dec]'s inverse
    diffusion does, so it carries the block width [8]. *)
Definition glacis8_enc (R : nat) := glacis_enc sbox8 diff8 rk8 R.
Definition glacis8_dec (R : nat) := glacis_dec 8%nat sbox8 diff8 rk8 R.

(** ** A pinned test vector at depth [R = 4].

    Plaintext HELLOWRD = [7;4;11;11;14;22;17;3] (an 8-symbol block).  Encrypting for 4 rounds
    yields the ciphertext below (cross-checked in ciphering/cas/24_glacis.gp). *)
Definition glacis8_pt : list Z := [7; 4; 11; 11; 14; 22; 17; 3]%Z.

Theorem glacis8_test_vector :
  glacis8_enc 4 glacis8_pt = [20; 19; 20; 17; 20; 12; 0; 7]%Z.
Proof. vm_compute. reflexivity. Qed.

(** Round-trip on the concrete vector, by [vm_compute] (pins the same case CAS checks). *)
Theorem glacis8_roundtrip_test :
  glacis8_dec 4 (glacis8_enc 4 glacis8_pt) = glacis8_pt.
Proof. vm_compute. reflexivity. Qed.

(** The concrete instance satisfies the block predicate, so the general [glacis_roundtrip]
    applies to it at every depth (not only the pinned [R = 4]). *)
Theorem glacis8_pt_valid : Pblk 8%nat glacis8_pt.
Proof.
  unfold Pblk, glacis8_pt. split.
  - reflexivity.
  - repeat (apply Forall_cons; [ unfold in_range; lia |]). apply Forall_nil.
Qed.

Theorem glacis8_roundtrip :
  forall R, glacis8_dec R (glacis8_enc R glacis8_pt) = glacis8_pt.
Proof.
  intro R. unfold glacis8_dec, glacis8_enc.
  apply (glacis_roundtrip 8%nat sbox8 sbox8_is_perm diff8 diff8_is_perm rk8 R glacis8_pt
           glacis8_pt_valid).
Qed.
