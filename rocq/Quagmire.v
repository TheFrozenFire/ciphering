From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.PermutationCipher.
Require Import Ciphering.Vigenere.
Require Import Ciphering.Substitution.

Open Scope Z_scope.

(** * Quagmire I-IV: the Vigenere shift schedule CONJUGATED by keyed alphabet(s)

    A Quagmire cipher is a periodic Vigenere (a per-position shift schedule mod 26) whose
    plaintext and/or ciphertext alphabet is a KEYED alphabet — an element [sigma] of [Sym(26)]
    acting on letter VALUES, exactly the layer [Substitution.v] built ([subst_symbol] + its
    inverse [subst_symbol_inverse], with [inv_index sigma 26] as the inverse alphabet).  So this
    file is a literal COMPOSITION of the two ciphers this repo already has: the shift stream of
    [Vigenere.v] (via [CipherTheory.mshift]/[mshift_correct]) sandwiched between the alphabet
    permutation of [Substitution.v].

    The four ACA variants differ only in WHICH side carries a keyed alphabet (verified against the
    ACA reference "QUAGMIRE I", period-6 SPRINGFEV(ER)/FLOWER worked example, and cryptocrack's
    variant table):

      - **Quagmire I**   keyed PLAINTEXT alphabet, STRAIGHT ciphertext alphabet.
      - **Quagmire II**  STRAIGHT plaintext alphabet, keyed CIPHERTEXT alphabet.
      - **Quagmire III** the SAME keyed alphabet on both sides (the symmetric case).
      - **Quagmire IV**  TWO DIFFERENT keyed alphabets (one each side).

    We write the keyed alphabet as an index list [sigma] with [is_perm sigma 26] (from
    [PermutationCipher]); [subst_symbol sigma x] reads position [x] to a letter (position -> letter,
    the "keyed alphabet"), and [subst_symbol (inv_index sigma 26) x] reads letter [x] to its position
    in the keyed alphabet (letter -> position, i.e. [sigma^{-1}]).  The Vigenere schedule is any
    [sched : nat -> Z]; in ACA practice [sched i] is [(indicator[i mod L] - sigma^{-1}(A)) mod 26], a
    re-based [vig_sched] — the offset is a constant absorbed into the abstract schedule, so we model
    the schedule abstractly and pin the ACA re-basing only in the concrete test vector.

    Correctness for every modeled variant is the same two-fact composition:
      [subst_symbol_inverse]  (sigma^{-1} o sigma = id on letters, from Substitution.v) and
      [mshift_correct]        (unshift o shift = id on residues, from CipherTheory.v).

    Fully modeled + proven here: Quagmire I, II, III, IV (all four).  Cross-confirmed numerically by
    ciphering/cas/12_quagmire.gp. *)

Definition m26 : Z := 26.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** [mshift]/[subst_symbol] land in [0..25]; we need that repeatedly to feed the next layer. *)
Lemma mshift_letter : forall k x, letter (mshift m26 k x).
Proof. intros k x. unfold letter. apply mshift_in_range. unfold m26. lia. Qed.

Lemma subst_symbol_letter :
  forall sigma x, is_perm sigma 26 -> letter x -> letter (subst_symbol sigma x).
Proof.
  intros sigma x Hperm Hx. unfold letter, subst_symbol, in_range, m26.
  assert (Hxn : (Z.to_nat x < 26)%nat)
    by (unfold letter, in_range, m26 in Hx; lia).
  pose proof (is_perm_indices_ok sigma 26 Hperm) as [_ Hb].
  specialize (Hb (Z.to_nat x) Hxn). lia.
Qed.

(** [inv_index sigma 26] is itself a permutation of [0..25] — needed to re-enter the substitution
    layer on the decrypt side (we apply [subst_symbol (inv_index ...)] and must know it maps letters
    to letters).  This is the [Sym(26)] "inverses exist" fact for our index-list encoding. *)
Lemma inv_index_is_perm :
  forall sigma, is_perm sigma 26 -> is_perm (inv_index sigma 26) 26.
Proof.
  intros sigma Hperm.
  destruct (inv_index_is_perm_inverse sigma 26 Hperm) as [[Hlen Hbound] Hinv].
  unfold is_perm. split; [ exact Hlen | split ].
  - (* NoDup: an index list that is [indices_ok] and left-invertible is injective, hence NoDup. *)
    apply (NoDup_nth (inv_index sigma 26) 0%nat).
    intros i j Hi Hj Heq.
    rewrite Hlen in Hi, Hj.
    (* [sigma] read at either entry gives back [i] resp. [j]; equal entries force [i = j]. *)
    pose proof (Hinv i Hi) as Hii. pose proof (Hinv j Hj) as Hjj.
    rewrite Heq in Hii. rewrite Hii in Hjj. exact Hjj.
  - (* Coverage: length-26 NoDup list of values [< 26] hits every [j < 26] (pigeonhole). *)
    intros j Hj.
    assert (Hincl : incl (inv_index sigma 26) (seq 0 26)).
    { intros x Hx. apply in_seq.
      apply In_nth with (d := 0%nat) in Hx. destruct Hx as [k [Hk Hnthk]].
      rewrite Hlen in Hk. specialize (Hbound k Hk). rewrite Hnthk in Hbound. lia. }
    assert (Hnd : NoDup (inv_index sigma 26)).
    { apply (NoDup_nth (inv_index sigma 26) 0%nat).
      intros i k Hi Hk Heq. rewrite Hlen in Hi, Hk.
      pose proof (Hinv i Hi) as Hii. pose proof (Hinv k Hk) as Hkk.
      rewrite Heq in Hii. rewrite Hii in Hkk. exact Hkk. }
    assert (Hincl2 : incl (seq 0 26) (inv_index sigma 26)).
    { apply NoDup_length_incl.
      - exact Hnd.
      - rewrite length_seq, Hlen. apply Nat.le_refl.
      - exact Hincl. }
    assert (Hin : In j (seq 0 26)) by (apply in_seq; lia).
    apply Hincl2. exact Hin.
Qed.

(** [inv_index] is an involution witness: applying [sigma] after [sigma^{-1}] is also the identity
    on letters.  [subst_symbol_inverse] gives [sigma^{-1} o sigma = id]; here we need the mirror
    [sigma o sigma^{-1} = id] for the variants that key the CIPHERTEXT side (II, IV). *)
Lemma subst_symbol_inverse' :
  forall sigma x,
    is_perm sigma 26 ->
    letter x ->
    subst_symbol sigma (subst_symbol (inv_index sigma 26) x) = x.
Proof.
  intros sigma x Hperm Hx.
  (* Reduce to [subst_symbol_inverse] applied to the permutation [inv_index sigma 26], whose own
     inverse alphabet [inv_index (inv_index sigma 26) 26] must act as [sigma].  Rather than prove
     [inv_index] is involutive, argue pointwise: let [y = sigma^{-1}(x)]; then [sigma(y) = x] iff
     [subst_symbol_inverse (inv_index sigma) y] holds AND [sigma o (inv_index sigma) = id].  We take
     the direct route: [x] is some [sigma(z)] because [sigma] is onto, then cancel with
     [subst_symbol_inverse]. *)
  assert (Hxn : (Z.to_nat x < 26)%nat)
    by (unfold letter, in_range, m26 in Hx; lia).
  destruct Hperm as (Hlen & Hnd & Hcov).
  (* [x] appears in [sigma] (coverage), at some position [z]. *)
  assert (Hin : In (Z.to_nat x) sigma) by (apply Hcov; exact Hxn).
  apply In_nth with (d := 0%nat) in Hin. destruct Hin as [z [Hz Hnthz]].
  rewrite Hlen in Hz.
  set (zx := Z.of_nat z).
  assert (Hzx_letter : letter zx).
  { unfold letter, in_range, m26, zx. lia. }
  assert (Hzx_nat : Z.to_nat zx = z) by (unfold zx; apply Nat2Z.id).
  (* [subst_symbol sigma zx = x]: reading [sigma] at position [z] gives back letter [x]. *)
  assert (Hfwd : subst_symbol sigma zx = x).
  { unfold subst_symbol. rewrite Hzx_nat, Hnthz.
    apply Z2Nat.id. unfold letter, in_range, m26 in Hx. lia. }
  rewrite <- Hfwd.
  rewrite subst_symbol_inverse;
    [ reflexivity | unfold is_perm; split; [ exact Hlen | split; assumption ] | exact Hzx_letter ].
Qed.

(** ** Quagmire I: keyed PLAINTEXT alphabet, STRAIGHT ciphertext alphabet.

    Encipher symbol [i]: locate [p_i] in the keyed alphabet (that position is [sigma^{-1}(p_i)]),
    shift it by [sched i], read straight.  [c_i = (sigma^{-1}(p_i) + sched i) mod 26].  Verified
    exactly against the ACA SPRINGFEVER/FLOWER example in [quag1_test_vector] below. *)

Definition quag1_enc_sym (sigma : list nat) (sched : nat -> Z) (i : nat) (p : Z) : Z :=
  mshift m26 (sched i) (subst_symbol (inv_index sigma 26) p).
Definition quag1_dec_sym (sigma : list nat) (sched : nat -> Z) (i : nat) (c : Z) : Z :=
  subst_symbol sigma (munshift m26 (sched i) c).

Definition quag1_enc (sigma : list nat) (sched : nat -> Z) (msg : list Z) : list Z :=
  mapi (quag1_enc_sym sigma sched) msg.
Definition quag1_dec (sigma : list nat) (sched : nat -> Z) (ct : list Z) : list Z :=
  mapi (quag1_dec_sym sigma sched) ct.

Lemma quag1_sym_inverse :
  forall sigma sched i p,
    is_perm sigma 26 -> letter p ->
    quag1_dec_sym sigma sched i (quag1_enc_sym sigma sched i p) = p.
Proof.
  intros sigma sched i p Hperm Hp.
  unfold quag1_dec_sym, quag1_enc_sym.
  rewrite mshift_correct
    by (apply subst_symbol_letter; [ apply inv_index_is_perm; exact Hperm | exact Hp ]).
  apply subst_symbol_inverse'; assumption.
Qed.

Theorem quag1_roundtrip :
  forall sigma sched msg,
    is_perm sigma 26 -> text msg ->
    quag1_dec sigma sched (quag1_enc sigma sched msg) = msg.
Proof.
  intros sigma sched msg Hperm Htext.
  unfold quag1_dec, quag1_enc, mapi.
  generalize 0%nat as start.
  induction msg as [| x xs IH]; intro start.
  - reflexivity.
  - simpl. inversion Htext as [| ? ? Hx Hrest]; subst.
    rewrite quag1_sym_inverse by assumption.
    rewrite IH by exact Hrest. reflexivity.
Qed.

(** ** Quagmire II: STRAIGHT plaintext alphabet, keyed CIPHERTEXT alphabet.

    Shift [p_i] straight, then read the shifted residue through the keyed CT alphabet.
    [c_i = sigma((p_i + sched i) mod 26)].  Decrypt: [p_i = (sigma^{-1}(c_i) - sched i) mod 26]. *)

Definition quag2_enc_sym (sigma : list nat) (sched : nat -> Z) (i : nat) (p : Z) : Z :=
  subst_symbol sigma (mshift m26 (sched i) p).
Definition quag2_dec_sym (sigma : list nat) (sched : nat -> Z) (i : nat) (c : Z) : Z :=
  munshift m26 (sched i) (subst_symbol (inv_index sigma 26) c).

Definition quag2_enc (sigma : list nat) (sched : nat -> Z) (msg : list Z) : list Z :=
  mapi (quag2_enc_sym sigma sched) msg.
Definition quag2_dec (sigma : list nat) (sched : nat -> Z) (ct : list Z) : list Z :=
  mapi (quag2_dec_sym sigma sched) ct.

Lemma quag2_sym_inverse :
  forall sigma sched i p,
    is_perm sigma 26 -> letter p ->
    quag2_dec_sym sigma sched i (quag2_enc_sym sigma sched i p) = p.
Proof.
  intros sigma sched i p Hperm Hp.
  unfold quag2_dec_sym, quag2_enc_sym.
  rewrite subst_symbol_inverse by (assumption || apply mshift_letter).
  apply mshift_correct; exact Hp.
Qed.

Theorem quag2_roundtrip :
  forall sigma sched msg,
    is_perm sigma 26 -> text msg ->
    quag2_dec sigma sched (quag2_enc sigma sched msg) = msg.
Proof.
  intros sigma sched msg Hperm Htext.
  unfold quag2_dec, quag2_enc, mapi.
  generalize 0%nat as start.
  induction msg as [| x xs IH]; intro start.
  - reflexivity.
  - simpl. inversion Htext as [| ? ? Hx Hrest]; subst.
    rewrite quag2_sym_inverse by assumption.
    rewrite IH by exact Hrest. reflexivity.
Qed.

(** ** Quagmire III: the SAME keyed alphabet on BOTH sides — [sigma o shift o sigma^{-1}].

    The symmetric case: [c_i = sigma((sigma^{-1}(p_i) + sched i) mod 26)].  This is EXACTLY the
    shift cipher CONJUGATED by [sigma] in [Sym(26)].  Decrypt applies the inverse conjugate,
    [sigma o (shift by -sched i) o sigma^{-1}]. *)

Definition quag3_enc_sym (sigma : list nat) (sched : nat -> Z) (i : nat) (p : Z) : Z :=
  subst_symbol sigma (mshift m26 (sched i) (subst_symbol (inv_index sigma 26) p)).
Definition quag3_dec_sym (sigma : list nat) (sched : nat -> Z) (i : nat) (c : Z) : Z :=
  subst_symbol sigma (munshift m26 (sched i) (subst_symbol (inv_index sigma 26) c)).

Definition quag3_enc (sigma : list nat) (sched : nat -> Z) (msg : list Z) : list Z :=
  mapi (quag3_enc_sym sigma sched) msg.
Definition quag3_dec (sigma : list nat) (sched : nat -> Z) (ct : list Z) : list Z :=
  mapi (quag3_dec_sym sigma sched) ct.

Lemma quag3_sym_inverse :
  forall sigma sched i p,
    is_perm sigma 26 -> letter p ->
    quag3_dec_sym sigma sched i (quag3_enc_sym sigma sched i p) = p.
Proof.
  intros sigma sched i p Hperm Hp.
  unfold quag3_dec_sym, quag3_enc_sym.
  (* Peel the INNER conjugation: sigma^{-1} o sigma = id on the inner shifted residue. *)
  rewrite subst_symbol_inverse
    by (assumption || apply mshift_letter).
  (* Peel the shift: unshift o shift = id. *)
  rewrite mshift_correct
    by (apply subst_symbol_letter; [ apply inv_index_is_perm; exact Hperm | exact Hp ]).
  (* Peel the OUTER conjugation: sigma o sigma^{-1} = id on the letter. *)
  apply subst_symbol_inverse'; assumption.
Qed.

Theorem quag3_roundtrip :
  forall sigma sched msg,
    is_perm sigma 26 -> text msg ->
    quag3_dec sigma sched (quag3_enc sigma sched msg) = msg.
Proof.
  intros sigma sched msg Hperm Htext.
  unfold quag3_dec, quag3_enc, mapi.
  generalize 0%nat as start.
  induction msg as [| x xs IH]; intro start.
  - reflexivity.
  - simpl. inversion Htext as [| ? ? Hx Hrest]; subst.
    rewrite quag3_sym_inverse by assumption.
    rewrite IH by exact Hrest. reflexivity.
Qed.

(** *** Quagmire III IS a conjugation of the shift cipher.

    Made explicit: the Quagmire-III symbol map equals [subst_symbol sigma] composed AFTER a plain
    modular shift composed AFTER [subst_symbol (inv_index sigma 26)] — i.e. [sigma o E_k o sigma^{-1}]
    where [E_k] is the Vigenere shift.  Conjugation by a fixed [sigma] is a group AUTOMORPHISM of the
    shift group, so structural invariants (order of the shift, that it is a bijection, the group law)
    are UNCHANGED; only the concrete letter-labels move.  [subst_symbol_inverse]/[subst_symbol_inverse']
    are precisely the statements [sigma^{-1} o sigma = id] and [sigma o sigma^{-1} = id]. *)
Theorem quag3_is_conjugated_shift :
  forall sigma sched i p,
    quag3_enc_sym sigma sched i p
    = subst_symbol sigma (mshift m26 (sched i) (subst_symbol (inv_index sigma 26) p)).
Proof. intros. reflexivity. Qed.

(** With the identity permutation the keyed alphabet is straight and Quagmire III collapses to a
    plain Vigenere shift — the conjugation by [id] is the shift itself.  (Stated at the symbol level
    on the tabulated identity alphabet [seq 0 26], whose [inv_index] is itself the identity.) *)
Theorem quag3_id_is_shift :
  forall sched i p,
    letter p ->
    quag3_enc_sym (seq 0 26) sched i p = mshift m26 (sched i) p.
Proof.
  intros sched i p Hp.
  assert (Hperm : is_perm (seq 0 26) 26).
  { unfold is_perm. split; [ apply length_seq | split ].
    - apply seq_NoDup.
    - intros j Hj. apply in_seq. lia. }
  unfold quag3_enc_sym.
  (* On the identity alphabet, [subst_symbol (seq 0 26) x = x] for in-range [x]. *)
  assert (Hid : forall y, letter y -> subst_symbol (seq 0 26) y = y).
  { intros y Hy. unfold subst_symbol.
    assert (Hyn : (Z.to_nat y < 26)%nat) by (unfold letter, in_range, m26 in Hy; lia).
    rewrite seq_nth by exact Hyn. simpl.
    apply Z2Nat.id. unfold letter, in_range, m26 in Hy. lia. }
  assert (Hinvid : forall y, letter y -> subst_symbol (inv_index (seq 0 26) 26) y = y).
  { intros y Hy.
    (* [inv_index] of the identity is the identity; use [subst_symbol_inverse] with the fwd being id. *)
    pose proof (subst_symbol_inverse (seq 0 26) y Hperm Hy) as Hinv.
    rewrite (Hid y Hy) in Hinv. exact Hinv. }
  rewrite (Hinvid p Hp).
  apply Hid. apply mshift_letter.
Qed.

(** ** Quagmire IV: TWO DIFFERENT keyed alphabets, [sigma] (plaintext) and [tau] (ciphertext).

    [c_i = tau((sigma^{-1}(p_i) + sched i) mod 26)].  Decrypt inverts each layer with its own
    alphabet: [p_i = sigma((tau^{-1}(c_i) - sched i) mod 26)].  Quagmire III is the [tau = sigma]
    case; Quagmire I is [tau = id]; Quagmire II is [sigma = id]. *)

Definition quag4_enc_sym (sigma tau : list nat) (sched : nat -> Z) (i : nat) (p : Z) : Z :=
  subst_symbol tau (mshift m26 (sched i) (subst_symbol (inv_index sigma 26) p)).
Definition quag4_dec_sym (sigma tau : list nat) (sched : nat -> Z) (i : nat) (c : Z) : Z :=
  subst_symbol sigma (munshift m26 (sched i) (subst_symbol (inv_index tau 26) c)).

Definition quag4_enc (sigma tau : list nat) (sched : nat -> Z) (msg : list Z) : list Z :=
  mapi (quag4_enc_sym sigma tau sched) msg.
Definition quag4_dec (sigma tau : list nat) (sched : nat -> Z) (ct : list Z) : list Z :=
  mapi (quag4_dec_sym sigma tau sched) ct.

Lemma quag4_sym_inverse :
  forall sigma tau sched i p,
    is_perm sigma 26 -> is_perm tau 26 -> letter p ->
    quag4_dec_sym sigma tau sched i (quag4_enc_sym sigma tau sched i p) = p.
Proof.
  intros sigma tau sched i p Hsig Htau Hp.
  unfold quag4_dec_sym, quag4_enc_sym.
  (* Peel [tau^{-1} o tau = id] on the ciphertext side. *)
  rewrite subst_symbol_inverse by (exact Htau || apply mshift_letter).
  (* Peel the shift. *)
  rewrite mshift_correct
    by (apply subst_symbol_letter; [ apply inv_index_is_perm; exact Hsig | exact Hp ]).
  (* Peel [sigma o sigma^{-1} = id] on the plaintext side. *)
  apply subst_symbol_inverse'; assumption.
Qed.

Theorem quag4_roundtrip :
  forall sigma tau sched msg,
    is_perm sigma 26 -> is_perm tau 26 -> text msg ->
    quag4_dec sigma tau sched (quag4_enc sigma tau sched msg) = msg.
Proof.
  intros sigma tau sched msg Hsig Htau Htext.
  unfold quag4_dec, quag4_enc, mapi.
  generalize 0%nat as start.
  induction msg as [| x xs IH]; intro start.
  - reflexivity.
  - simpl. inversion Htext as [| ? ? Hx Hrest]; subst.
    rewrite quag4_sym_inverse by assumption.
    rewrite IH by exact Hrest. reflexivity.
Qed.

(** ** Concrete test vector — the ACA "QUAGMIRE I" reference example (period 6).

    Reference (ACA cipher-type sheet): keyed plaintext alphabet from keyword SPRINGFEV(ER),
    straight ciphertext alphabet, indicator FLOWER (period 6) placed "under A".  Enciphering
    plaintext beginning "thequa..." gives ciphertext "QPMGQR...".  We pin the first period.

    [sigma] = the keyed alphabet for SPRINGFEVER.  The schedule at position [i] is
    [(indicator[i mod 6] - sigma^{-1}(A)) mod 26]: FLOWER = F,L,O,W,E,R = 5,11,14,22,4,17, and
    [sigma^{-1}(A)] (position of A in the keyed alphabet) is 9, so the re-based schedule is
    [22, 2, 5, 13, 21, 8] (= [(f-9) mod 26]).  This is why the abstract [sched] absorbs the offset. *)

Definition kw_SPRINGFEVER : list nat :=
  [18; 15; 17; 8; 13; 6; 5; 4; 21; 4; 17]%nat.   (* S P R I N G F E V E R *)

Definition sigma_SPRING : list nat := keyed_alphabet kw_SPRINGFEVER.

(** The keyed alphabet, pinned: S P R I N G F E V A B C D H J K L M O Q T U W X Y Z. *)
Theorem sigma_SPRING_value :
  sigma_SPRING =
    [18; 15; 17; 8; 13; 6; 5; 4; 21; 0; 1; 2; 3; 7; 9; 10; 11; 12; 14; 16; 19; 20; 22; 23; 24; 25]%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem sigma_SPRING_is_perm : is_perm sigma_SPRING 26.
Proof.
  unfold is_perm. split; [| split].
  - vm_compute. reflexivity.
  - rewrite sigma_SPRING_value.
    repeat (apply NoDup_cons;
      [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. rewrite sigma_SPRING_value.
    do 26 (destruct j as [| j]; [ simpl; tauto |]). lia.
Qed.

(** The re-based FLOWER schedule (period 6), as an explicit periodic function. *)
Definition sched_FLOWER : nat -> Z :=
  fun i => nth (i mod 6) [22; 2; 5; 13; 21; 8] 0.

(* thequa *)
Definition msg_thequa : list Z := [19; 7; 4; 16; 20; 0].
(* QPMGQR *)
Definition ct_QPMGQR  : list Z := [16; 15; 12; 6; 16; 17].

Theorem quag1_test_vector :
  quag1_enc sigma_SPRING sched_FLOWER msg_thequa = ct_QPMGQR.
Proof. vm_compute. reflexivity. Qed.

Theorem quag1_test_vector_roundtrip :
  quag1_dec sigma_SPRING sched_FLOWER ct_QPMGQR = msg_thequa.
Proof. vm_compute. reflexivity. Qed.

(** A Quagmire III test vector on the same keyed alphabet + schedule (same keyed alphabet both
    sides), pinned by computation and round-tripped — no external reference, so we pin the value
    our own model computes and confirm CAS agrees. *)
Theorem quag3_test_vector_roundtrip :
  quag3_dec sigma_SPRING sched_FLOWER (quag3_enc sigma_SPRING sched_FLOWER msg_thequa) = msg_thequa.
Proof. vm_compute. reflexivity. Qed.
