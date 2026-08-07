From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Wf_nat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Bifid: a fractionation / diffusion cipher (full-length model)

    Bifid is the archetypal FRACTIONATION cipher.  Each plaintext letter is split, via a 5x5
    Polybius square (I/J merged, 25 letters), into TWO coordinates: a row [r] in [0..4] and a
    column [c] in [0..4].  Concretely we fix the square as the canonical bijection
    [letter v in 0..24  <->  (v / 5, v mod 5)]  (and back [(r,c) |-> 5*r + c]).

    The cipher then:
      (1) writes each letter's [(row, col)];
      (2) takes ALL the rows in order, THEN all the columns in order, concatenated into one
          coordinate sequence of length [2n];
      (3) reads that sequence off in PAIRS, each pair being the [(row, col)] of an OUTPUT letter.

    This is DIFFUSION made concrete: one input letter's two coordinates land in different halves
    of the intermediate sequence, so each output letter's row comes from one input letter and its
    column from another.  One plaintext letter influences (up to) TWO ciphertext letters, and each
    ciphertext letter depends on TWO plaintext letters — behaviour no substitution (which fixes
    positions and acts letter-by-letter) and no pure transposition (which never splits a letter)
    can produce.

    MODEL HONESTY.  We model FULL-LENGTH bifid: the period equals the whole message length [n]
    (equivalently, "period = infinity").  Classical bifid usually fractionates in blocks of a
    fixed period [k]; full-length is the [k = n] special case and gives the cleanest total
    bijection.  Everything below is stated for this model; the periodic version is the same
    construction applied blockwise (the permutation/inverse machinery is unchanged, only the index
    list is built per block).

    THE STRUCTURAL CORE — reused from the transposition layer.  Steps (2) and (3) together are a
    FIXED PERMUTATION of the [2n] coordinate slots: "rows-then-cols" reshuffles the natural-order
    coordinate list [r0,c0,r1,c1,...] into [r0,r1,...,c0,c1,...].  We cast exactly that reshuffle
    as a position permutation and inherit round-trip correctness from
    [RocqProofs.PermutationCipher] (the same [apply_perm] / [inv_index] / [perm_index_roundtrip]
    used by [Columnar.v]).  So the fractionation cipher's correctness reduces to the SAME
    Sym(2n)-on-positions fact that the transposition class uses — the split/interleave/recombine
    step is a bijection on coordinate sequences.

    Cross-confirmed numerically by ciphering/cas/11_bifid.gp. *)

(** ** The 5x5 Polybius square as a coordinate bijection *)

(** Letters are residues [0..24]; [letter v] says [v] is a valid square entry. *)
Definition letter (v : nat) : Prop := v < 25.
Definition text (msg : list nat) : Prop := Forall letter msg.

(** Split a letter into its two coordinates [[row; col]], and recombine a pair back. *)
Definition split_letter (v : nat) : list nat := [v / 5; v mod 5].
Definition join_coords (r c : nat) : nat := 5 * r + c.

(** The bijection: recombining a split letter gives it back (when in range), and splitting a
    recombined in-range pair gives the pair back. *)
Lemma split_join : forall v, letter v -> join_coords (v / 5) (v mod 5) = v.
Proof.
  intros v Hv. unfold join_coords.
  symmetry. apply Nat.div_mod_eq.
Qed.

Lemma join_split_row : forall r c, r < 5 -> c < 5 -> join_coords r c / 5 = r.
Proof.
  intros r c Hr Hc. unfold join_coords.
  replace (5 * r + c) with (r * 5 + c) by lia.
  rewrite Nat.div_add_l by lia.
  rewrite (Nat.div_small c 5) by lia. lia.
Qed.

Lemma join_split_col : forall r c, r < 5 -> c < 5 -> join_coords r c mod 5 = c.
Proof.
  intros r c Hr Hc. unfold join_coords.
  replace (5 * r + c) with (c + r * 5) by lia.
  rewrite Nat.Div0.mod_add.
  apply Nat.mod_small. exact Hc.
Qed.

(** ** Coordinate lists: [to_coords] flattens, [from_coords] re-pairs *)

(** Natural-order coordinate list of a message: [r0; c0; r1; c1; ...], length [2 * n]. *)
Definition to_coords (msg : list nat) : list nat := flat_map split_letter msg.

(** Read a coordinate list off in pairs, recombining each pair into a letter.  Odd trailing
    element (never happens for our [2n]-length lists) is dropped. *)
Fixpoint from_coords (cs : list nat) : list nat :=
  match cs with
  | r :: c :: rest => join_coords r c :: from_coords rest
  | _ => []
  end.

Lemma to_coords_length : forall msg, length (to_coords msg) = 2 * length msg.
Proof.
  induction msg as [| v vs IH]; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

(** [from_coords] inverts [to_coords] on a valid message. *)
Lemma from_to_coords : forall msg, text msg -> from_coords (to_coords msg) = msg.
Proof.
  induction msg as [| v vs IH]; intro Htext.
  - reflexivity.
  - inversion Htext as [| ? ? Hv Hrest]; subst.
    unfold to_coords in *. cbn [flat_map split_letter app from_coords].
    rewrite (IH Hrest). rewrite split_join by exact Hv. reflexivity.
Qed.

(** A coordinate list is *valid* when it has even length and every entry is a square coordinate
    ([< 5]).  These are exactly the lists in the image of [to_coords] on valid messages. *)
Definition valid_coords (cs : list nat) : Prop :=
  Nat.Even (length cs) /\ Forall (fun x => x < 5) cs.

(** [to_coords] inverts [from_coords] on any valid coordinate list. *)
Lemma to_from_coords : forall cs, valid_coords cs -> to_coords (from_coords cs) = cs.
Proof.
  intro cs.
  (* strong induction on length, peeling two elements at a time *)
  remember (length cs) as n eqn:Hn. revert cs Hn.
  induction n as [n IH] using (well_founded_induction lt_wf).
  intros cs Hn [Heven Hforall].
  destruct cs as [| r [| c rest]].
  - reflexivity.
  - (* length 1: contradicts evenness *)
    destruct Heven as [k Hk]. simpl in Hk. lia.
  - inversion Hforall as [| ? ? Hr Hrest0]; subst.
    inversion Hrest0 as [| ? ? Hc Hrest]; subst.
    cbn [from_coords]. unfold to_coords. cbn [flat_map]. unfold split_letter at 1.
    rewrite join_split_row by (exact Hr || exact Hc).
    rewrite join_split_col by (exact Hr || exact Hc).
    cbn [app]. fold (to_coords (from_coords rest)).
    rewrite (IH (length rest)).
    + reflexivity.
    + cbn [length]. lia.
    + reflexivity.
    + split.
      * destruct Heven as [k Hk]. cbn [length] in Hk.
        exists (k - 1). lia.
      * exact Hrest.
Qed.

(** Length of a re-paired valid coordinate list is half the coordinate count. *)
Lemma from_coords_length : forall cs, valid_coords cs -> 2 * length (from_coords cs) = length cs.
Proof.
  intros cs Hvalid.
  pose proof (to_from_coords cs Hvalid) as Heq.
  pose proof (to_coords_length (from_coords cs)) as Hlen.
  rewrite Heq in Hlen. lia.
Qed.

(** A message's coordinate list is valid. *)
Lemma to_coords_valid : forall msg, text msg -> valid_coords (to_coords msg).
Proof.
  intros msg Htext. split.
  - rewrite to_coords_length. exists (length msg). lia.
  - unfold to_coords. induction msg as [| v vs IH].
    + constructor.
    + inversion Htext as [| ? ? Hv Hrest]; subst.
      cbn [flat_map]. apply Forall_app. split.
      * unfold split_letter, letter in *.
        apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]].
        -- apply Nat.Div0.div_lt_upper_bound. lia.
        -- apply Nat.mod_upper_bound. lia.
      * apply IH. exact Hrest.
Qed.

(** ** The "rows-then-cols" reshuffle as a Sym(2n) position permutation

    Output position [p] of the split-order list draws from natural-order position:
      [p < n]        -> [2 * p]        (the row of input letter [p]),
      [n <= p < 2n]  -> [2 * (p - n) + 1] (the column of input letter [p - n]).
    That index list IS the bifid fractionation permutation. *)
Definition split_idx (n : nat) : list nat :=
  List.map (fun p => if p <? n then 2 * p else 2 * (p - n) + 1) (seq 0 (2 * n)).

Lemma split_idx_length : forall n, length (split_idx n) = 2 * n.
Proof.
  intro n. unfold split_idx. rewrite List.length_map, List.length_seq. reflexivity.
Qed.

Lemma split_idx_nth :
  forall n p, p < 2 * n ->
    nth p (split_idx n) 0 = if p <? n then 2 * p else 2 * (p - n) + 1.
Proof.
  intros n p Hp. unfold split_idx.
  rewrite (nth_indep _ 0 ((fun q => if q <? n then 2 * q else 2 * (q - n) + 1) 0))
    by (rewrite List.length_map, List.length_seq; exact Hp).
  rewrite (List.map_nth (fun q => if q <? n then 2 * q else 2 * (q - n) + 1) (seq 0 (2 * n)) 0 p).
  rewrite seq_nth by exact Hp. reflexivity.
Qed.

(** The reshuffle covers every position [j < 2n]: an even source is hit in the first half of the
    output, an odd source in the second half. *)
Lemma split_idx_covers :
  forall n j, j < 2 * n -> In j (split_idx n).
Proof.
  intros n j Hj.
  unfold split_idx. apply in_map_iff.
  destruct (Nat.even j) eqn:Hpar.
  - (* j = 2i, hit at output i < n *)
    apply Nat.even_spec in Hpar. destruct Hpar as [i Hi].
    exists i. split.
    + assert (Hlt : i <? n = true) by (apply Nat.ltb_lt; lia).
      rewrite Hlt. lia.
    + apply in_seq. lia.
  - (* j = 2i+1, hit at output n + i *)
    assert (Hodd : Nat.Odd j) by (apply Nat.odd_spec; rewrite <- Nat.negb_even, Hpar; reflexivity).
    destruct Hodd as [i Hi].
    exists (n + i). split.
    + assert (Hge : n + i <? n = false) by (apply Nat.ltb_ge; lia).
      rewrite Hge. lia.
    + apply in_seq. lia.
Qed.

(** [split_idx n] is a genuine permutation of [{0,..,2n-1}] — the same Sym-on-positions structure
    the transposition class relies on, here on the [2n] coordinate slots.  Route mirrors Columnar's
    [columnar_key_perm]: NoDup from coverage + equal length. *)
Theorem split_idx_is_perm : forall n, is_perm (split_idx n) (2 * n).
Proof.
  intro n. unfold is_perm. split; [| split].
  - apply split_idx_length.
  - apply NoDup_incl_NoDup with (l := seq 0 (2 * n)).
    + apply seq_NoDup.
    + rewrite split_idx_length, length_seq. reflexivity.
    + intros x Hx. apply in_seq in Hx. apply split_idx_covers. lia.
  - intros j Hj. apply split_idx_covers. exact Hj.
Qed.

(** ** The cipher over letters *)

Definition bifid_enc (msg : list nat) : list nat :=
  from_coords (apply_perm 0 (split_idx (length msg)) (to_coords msg)).

Definition bifid_dec (ct : list nat) : list nat :=
  from_coords (apply_perm 0 (inv_index (split_idx (length ct)) (2 * length ct)) (to_coords ct)).

(** Encryption preserves length: [2n] coordinates permuted then re-paired give [n] letters. *)
Lemma bifid_enc_length : forall msg, text msg -> length (bifid_enc msg) = length msg.
Proof.
  intros msg Htext. unfold bifid_enc.
  (* the permuted coordinate list is valid, so from_coords halves its (even) length *)
  set (cs := apply_perm 0 (split_idx (length msg)) (to_coords msg)).
  assert (Hlen : length cs = 2 * length msg).
  { unfold cs. rewrite apply_perm_length, split_idx_length. reflexivity. }
  assert (Hvalid : valid_coords cs).
  { split.
    - rewrite Hlen. exists (length msg). lia.
    - (* entries of cs are entries of to_coords msg (gathered), all < 5 *)
      unfold cs, apply_perm. apply Forall_map. apply Forall_forall.
      intros p Hp.
      destruct (to_coords_valid msg Htext) as [_ Hentries].
      assert (Hp' : p < 2 * length msg).
      { apply In_nth with (d := 0) in Hp. destruct Hp as [k [Hk Hnthk]].
        rewrite split_idx_length in Hk.
        rewrite <- Hnthk.
        pose proof (is_perm_indices_ok _ _ (split_idx_is_perm (length msg))) as [_ Hbound].
        apply Hbound. exact Hk. }
      apply (proj1 (Forall_nth _ _) Hentries).
      rewrite to_coords_length. exact Hp'. }
  pose proof (from_coords_length cs Hvalid) as Hfc. rewrite Hlen in Hfc. lia.
Qed.

(** ** Correctness: decryption inverts encryption (full-length bifid)

    The heart: the coordinate reshuffle is a permutation ([split_idx_is_perm]), so gathering by it
    and then by its inverse restores the natural-order coordinates ([perm_index_roundtrip]); the
    square bijection recombines them into the original message. *)
Theorem bifid_roundtrip : forall msg, text msg -> bifid_dec (bifid_enc msg) = msg.
Proof.
  intros msg Htext.
  (* Abbreviations *)
  set (n := length msg).
  set (C := to_coords msg).
  assert (HClen : length C = 2 * n) by (unfold C, n; apply to_coords_length).
  (* the encrypted coordinate list, before re-pairing *)
  set (E := apply_perm 0 (split_idx n) C).
  assert (HElen : length E = 2 * n)
    by (unfold E; rewrite apply_perm_length, split_idx_length; reflexivity).
  assert (HEvalid : valid_coords E).
  { split.
    - rewrite HElen. exists n. lia.
    - unfold E, apply_perm. apply Forall_map. apply Forall_forall.
      intros p Hp.
      destruct (to_coords_valid msg Htext) as [_ Hentries].
      assert (Hp' : p < 2 * n).
      { apply In_nth with (d := 0) in Hp. destruct Hp as [k [Hk Hnthk]].
        rewrite split_idx_length in Hk. rewrite <- Hnthk.
        pose proof (is_perm_indices_ok _ _ (split_idx_is_perm n)) as [_ Hbound].
        apply Hbound. exact Hk. }
      fold C. apply (proj1 (Forall_nth _ _) Hentries). fold C. rewrite HClen. exact Hp'. }
  (* bifid_enc msg = from_coords E *)
  assert (Henc : bifid_enc msg = from_coords E) by reflexivity.
  (* length of ciphertext = n, so bifid_dec uses the same n *)
  assert (Hctlen : length (bifid_enc msg) = n).
  { rewrite Henc. pose proof (from_coords_length E HEvalid) as Hfc.
    rewrite HElen in Hfc. lia. }
  unfold bifid_dec. rewrite Hctlen.
  (* to_coords (from_coords E) = E, because E is valid *)
  rewrite Henc. rewrite (to_from_coords E HEvalid).
  (* gather E by the inverse index -> C, by the master roundtrip *)
  unfold E.
  rewrite (perm_index_roundtrip 0 (split_idx n) C (2 * n) HClen (split_idx_is_perm n)).
  (* from_coords C = msg *)
  unfold C. apply from_to_coords. exact Htext.
Qed.

(** ** DIFFUSION, made precise: fractionation is neither substitution nor transposition

    Bifid does NOT preserve the letter multiset in general (a transposition would), and it is NOT a
    fixed per-letter map (a substitution would be) — because each ciphertext letter's row and
    column are drawn from DIFFERENT plaintext letters.  The concrete test vector below and the CAS
    witness exhibit the "change one plaintext letter -> two ciphertext letters change" behaviour. *)

(** ** A concrete test vector on the canonical square, pinned by [vm_compute]

    Canonical Polybius square (I/J merged), row-major:
        A B C D E / F G H I K / L M N O P / Q R S T U / V W X Y Z
    so letter value [v] sits at [(v/5, v mod 5)].  We encrypt the 5-letter message "HELLO"
    (values H=7, E=4, L=10, L=10, O=13).

    By hand:  coords  H(1,2) E(0,4) L(2,0) L(2,0) O(2,3)
              rows  [1;0;2;2;2]  cols  [2;4;0;0;3]
              split sequence [1;0;2;2;2; 2;4;0;0;3]
              pairs (1,0)(2,2)(2,2)(4,0)(0,3) -> 5;12;12;20;3
              i.e. F? -> letters [5;12;12;20;3]  ("G","N","N","U","D"-ish on this square). *)
Definition msg_HELLO : list nat := [7; 4; 10; 10; 13].
Definition ct_HELLO  : list nat := [5; 12; 12; 20; 3].

Theorem bifid_test_vector : bifid_enc msg_HELLO = ct_HELLO.
Proof. vm_compute. reflexivity. Qed.

Theorem bifid_test_vector_roundtrip : bifid_dec ct_HELLO = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** The message is well-formed (all letters in range), so the general theorems apply to it. *)
Theorem msg_HELLO_text : text msg_HELLO.
Proof. unfold text, msg_HELLO. repeat constructor. Qed.
