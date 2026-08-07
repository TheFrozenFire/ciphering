From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Porta: the reciprocal 13-alphabet polyalphabetic cipher

    Porta over the 26-letter alphabet is a RECIPROCAL (self-inverse) polyalphabetic
    cipher.  The key *letter* selects one of only 13 alphabets: the letters pair up
    A/B -> row 0, C/D -> row 1, ..., Y/Z -> row 12 (the row index is [letter / 2]).
    Within each row, Porta swaps the two halves of the alphabet: the first half
    {A..M} (residues 0..12) maps into the second half {N..Z} (residues 13..25) and
    vice versa, so applying the same row twice returns the plaintext — encryption =
    decryption.

    We model the standard ACA Porta table over Z/26 by splitting into two halves of
    13.  For row index [s] in 0..12 and plaintext residue [x]:

    - if [x < 13]:   [enc x = ((x + s) mod 13) + 13]   (first half -> second half)
    - if [x >= 13]:  [enc x = (x - s) mod 13]           (second half -> first half)

    This reproduces the ACA table exactly: row 0 (keys A/B) sends A..M to N..Z
    (NOPQRSTUVWXYZ), row 1 (keys C/D) sends A..M to OPQRSTUVWXYZN, etc.

    We prove:

    - [porta_step_involutive] / [porta_involution] / [porta_roundtrip] — enciphering
      twice with the same key returns the plaintext (the reciprocal property), via the
      reusable [mapi_from_pointwise_inverse] engine with the Porta step as its own
      inverse.
    - [porta_key_pairing] — key letters [2t] and [2t+1] select the *same* row [t], so
      the 26 key letters collapse to 13 alphabets.
    - [porta_test_vector] — Porta(LEMON, ATTACKATDAWN) = SEAUVPPAXTEL, by computation.

    Every claim here is cross-confirmed numerically by ciphering/cas/08_porta.gp. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.
(** The half-alphabet modulus: each Porta row is a shift on a block of 13. *)
Definition m13 : Z := 13.

(** A letter is well-formed when it is a residue mod 26. *)
Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** The Porta symbol step and its self-inverse property *)

(** Porta step for row [s]: swap halves, shifting cyclically within a 13-block.
    The first half maps up into the second half; the second half maps down into
    the first half. *)
Definition porta_step (s x : Z) : Z :=
  if x <? m13 then (x + s) mod m13 + m13 else (x - s) mod m13.

(** The Porta step lands in 0..25 for any residue input: a first-half input yields a
    second-half residue (13..25), a second-half input yields a first-half residue
    (0..12).  This is what makes [porta_step s] a permutation of the alphabet. *)
Lemma porta_step_in_range :
  forall s x, letter x -> letter (porta_step s x).
Proof.
  intros s x Hx. unfold letter, in_range, porta_step, m26, m13 in *.
  destruct (x <? 13) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    assert (Hmod : 0 <= (x + s) mod 13 < 13) by (apply Z.mod_pos_bound; lia).
    lia.
  - apply Z.ltb_ge in Hlt.
    assert (Hmod : 0 <= (x - s) mod 13 < 13) by (apply Z.mod_pos_bound; lia).
    lia.
Qed.

(** The heart of Porta: the row step is its own inverse on residues.  A first-half
    letter goes to the second half and back; a second-half letter goes to the first
    half and back.  The two [mod 13] shifts cancel. *)
Lemma porta_step_involutive :
  forall s x, letter x -> porta_step s (porta_step s x) = x.
Proof.
  intros s x Hx. unfold letter, in_range, m26 in Hx.
  unfold porta_step, m13.
  destruct (x <? 13) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    (* first half: enc lands in second half, so its [<? 13] test is false *)
    assert (Hmod : 0 <= (x + s) mod 13 < 13) by (apply Z.mod_pos_bound; lia).
    replace ((x + s) mod 13 + 13 <? 13) with false
      by (symmetry; apply Z.ltb_ge; lia).
    (* goal: ((x+s) mod 13 + 13 - s) mod 13 = x; the [+13] and the mod cancel *)
    replace ((x + s) mod 13 + 13 - s) with ((x + s) mod 13 + (- s) + 1 * 13) by ring.
    rewrite Z_mod_plus_full.
    rewrite Zplus_mod_idemp_l.
    replace (x + s + - s) with x by ring.
    apply Z.mod_small. lia.
  - apply Z.ltb_ge in Hlt.
    (* second half: enc lands in first half, so its [<? 13] test is true *)
    assert (Hmod : 0 <= (x - s) mod 13 < 13) by (apply Z.mod_pos_bound; lia).
    replace ((x - s) mod 13 <? 13) with true
      by (symmetry; apply Z.ltb_lt; lia).
    (* goal: ((x-s) mod 13 + s) mod 13 + 13 = x *)
    rewrite Zplus_mod_idemp_l.
    replace (x - s + s) with x by ring.
    (* x is in the second half (13..25), so x mod 13 = x - 13 and adding 13 back gives x *)
    assert (Hxmod : x mod 13 = x - 13).
    { replace x with ((x - 13) + 1 * 13) by ring.
      rewrite Z_mod_plus_full.
      rewrite (Z.mod_small (x - 13) 13) by lia. ring. }
    rewrite Hxmod. ring.
Qed.

(** ** The periodic key schedule: position [i] uses row [key[i mod L]] *)

(** The key schedule gives the *row index* (0..12) used at each position, exactly like
    Vigenere's schedule but valued in 0..12 rather than 0..25. *)
Definition porta_sched (key : list Z) : nat -> Z :=
  fun i => nth (i mod length key) key 0.

Definition porta_enc (key msg : list Z) : list Z :=
  mapi (fun i x => porta_step (porta_sched key i) x) msg.
(** Encryption and decryption are the *same* function — Porta is reciprocal. *)
Definition porta_dec (key ct : list Z) : list Z := porta_enc key ct.

(** ** The reciprocal property: enciphering twice with the same key is the identity *)

(** Porta is an INVOLUTION at the message level, via the generic pointwise-inverse
    engine with the Porta step serving as its own inverse ([P := letter]). *)
Theorem porta_involution :
  forall key msg, text msg -> porta_enc key (porta_enc key msg) = msg.
Proof.
  intros key msg Htext. unfold porta_enc, mapi.
  apply (mapi_from_pointwise_inverse
           letter
           (fun i x => porta_step (porta_sched key i) x)
           (fun i x => porta_step (porta_sched key i) x)).
  - intros j x Hx. apply porta_step_involutive. exact Hx.
  - exact Htext.
Qed.

(** Correctness (roundtrip) is the involution read with [dec := enc]. *)
Corollary porta_roundtrip :
  forall key msg, text msg -> porta_dec key (porta_enc key msg) = msg.
Proof. intros key msg Htext. unfold porta_dec. apply porta_involution. exact Htext. Qed.

(** ** Key pairing: 26 key letters, 13 alphabets *)

(** The two key letters [2t] and [2t+1] select the same Porta row [t].  This is the
    key-space collapse of Porta: only 13 alphabets are reachable, so a key of length
    [L] over the 26 letters has an effective alphabet-selection space of 13^L, not
    26^L.  Here the schedule stores the row index directly, so the pairing is the
    arithmetic fact that consecutive letters share a row after integer halving. *)
Theorem porta_key_pairing :
  forall t, (2 * t) / 2 = t /\ (2 * t + 1) / 2 = t.
Proof.
  intro t. split.
  - rewrite Z.mul_comm. apply Z.div_mul. lia.
  - replace (2 * t + 1) with (t * 2 + 1) by ring.
    rewrite (Z.div_add_l t 2 1) by lia.
    change (1 / 2) with 0. lia.
Qed.

(** Consequently the Porta step is identical for the two paired key letters — the two
    letters produce the same ciphertext, at the level of the actual cipher operation. *)
Corollary porta_paired_letters_agree :
  forall t x, porta_step ((2 * t) / 2) x = porta_step ((2 * t + 1) / 2) x.
Proof.
  intros t x.
  destruct (porta_key_pairing t) as [Heven Hodd].
  rewrite Heven, Hodd. reflexivity.
Qed.

(** ** Concrete test vector, by computation (cross-checked in cas/08_porta.gp) *)

(* ATTACKATDAWN *)
Definition msg_ATTACK : list Z := [0;19;19;0;2;10;0;19;3;0;22;13].
(* LEMON, as Porta row indices (letter / 2): L=11->5, E=4->2, M=12->6, O=14->7, N=13->6 *)
Definition rows_LEMON : list Z := [5;2;6;7;6].

(* Porta(LEMON, ATTACKATDAWN) = SEAUVPPAXTEL *)
Definition ct_porta : list Z := [18;4;0;20;21;15;15;0;23;19;4;11].

Theorem porta_test_vector : porta_enc rows_LEMON msg_ATTACK = ct_porta.
Proof. vm_compute. reflexivity. Qed.

(* Porta really is self-inverse on this vector. *)
Theorem porta_test_vector_involution : porta_enc rows_LEMON ct_porta = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.
