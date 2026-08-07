From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Beaufort family: reciprocal and swapped polyalphabetic translation ciphers

    Three period-[L] ciphers over the 26-letter alphabet, all living inside the same
    [CipherTheory] translation framework as Vigenere, but exposing its *reciprocal*
    (self-inverse) face:

    - **Beaufort**   c_i = (k[i mod L] - p_i) mod 26.  Subtracts the *plaintext* from the
      key.  It is an INVOLUTION: enciphering twice with the same key returns the plaintext,
      so encrypt = decrypt.  We prove the involution ([beau_involution]) and the roundtrip
      as its corollary ([beau_roundtrip]), plus that it equals "negate, then shift by k"
      ([beau_is_neg_then_shift]).

    - **Variant** (variant Beaufort)  c_i = (p_i - k[i mod L]) mod 26 = [munshift 26 k p].
      This is Vigenere with encrypt/decrypt swapped: encryption is Vigenere *decryption*.
      Roundtrip ([var_roundtrip]) reuses [mshift]/[munshift] directly.

    - **Gronsfeld**  identical to Vigenere but the key digits are restricted to 0..9.  It is
      [senc 26 sched] with a digit schedule; roundtrip ([gron_roundtrip]) reuses
      [stream_roundtrip], and [gron_keyspace] records the 10^L (vs 26^L) keyspace collapse.

    Each cipher carries one concrete [vm_compute] test vector, cross-confirmed numerically by
    ciphering/cas/04_beaufort_family.gp. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

(** A letter is well-formed when it is a residue mod 26. *)
Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** The periodic key schedule shared by all three ciphers: position [i] uses [key[i mod L]]. *)
Definition key_sched (key : list Z) : nat -> Z :=
  fun i => nth (i mod length key) key 0.

(** ** Beaufort: the reciprocal cipher c = k - p *)

(** Symbol-level Beaufort step: subtract the plaintext residue from the key residue. *)
Definition beau_step (k x : Z) : Z := (k - x) mod m26.

Definition beau_enc (key msg : list Z) : list Z :=
  mapi (fun i x => beau_step (key_sched key i) x) msg.
(** Encryption and decryption are the *same* function — that is the whole point. *)
Definition beau_dec (key ct : list Z) : list Z := beau_enc key ct.

(** The heart of the Beaufort step: it is its own inverse on residues.
    [k - ((k - x) mod 26)] reduces back to [x] for any letter [x]. *)
Lemma beau_step_involutive :
  forall k x, letter x -> beau_step k (beau_step k x) = x.
Proof.
  intros k x Hx. unfold beau_step, m26.
  rewrite Zminus_mod_idemp_r.
  replace (k - (k - x)) with x by ring.
  apply Z.mod_small. exact Hx.
Qed.

(** Beaufort is an INVOLUTION at the message level: [enc (enc m) = m]. *)
Theorem beau_involution :
  forall key msg, text msg -> beau_enc key (beau_enc key msg) = msg.
Proof.
  intros key msg. unfold beau_enc, mapi. generalize 0%nat.
  induction msg as [| x xs IH]; intros i Htext.
  - reflexivity.
  - simpl. inversion Htext as [| ? ? Hx Hrest]; subst.
    rewrite beau_step_involutive by exact Hx.
    rewrite IH by exact Hrest. reflexivity.
Qed.

(** Correctness (roundtrip) is the involution read with [dec := enc]. *)
Corollary beau_roundtrip :
  forall key msg, text msg -> beau_dec key (beau_enc key msg) = msg.
Proof. intros key msg Htext. unfold beau_dec. apply beau_involution. exact Htext. Qed.

(** Structural identity: Beaufort = "negate the plaintext, then shift by the key".
    [k - x = (-x) + k = mshift 26 k (-x mod 26)], so the reciprocal cipher factors as the
    order-2 map [x |-> -x mod 26] followed by an ordinary Vigenere/Caesar shift. *)
Theorem beau_is_neg_then_shift :
  forall k x, beau_step k x = mshift m26 k ((- x) mod m26).
Proof.
  intros k x. unfold beau_step, mshift, m26.
  rewrite Zplus_mod_idemp_l. f_equal. ring.
Qed.

(** ** Variant Beaufort: Vigenere with encrypt/decrypt swapped, c = p - k *)

(** Variant encryption is Vigenere *decryption*: shift down by the key. *)
Definition var_enc (key msg : list Z) : list Z :=
  mapi (fun i x => munshift m26 (key_sched key i) x) msg.
(** ...so variant decryption shifts *up* by the key — ordinary Vigenere encryption. *)
Definition var_dec (key ct : list Z) : list Z :=
  mapi (fun i x => mshift m26 (key_sched key i) x) ct.

(** Roundtrip: shifting up recovers what shifting down produced, on any all-residue message. *)
Theorem var_roundtrip :
  forall key msg, text msg -> var_dec key (var_enc key msg) = msg.
Proof.
  intros key msg. unfold var_dec, var_enc, mapi. generalize 0%nat.
  induction msg as [| x xs IH]; intros i Htext.
  - reflexivity.
  - simpl. inversion Htext as [| ? ? Hx Hrest]; subst.
    unfold mshift, munshift, m26.
    rewrite Zplus_mod_idemp_l.
    replace (x - key_sched key i + key_sched key i) with x by ring.
    rewrite Z.mod_small by exact Hx.
    rewrite IH by exact Hrest. reflexivity.
Qed.

(** ** Gronsfeld: Vigenere with a decimal-digit key (shifts in 0..9) *)

(** Gronsfeld is literally the stream-shift cipher under the periodic key schedule; the only
    difference from Vigenere is the *keyspace* restriction below. *)
Definition gron_enc (key msg : list Z) : list Z := senc m26 (key_sched key) msg.
Definition gron_dec (key ct  : list Z) : list Z := sdec m26 (key_sched key) ct.

(** Roundtrip, inherited verbatim from the reusable stream-cipher correctness. *)
Theorem gron_roundtrip :
  forall key msg, text msg -> gron_dec key (gron_enc key msg) = msg.
Proof.
  intros key msg Htext. unfold gron_dec, gron_enc.
  apply stream_roundtrip. exact Htext.
Qed.

(** A well-formed Gronsfeld key: every digit is a decimal digit 0..9.  This is the
    cryptanalytic content — the schedule can never reach the 10 <= shift < 26 shifts,
    so the effective keyspace is 10^L, not Vigenere's 26^L. *)
Definition gron_digit (d : Z) : Prop := 0 <= d < 10.
Definition gron_key (key : list Z) : Prop := Forall gron_digit key.

(** Consequently every scheduled shift lands in 0..9 (a strict sub-interval of 0..25),
    witnessing the keyspace collapse concretely. *)
Theorem gron_keyspace :
  forall key i, gron_key key -> key <> [] -> 0 <= key_sched key i < 10.
Proof.
  intros key i Hkey Hne. unfold key_sched.
  assert (Hlen : (0 < length key)%nat)
    by (destruct key; [ contradiction | simpl; lia ]).
  apply (proj1 (Forall_forall gron_digit key) Hkey).
  apply nth_In. apply Nat.mod_upper_bound. lia.
Qed.

(** ** Concrete test vectors, by computation (cross-checked in cas/04_beaufort_family.gp) *)

(* ATTACKATDAWN *)
Definition msg_ATTACK : list Z := [0;19;19;0;2;10;0;19;3;0;22;13].
(* LEMON *)
Definition key_LEMON : list Z := [11;4;12;14;13].
(* 31415 (Gronsfeld decimal key) *)
Definition key_31415 : list Z := [3;1;4;1;5].

(* Beaufort(LEMON, ATTACKATDAWN) = LLTOLBETLNPR *)
Definition ct_beau : list Z := [11;11;19;14;11;1;4;19;11;13;15;17].
Theorem beau_test_vector : beau_enc key_LEMON msg_ATTACK = ct_beau.
Proof. vm_compute. reflexivity. Qed.

(* Beaufort really is self-inverse on this vector. *)
Theorem beau_test_vector_involution : beau_enc key_LEMON ct_beau = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.

(* Variant(LEMON, ATTACKATDAWN) = PPHMPZWHPNLJ *)
Definition ct_var : list Z := [15;15;7;12;15;25;22;7;15;13;11;9].
Theorem var_test_vector : var_enc key_LEMON msg_ATTACK = ct_var.
Proof. vm_compute. reflexivity. Qed.

Theorem var_test_vector_roundtrip : var_dec key_LEMON ct_var = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.

(* Gronsfeld(31415, ATTACKATDAWN) = DUXBHNBXEFZO *)
Definition ct_gron : list Z := [3;20;23;1;7;13;1;23;4;5;25;14].
Theorem gron_test_vector : gron_enc key_31415 msg_ATTACK = ct_gron.
Proof. vm_compute. reflexivity. Qed.

Theorem gron_test_vector_roundtrip : gron_dec key_31415 ct_gron = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.
