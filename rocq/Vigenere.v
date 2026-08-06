From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Vigenere: the classical polyalphabetic cipher as a schedule-stream cipher

    Vigenere over the 26-letter alphabet is exactly [CipherTheory.StreamShiftCipher] at modulus
    [m26], driven by the *periodic* key schedule [i |-> key[i mod L]].  Instantiating that one
    schedule gives, for free from the reusable library:

    - [vig_roundtrip]      — decrypt inverts encrypt (correctness),
    - [vig_caesar]         — a length-1 key is a uniform Caesar shift (Caesar is the period-1 case),
    - [vig_key_hom]        — encrypting under two equal-length keys equals encrypting once under
                             their sum mod 26 (the key map is a group homomorphism),
    - [vig_test_vector]    — the textbook ATTACKATDAWN / LEMON -> LXFOPVEFRNHR, by computation,
    - [otp_symbol_key]     — the one-time-pad key-existence fact underlying perfect secrecy.

    Every claim here is cross-confirmed numerically by ciphering/cas/{01,02,03}. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

(** A letter is well-formed when it is a residue mod 26. *)
Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** The Vigenere key schedule: position [i] is enciphered with [key[i mod L]]. *)
Definition vig_sched (key : list Z) : nat -> Z :=
  fun i => nth (i mod length key) key 0.

Definition vig_enc (key msg : list Z) : list Z := senc m26 (vig_sched key) msg.
Definition vig_dec (key ct  : list Z) : list Z := sdec m26 (vig_sched key) ct.

(** ** Correctness: decryption inverts encryption *)

Theorem vig_roundtrip :
  forall key msg, text msg -> vig_dec key (vig_enc key msg) = msg.
Proof.
  intros key msg Htext. unfold vig_dec, vig_enc.
  apply stream_roundtrip. exact Htext.
Qed.

(** ** Caesar is the period-1 specialization *)

Theorem vig_caesar :
  forall s msg, vig_enc [s] msg = List.map (mshift m26 s) msg.
Proof.
  intros s msg. unfold vig_enc.
  rewrite (senc_ext m26 (vig_sched [s]) (fun _ => s)).
  - apply senc_const_is_uniform_shift.
  - intro i. unfold vig_sched. change (length [s]) with 1%nat.
    rewrite Nat.mod_1_r. reflexivity.
Qed.

(** ** Key composition is a group homomorphism (equal-length keys) *)

(** Pointwise sum of two keys, reduced mod 26 — the operation in the key group (Z/26)^L. *)
Fixpoint kadd (k1 k2 : list Z) : list Z :=
  match k1, k2 with
  | a :: r1, b :: r2 => (a + b) mod m26 :: kadd r1 r2
  | _, _ => []
  end.

Lemma kadd_length :
  forall k1 k2, length k1 = length k2 -> length (kadd k1 k2) = length k1.
Proof.
  induction k1 as [| a r1 IH]; intros [| b r2] H; simpl in *; try discriminate.
  - reflexivity.
  - injection H as H. rewrite IH by exact H. reflexivity.
Qed.

Lemma kadd_nth :
  forall k1 k2 n, (n < length k1)%nat -> length k1 = length k2 ->
    nth n (kadd k1 k2) 0 = (nth n k1 0 + nth n k2 0) mod m26.
Proof.
  induction k1 as [| a r1 IH]; intros [| b r2] n Hn Hlen; simpl in *; try discriminate.
  - lia.
  - injection Hlen as Hlen. destruct n as [| n'].
    + reflexivity.
    + apply IH; [ lia | exact Hlen ].
Qed.

Theorem vig_key_hom :
  forall k1 k2 msg,
    k1 <> [] -> length k1 = length k2 ->
    vig_enc k2 (vig_enc k1 msg) = vig_enc (kadd k1 k2) msg.
Proof.
  intros k1 k2 msg Hne Hlen. unfold vig_enc.
  rewrite senc_hom.
  apply senc_ext. intro i.
  assert (Hlen1 : (0 < length k1)%nat)
    by (destruct k1; [ contradiction | simpl; lia ]).
  unfold vig_sched.
  rewrite kadd_length by exact Hlen.
  set (r := (i mod length k1)%nat).
  assert (Hr : (r < length k1)%nat) by (apply Nat.mod_upper_bound; lia).
  rewrite kadd_nth by (first [ exact Hr | exact Hlen ]).
  rewrite <- Hlen. reflexivity.
Qed.

(** ** The textbook test vector, by computation *)

(* ATTACKATDAWN *)
Definition msg_ATTACK : list Z := [0;19;19;0;2;10;0;19;3;0;22;13].
(* LEMON *)
Definition key_LEMON : list Z := [11;4;12;14;13].
(* LXFOPVEFRNHR *)
Definition ct_LXFOP : list Z := [11;23;5;14;15;21;4;5;17;13;7;17].

Theorem vig_test_vector : vig_enc key_LEMON msg_ATTACK = ct_LXFOP.
Proof. vm_compute. reflexivity. Qed.

Theorem vig_test_vector_roundtrip : vig_dec key_LEMON ct_LXFOP = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.

(** ** One-time-pad: the perfect-secrecy key-existence fact, at the symbol level *)

(** For any plaintext symbol [x] and any target ciphertext symbol [c], exactly one shift key
    takes [x] to [c] (namely [c - x]).  This is the crux of Shannon perfect secrecy, inherited
    directly from the reusable [CipherTheory.mshift_key_exists]; the full counting/uniformity is
    witnessed exhaustively in ciphering/cas/03_perfect_secrecy.gp. *)
Corollary otp_symbol_key :
  forall x c, letter c -> mshift m26 ((c - x) mod m26) x = c.
Proof. intros x c Hc. apply mshift_key_exists. exact Hc. Qed.
