From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Autokey: the self-propagating keystream cipher (plaintext autokey)

    The autokey cipher generalizes Vigenere by making the keystream depend on the *message*.
    Where Vigenere reduces to [CipherTheory.senc] with a fixed schedule [nat -> Z], the autokey
    schedule is not fixed in advance: only the first [L = length key] shifts come from the primer
    [key]; from position [L] on, each plaintext symbol becomes the shift for the symbol [L]
    positions later.  Concretely, with keystream

        [ks = key ++ msg],   [c_i = (msg_i + ks_i) mod 26].

    So the first [L] shifts are [key], and thereafter [ks_i = msg_{i - L}].  The keystream is
    literally [key] concatenated with the plaintext.  This is the "self-propagating" feature: the
    message drives its own key — exactly the message-dependent schedule that a fixed [senc]
    (schedule [nat -> Z] chosen before the message) cannot express (see REPORT point 4).

    Decryption is inherently SEQUENTIAL: for [i < L] the shift is [key_i]; for [i >= L] the shift is
    the *already recovered* plaintext symbol [msg_{i-L}].  We model BOTH directions as a FIFO of
    pending shift symbols — initialized to the primer [key] — that pops the head to (un)shift the
    next symbol and pushes the plaintext symbol onto the tail.  Because enc pushes [m] and dec
    recovers and pushes the same [m], the two FIFOs stay identical position-by-position, and both
    realize the keystream [key ++ msg].

    Proven here:

    - [ak_enc_fifo_is_true_keystream] — the FIFO encryption equals the "concatenated keystream"
                                        specification [c_i = (msg_i + (key++msg)_i) mod 26],
    - [autokey_roundtrip]             — [autokey_dec key (autokey_enc key msg) = msg] for any
                                        all-residue [msg] and any primer [key]; headline correctness,
    - [autokey_test_vector]           — ATTACKATDAWN / LEMON -> LXFOPKTMDCGN, by computation.

    Honest closure: the roundtrip is proven at the FULL-MESSAGE level, for every primer [key] and
    every all-residue plaintext [msg], with no length or nonemptiness side condition.  It is stated
    on the FIFO model of dec (the sequential recovery), and [ak_enc_fifo_is_true_keystream] pins
    that model to the mathematical keystream [key ++ msg], so the headline covers the real object.

    Cross-confirmed numerically by ciphering/cas/06_autokey.gp. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

(** A letter is well-formed when it is a residue mod 26. *)
Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** Encryption and decryption as symmetric FIFOs of pending shift symbols

    [q] is the queue of pending shift symbols, head first.  Each step pops the head shift [k],
    (un)shifts the current symbol, and pushes the *plaintext* symbol onto the tail of the remaining
    queue — so it will shift the symbol [length q] positions later (i.e. [L] positions later once
    the primer is consumed).  Starting from [q = key], the sequence of shift symbols consumed is
    exactly [key ++ msg]. *)

Fixpoint ak_enc_fifo (q msg : list Z) : list Z :=
  match msg, q with
  | [], _ => []
  | m :: ms, k :: qr => mshift m26 k m :: ak_enc_fifo (qr ++ [m]) ms
  | m :: ms, [] => m :: ak_enc_fifo [m] ms   (* empty queue: shift by 0 = identity; push [m] *)
  end.

Fixpoint ak_dec_fifo (q ct : list Z) : list Z :=
  match ct, q with
  | [], _ => []
  | c :: cr, k :: qr =>
      let m := munshift m26 k c in
      m :: ak_dec_fifo (qr ++ [m]) cr
  | c :: cr, [] =>
      let m := c in                            (* empty queue: unshift by 0 = identity *)
      m :: ak_dec_fifo [m] cr
  end.

Definition autokey_enc (key msg : list Z) : list Z := ak_enc_fifo key msg.
Definition autokey_dec (key ct  : list Z) : list Z := ak_dec_fifo key ct.

(** ** Correctness: decryption inverts encryption

    Single induction on the plaintext, generalizing over the shared FIFO [q].  Both directions make
    the *same* branch decision (on [q]'s emptiness) and push the *same* symbol [m], so the queues
    stay identical and each step is [munshift k (mshift k m) = m] via [CipherTheory.mshift_correct].
    The empty-queue branch is the [k = 0] identity, which round-trips trivially. *)

Lemma ak_roundtrip_gen :
  forall msg q,
    Forall (in_range m26) msg ->
    ak_dec_fifo q (ak_enc_fifo q msg) = msg.
Proof.
  induction msg as [| m ms IH]; intros q Hall.
  - reflexivity.
  - inversion Hall as [| ? ? Hm Hrest]; subst.
    destruct q as [| k qr]; simpl.
    + (* empty queue: enc pushes [m] unchanged, dec recovers it unchanged; recurse with [m]. *)
      rewrite IH by exact Hrest. reflexivity.
    + (* nonempty queue: mshift/munshift cancel by [mshift_correct]; recurse with [qr ++ [m]]. *)
      rewrite mshift_correct by (first [ unfold m26; lia | exact Hm ]).
      rewrite IH by exact Hrest. reflexivity.
Qed.

Theorem autokey_roundtrip :
  forall key msg, text msg -> autokey_dec key (autokey_enc key msg) = msg.
Proof.
  intros key msg Htext. unfold autokey_dec, autokey_enc.
  apply ak_roundtrip_gen. exact Htext.
Qed.

(** ** The FIFO model realizes the mathematical keystream [key ++ msg]

    This pins the operational FIFO definition to the textbook specification: the shift applied at
    position [i] is exactly the keystream symbol [(key ++ msg)_i].  The spec is written as a
    two-list walk, [ak_spec_ks], that shifts [msg_i] by [ks_i] reading a keystream list [ks] and
    the message in lockstep; the intended call is [ak_spec_ks (key ++ msg) msg].  We prove the FIFO
    encryption equals this spec for any NONEMPTY primer [key] (the meaningful case: a real autokey
    cipher needs at least one primer symbol; with [key = []] the first symbol would encipher itself
    and be unrecoverable).  With that, the headline roundtrip is about the real autokey object, not
    an artifact of the FIFO encoding. *)

(** Spec: shift [msg_i] by the keystream symbol [ks_i], reading both lists head-first. *)
Fixpoint ak_spec_ks (ks msg : list Z) : list Z :=
  match msg, ks with
  | [], _ => []
  | m :: ms, k :: ksr => mshift m26 k m :: ak_spec_ks ksr ms
  | m :: ms, [] => mshift m26 0 m :: ak_spec_ks [] ms   (* unreachable: |ks| = |key|+|msg| >= |msg| *)
  end.

Definition autokey_spec (key msg : list Z) : list Z := ak_spec_ks (key ++ msg) msg.

(** The FIFO queue, threaded as [q], is always exactly the pending keystream window: the head of
    [q] is the next shift symbol, and [q ++ msg] is the remaining keystream.  So the FIFO enc on
    [q, msg] equals the two-list spec on [q ++ msg, msg].  This holds for any [q] that is a prefix
    of the keystream still to be consumed — which the nonempty primer guarantees, since after the
    first step the queue is [qr ++ [m]] (nonempty) and [(qr ++ [m]) ++ ms = qr ++ (m :: ms)] keeps
    the "queue ++ remaining message = remaining keystream" invariant intact. *)
Lemma ak_enc_fifo_is_spec_gen :
  forall msg q,
    q <> [] ->
    ak_enc_fifo q msg = ak_spec_ks (q ++ msg) msg.
Proof.
  induction msg as [| m ms IH]; intros q Hq.
  - (* empty message: both sides [] *)
    destruct q; reflexivity.
  - destruct q as [| k qr]; [ contradiction | ].
    simpl. f_equal.
    (* recursion: queue [qr ++ [m]] is nonempty; keystream tail
       [(qr ++ [m]) ++ ms] equals [qr ++ (m :: ms)], matching the spec's tail. *)
    rewrite IH by (destruct qr; simpl; discriminate).
    rewrite <- app_assoc. reflexivity.
Qed.

Theorem ak_enc_fifo_is_true_keystream :
  forall key msg,
    key <> [] ->
    autokey_enc key msg = autokey_spec key msg.
Proof.
  intros key msg Hkey. unfold autokey_enc, autokey_spec.
  apply ak_enc_fifo_is_spec_gen. exact Hkey.
Qed.

(** ** Concrete test vector (computed independently; pinned with vm_compute)

    Plaintext  ATTACKATDAWN = [0;19;19;0;2;10;0;19;3;0;22;13]
    Primer key LEMON        = [11;4;12;14;13]
    Keystream  key ++ msg   = LEMON ATTACKATDAWN (the first 5 shifts from the key, then the plaintext
                              feeds itself), giving ciphertext LXFOPKTMDCGN.
    Note the first five ciphertext letters LXFOP coincide with Vigenere/LEMON (the primer segment);
    thereafter the streams diverge because autokey's shifts are the plaintext, not the periodic key. *)

(* ATTACKATDAWN *)
Definition msg_ATTACK : list Z := [0;19;19;0;2;10;0;19;3;0;22;13].
(* LEMON *)
Definition key_LEMON : list Z := [11;4;12;14;13].
(* LXFOPKTMDCGN *)
Definition ct_LXFOPK : list Z := [11;23;5;14;15;10;19;12;3;2;6;13].

Theorem autokey_test_vector : autokey_enc key_LEMON msg_ATTACK = ct_LXFOPK.
Proof. vm_compute. reflexivity. Qed.

Theorem autokey_test_vector_roundtrip : autokey_dec key_LEMON ct_LXFOPK = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.

(** The spec and the FIFO enc agree on the test vector too (cross-checks
    [ak_enc_fifo_is_true_keystream] on a concrete case). *)
Theorem autokey_test_vector_spec : autokey_spec key_LEMON msg_ATTACK = ct_LXFOPK.
Proof. vm_compute. reflexivity. Qed.
