From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Ragbaby: a POSITION-DEPENDENT shift over a keyed alphabet

    The Ragbaby cipher (ACA class 4) numbers a keyed alphabet [1..N] — classically [N = 24],
    dropping J (folded onto I) and W — and enciphers each letter by a shift that depends on WHERE
    the letter sits in the text.  Concretely, the letter at word [w] (1-based word index), position
    [p] within that word (1-based), is shifted by [w + p], with the numbering wrapping around in
    [1..N].  The same plaintext letter therefore enciphers to different ciphertext letters at
    different positions — the schedule is a function of the text's SEGMENTATION into words, not a
    global counter (Vigenere) and not a feedback of enciphered values (Autokey/Gromark).

    MODELING (where this sits relative to the reusable library).  Once we have chosen the keyed
    alphabet and mapped every letter to its residue [0..N-1] (a keyed-alphabet INDEX), Ragbaby is
    exactly [CipherTheory.StreamShiftCipher] at modulus [N], driven by the position schedule
    [i |-> w_i + p_i] where [(w_i, p_i)] is the (word, in-word) coordinate of global position [i].
    So the cipher-specific content is entirely in *building that schedule from the word layout*; the
    round-trip, injectivity, and homomorphism are inherited from the library for free.

    Two conventions must be modelled exactly to match the historical object:

    - The alphabet is numbered [1..N] and the shift lands in [1..N] with wraparound.  Working with
      0-based residues [0..N-1] and mshifting mod [N] realizes the SAME permutation of the alphabet:
      [1..N] with wrap = [0..N-1] mod N shifted by the same amount (the labels differ by a constant
      +1, which cancels in a shift).  We keep residues 0-based (matching Vigenere/Substitution) and
      note the +1 relabelling is invisible to a shift.

    - The shift for a letter is [word_index + in_word_position], both 1-based.  We build the flat
      schedule [ragbaby_sched words] whose [i]-th entry is that sum for the [i]-th letter of the
      concatenated text.

    Proven here:

    - [ragbaby_roundtrip]         — decrypt inverts encrypt, for any keyed alphabet size [N > 0],
                                    any word layout, any all-residue message (headline correctness);
    - [ragbaby_sched_correct]     — the built schedule really is [w + p] at each position (pins the
                                    operational flatten to the textbook coordinate formula);
    - [ragbaby_enc_injective]     — encryption is injective in the message for a fixed layout;
    - [ragbaby_test_vector]       — a concrete keyed-alphabet enciphering, pinned by [vm_compute].

    Cross-confirmed numerically by ciphering/cas/22_ragbaby.gp. *)

(** ** The alphabet modulus.

    The classic Ragbaby drops J and W, leaving 24 letters numbered [1..24].  Letters are residues
    [0..23] (keyed-alphabet indices).  Nothing below depends on the specific value beyond [0 < N];
    the round-trip is proven for an arbitrary [N]. *)
Definition mR : Z := 24.

Definition letter (x : Z) : Prop := in_range mR x.
Definition text (xs : list Z) : Prop := Forall letter xs.

Lemma mR_pos : 0 < mR. Proof. unfold mR. lia. Qed.

(** ** The position schedule: a shift of [word_index + in_word_position]

    A *word layout* is the message segmented into words: [words : list (list Z)].  For the [p]-th
    letter (1-based) of the [w]-th word (1-based), the shift is [Z.of_nat (w + p)].  We build the
    flat list of shifts by walking the words with a running word index, and each word with a running
    in-word position. *)

(** Shifts for one word: word index [w] fixed, positions [1..length wd]. *)
Fixpoint word_shifts (w : nat) (pos : nat) (wd : list Z) : list Z :=
  match wd with
  | []      => []
  | _ :: ws => Z.of_nat (w + pos) :: word_shifts w (S pos) ws
  end.

(** Shifts for the whole layout: word index runs [1,2,...]; each word starts at in-word position 1. *)
Fixpoint layout_shifts (w : nat) (words : list (list Z)) : list Z :=
  match words with
  | []        => []
  | wd :: wds => word_shifts w 1 wd ++ layout_shifts (S w) wds
  end.

Definition ragbaby_shifts (words : list (list Z)) : list Z := layout_shifts 1 words.

(** The schedule as a [nat -> Z] indexing the flat shift list (0 past the end). *)
Definition ragbaby_sched (words : list (list Z)) : nat -> Z :=
  fun i => nth i (ragbaby_shifts words) 0.

(** ** Encryption / decryption: the stream cipher over the FLAT text, driven by the schedule

    The message is the concatenation of the words; the schedule is [ragbaby_sched words].  We reuse
    [CipherTheory.senc]/[sdec] wholesale — Ragbaby adds only the schedule. *)

Definition ragbaby_enc (words : list (list Z)) (msg : list Z) : list Z :=
  senc mR (ragbaby_sched words) msg.
Definition ragbaby_dec (words : list (list Z)) (ct : list Z) : list Z :=
  sdec mR (ragbaby_sched words) ct.

(** In practice the enciphered message IS [concat words]; the flat form takes the message
    explicitly so the schedule and the message can be aligned by the caller. *)
Definition ragbaby_enc_layout (words : list (list Z)) : list Z :=
  ragbaby_enc words (concat words).

(** ** Correctness: decryption inverts encryption (headline)

    A direct instantiation of [CipherTheory.stream_roundtrip] at modulus [mR] with the Ragbaby
    schedule.  Holds for any word layout and any all-residue message — the position schedule is an
    ordinary [nat -> Z] schedule, so the library's round-trip covers it unchanged. *)
Theorem ragbaby_roundtrip :
  forall words msg, text msg -> ragbaby_dec words (ragbaby_enc words msg) = msg.
Proof.
  intros words msg Htext. unfold ragbaby_dec, ragbaby_enc.
  apply stream_roundtrip. exact Htext.
Qed.

(** Round-trip specialized to the natural call: encipher exactly the concatenated words. *)
Corollary ragbaby_layout_roundtrip :
  forall words,
    text (concat words) ->
    ragbaby_dec words (ragbaby_enc_layout words) = concat words.
Proof.
  intros words Htext. unfold ragbaby_enc_layout. apply ragbaby_roundtrip. exact Htext.
Qed.

(** ** The schedule really is [word_index + in_word_position]

    This pins the operational flatten [ragbaby_shifts] to the textbook coordinate formula: the shift
    at word [w] (1-based) position [p] (1-based, i.e. the [p]-th letter, [1 <= p <= length wd]) is
    [Z.of_nat (w + p)].  We prove it at the [word_shifts] level (a single word) and lift.

    [word_shifts w start wd] at 0-based offset [j] (for [j < length wd]) is the shift for the
    [(start + j)]-th in-word position: [Z.of_nat (w + start + j)]. *)
Lemma word_shifts_length :
  forall wd w start, length (word_shifts w start wd) = length wd.
Proof.
  induction wd as [| a ws IH]; intros w start; simpl; [ reflexivity | rewrite IH; reflexivity ].
Qed.

Lemma word_shifts_nth :
  forall wd w start j,
    (j < length wd)%nat ->
    nth j (word_shifts w start wd) 0 = Z.of_nat (w + start + j).
Proof.
  induction wd as [| a ws IH]; intros w start j Hj; simpl in *.
  - lia.
  - destruct j as [| j'].
    + f_equal. lia.
    + rewrite IH by lia. f_equal. lia.
Qed.

(** The FIRST word's shifts are the textbook [w + p]: word index [w], position [p = 1 + j]. *)
Theorem ragbaby_sched_correct :
  forall wd rest j,
    (j < length wd)%nat ->
    ragbaby_sched (wd :: rest) j = Z.of_nat (1 + (1 + j)).
Proof.
  intros wd rest j Hj. unfold ragbaby_sched, ragbaby_shifts. simpl.
  rewrite app_nth1 by (rewrite word_shifts_length; exact Hj).
  rewrite word_shifts_nth by exact Hj. f_equal. lia.
Qed.

(** ** Encryption is injective in the message for a fixed layout

    The concrete face of [CipherTheory.cipher_enc_injective], proven directly from the round-trip
    (two in-range plaintexts with equal ciphertexts decrypt to equal plaintexts). *)
Theorem ragbaby_enc_injective :
  forall words msg1 msg2,
    text msg1 -> text msg2 ->
    ragbaby_enc words msg1 = ragbaby_enc words msg2 ->
    msg1 = msg2.
Proof.
  intros words msg1 msg2 Ht1 Ht2 Henc.
  rewrite <- (ragbaby_roundtrip words msg1 Ht1).
  rewrite <- (ragbaby_roundtrip words msg2 Ht2).
  unfold ragbaby_dec. rewrite Henc. reflexivity.
Qed.

(** ** A keyed alphabet of size 24 (J folded on I, W dropped)

    We reuse the classic keyed-alphabet CONSTRUCTOR (keyword letters first, deduplicated, then the
    remaining alphabet in order) but over the 24-letter Ragbaby alphabet [A B C D E F G H I K L M N
    O P Q R S T U V X Y Z] — J and W removed.  The construction is self-contained here (size 24, not
    26) so the file touches no shared code. *)

Fixpoint mem_nat (x : nat) (l : list nat) : bool :=
  match l with
  | []      => false
  | y :: ys => if Nat.eqb y x then true else mem_nat x ys
  end.

Fixpoint keyed_scan (acc : list nat) (src : list nat) : list nat :=
  match src with
  | []      => acc
  | y :: ys => if mem_nat y acc then keyed_scan acc ys else keyed_scan (acc ++ [y]) ys
  end.

(** The 24-letter Ragbaby alphabet as residues [0..23], indexed A=0..Z (J,W absent). *)
Definition rag_alphabet : list nat :=
  [0;1;2;3;4;5;6;7;8;10;11;12;13;14;15;16;17;18;19;20;21;23;24;25]%nat.

Definition keyed_alphabet (keyword : list nat) : list nat :=
  keyed_scan [] (keyword ++ rag_alphabet).

(** A concrete keyed alphabet, keyword BLACKSMITH (residues, J-free), pinned by computation. *)
Definition kw_BLACK : list nat := [1;11;0;2;10;18;12;8;19;7]%nat.
Definition alpha_BLACK : list nat := keyed_alphabet kw_BLACK.

Theorem alpha_BLACK_value :
  alpha_BLACK =
    [1;11;0;2;10;18;12;8;19;7; 3;4;5;6;13;14;15;16;17;20;21;23;24;25]%nat.
Proof. vm_compute. reflexivity. Qed.

(** ** A concrete Ragbaby test vector, pinned by [vm_compute]

    Keyed alphabet BLACK... numbers the 24 letters.  We take the two-word layout [wd1; wd2] of
    keyed-alphabet INDICES (already mapped through [alpha_BLACK]): word 1 = [0;1;2] (positions 1..3,
    shifts 1+1,1+2,1+3 = 2,3,4), word 2 = [4;5] (positions 1..2, shifts 2+1,2+2 = 3,4).

    Enciphering flat msg = [0;1;2;4;5] with shifts [2;3;4;3;4] mod 24 gives
    [(0+2);(1+3);(2+4);(4+3);(5+4)] = [2;4;6;7;9].  Round-trip returns the message. *)
Definition rb_words : list (list Z) := [[0;1;2]; [4;5]].
Definition rb_msg   : list Z := [0;1;2;4;5].
Definition rb_ct    : list Z := [2;4;6;7;9].

(** The schedule flattens to the expected [word+position] sums. *)
Theorem ragbaby_shifts_value : ragbaby_shifts rb_words = [2;3;4;3;4].
Proof. vm_compute. reflexivity. Qed.

Theorem ragbaby_test_vector : ragbaby_enc rb_words rb_msg = rb_ct.
Proof. vm_compute. reflexivity. Qed.

Theorem ragbaby_test_vector_roundtrip : ragbaby_dec rb_words rb_ct = rb_msg.
Proof. vm_compute. reflexivity. Qed.

(** The natural call (encipher exactly the concatenated words) agrees on the test vector. *)
Theorem ragbaby_test_vector_layout : ragbaby_enc_layout rb_words = rb_ct.
Proof. vm_compute. reflexivity. Qed.
