From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.

Open Scope Z_scope.

(** * RimekeyFigShift: a Baudot / telegraph FIGURE-SHIFT encoding layer over Rimekey

    The alphabet-size study ([notes/alphabet-expansion.md], THEORY sec 15) recommended NOT
    enlarging the [26 x 26] tabula recta to [52 x 52] to carry case/digits — the bigger square is
    no longer memorizable and introduces glyph confusion (0/O, 1/I/l, ...) — but instead to encode
    mixed case / digits INSIDE the 26-letter square using a reserved SHIFT symbol, exactly as the
    5-bit Baudot teleprinter code did (its LTRS / FIGS shift characters flip between a letters bank
    and a figures bank).

    This file formalizes that layer as a pure PRE-ENCODING that is ORTHOGONAL to the cipher:

      source symbols  --encode-->  a 26-letter residue stream  --Rimekey-->  ciphertext.

    The encoder threads a one-bit MODE (Letters / Figures).  A source symbol that belongs to the
    current mode's bank is emitted as a single residue (its rank 0..24 in that bank).  A symbol from
    the OTHER bank is preceded by the reserved SHIFT residue [25], which toggles the mode; runs in
    the same bank thus share one shift.  Decoding is the mirror: read residues, on a [25] toggle the
    mode, otherwise emit the bank symbol at that rank.

    ** What is proven (all 0-axiom).
    - [figshift_roundtrip]        : [decode m0 (encode m0 msg) = msg] for any well-formed mixed
                                    message and any start mode — the encoding layer is lossless.
    - [figshift_cipher_roundtrip] : encode -> Rimekey2 -> Rimekey2-dec -> decode = identity.  The
                                    SHIFT symbol is just a plaintext letter (residue 25) to the
                                    cipher, so the layer INHERITS Rimekey2's round-trip unchanged;
                                    the cipher is applied to a [text] (all residues in [0,26)).
    - [figshift_stream_is_text]   : the encoded stream is a valid 26-letter [text] — the square the
                                    cipher runs on stays exactly [26 x 26]; nothing here touches the
                                    modulus.  (Security is INHERITED, not improved: Rimekey2's
                                    ciphertext-only defeat / affine 2-crib / ~26-crib KP ceiling all
                                    transfer verbatim, because the cipher sees an ordinary letter
                                    stream — see the report paragraph.)
    - [encode_length_bound]       : the overhead is BOUNDED by the number of mode SWITCHES, i.e. at
                                    most one extra residue per contiguous run in the other bank
                                    ([2] shift symbols per figures run there and back, NOT per
                                    figure): [length (encode m0 msg) <= length msg + switches m0 msg].

    Honest scope (recorded in the note): figure-shift PRESERVES security, it does not add any; and a
    corrupted SHIFT residue flips the mode for a whole run (an ENCODING-layer error, unbounded —
    unlike the cipher layer's bounded {j,j+1,j+2} self-sync window).  It is the right tool when
    case/digits are RARE; digit-dense text should use a natively larger alphabet instead. *)

(** ** The source alphabet: two banks of 25 symbols each, plus mode.

    We model an ABSTRACT source symbol as a [mode] tag (which bank it lives in) together with a
    RANK [0..24] within that bank.  Concretely one reads Letters = lowercase [a..y]-style ranks and
    Figures = digits / uppercase ranks; the proofs are generic over the interpretation.  Rank must
    be a residue in [0,25): the 26th residue [25] is reserved as the SHIFT symbol and is NOT a bank
    symbol, which is what makes decode unambiguous. *)

Inductive mode : Type := Letters | Figures.

Definition mode_eqb (a b : mode) : bool :=
  match a, b with Letters, Letters => true | Figures, Figures => true | _, _ => false end.

Definition toggle (m : mode) : mode :=
  match m with Letters => Figures | Figures => Letters end.

(** The residue [encode] emits to signal "switch bank"; [25] is outside the [0..24] rank range so a
    decoder can never confuse it with a bank symbol. *)
Definition SHIFT : Z := 25.

(** A source symbol: which bank, and a rank in [0,25) within it. *)
Record symbol : Type := Sym { sym_mode : mode; sym_rank : Z }.

(** Well-formed source symbol: its rank is a genuine bank index [0..24] (so it never equals the
    reserved [SHIFT = 25]). *)
Definition wf_symbol (s : symbol) : Prop := 0 <= sym_rank s < 25.
Definition wf_msg (msg : list symbol) : Prop := Forall wf_symbol msg.

(** ** Encoding: thread the current mode; prepend [SHIFT] exactly when the mode must change. *)
Fixpoint encode_aux (cur : mode) (msg : list symbol) : list Z :=
  match msg with
  | [] => []
  | s :: rest =>
      if mode_eqb (sym_mode s) cur
      then sym_rank s :: encode_aux cur rest
      else SHIFT :: sym_rank s :: encode_aux (sym_mode s) rest
  end.

Definition encode (m0 : mode) (msg : list symbol) : list Z := encode_aux m0 msg.

(** ** Decoding: read residues; a [SHIFT] toggles the mode, any other residue is a bank symbol at
    that rank in the CURRENT mode.  A trailing lone [SHIFT] (mode toggle with nothing after) decodes
    to the empty tail — it never occurs in a well-formed [encode] output. *)
Fixpoint decode_aux (cur : mode) (zs : list Z) : list symbol :=
  match zs with
  | [] => []
  | z :: rest =>
      if Z.eqb z SHIFT
      then match rest with
           | [] => []
           | r :: rest' => Sym (toggle cur) r :: decode_aux (toggle cur) rest'
           end
      else Sym cur z :: decode_aux cur rest
  end.

Definition decode (m0 : mode) (zs : list Z) : list symbol := decode_aux m0 zs.

(** ** Lossless round-trip of the ENCODING layer (any start mode, any well-formed message).

    The engine: [decode] undoes each [encode] step.  A same-mode symbol emits its rank (not
    [SHIFT], since [rank < 25]) and decodes back in the current mode; an other-mode symbol emits
    [SHIFT] then its rank, and decode toggles then reads the rank in the new mode.  The mode carried
    into the recursive call matches on both sides in each branch. *)
Lemma figshift_roundtrip_aux :
  forall msg cur, wf_msg msg -> decode_aux cur (encode_aux cur msg) = msg.
Proof.
  induction msg as [| s rest IH]; intros cur Hwf.
  - reflexivity.
  - inversion Hwf as [| ? ? Hs Hrest]; subst.
    unfold wf_symbol in Hs. destruct s as [sm sr]; simpl in Hs.
    cbn [encode_aux sym_mode sym_rank]. destruct (mode_eqb sm cur) eqn:Emode.
    + (* same mode: rank is emitted directly; rank <> SHIFT since rank < 25 *)
      assert (Hne : Z.eqb sr SHIFT = false)
        by (apply Z.eqb_neq; unfold SHIFT; lia).
      cbn [decode_aux]. rewrite Hne.
      rewrite IH by exact Hrest.
      (* reconstruct s: its mode equals cur (mode_eqb true), its rank is the residue *)
      destruct sm, cur; simpl in Emode; try discriminate; reflexivity.
    + (* other mode: SHIFT then rank; decode toggles then reads rank in new mode.
         Since [sm <> cur], [toggle cur = sm], so decode's recursion is [decode_aux sm ...]
         matching encode's [encode_aux sm ...] — resolve by case-splitting the two modes. *)
      cbn [decode_aux].
      assert (HshEq : Z.eqb SHIFT SHIFT = true) by (apply Z.eqb_refl).
      rewrite HshEq.
      destruct sm, cur; simpl in Emode; try discriminate;
        cbn [toggle]; rewrite IH by exact Hrest; reflexivity.
Qed.

Theorem figshift_roundtrip :
  forall m0 msg, wf_msg msg -> decode m0 (encode m0 msg) = msg.
Proof.
  intros m0 msg Hwf. unfold decode, encode. apply figshift_roundtrip_aux. exact Hwf.
Qed.

(** ** The encoded stream is a valid 26-letter [text] — the cipher square stays [26 x 26].

    Every residue [encode] emits is either a bank rank ([0..24], well-formed) or the reserved
    [SHIFT = 25]; all lie in [0,26).  So Rimekey runs on an ordinary [text] over the SAME modulus
    [m26]; the figure-shift layer never enlarges the alphabet. *)
Lemma figshift_stream_is_text_aux :
  forall msg cur, wf_msg msg -> text (encode_aux cur msg).
Proof.
  induction msg as [| s rest IH]; intros cur Hwf.
  - constructor.
  - inversion Hwf as [| ? ? Hs Hrest]; subst.
    unfold wf_symbol in Hs.
    simpl. destruct (mode_eqb (sym_mode s) cur) eqn:Emode.
    + constructor.
      * unfold letter, in_range, m26. lia.
      * apply IH. exact Hrest.
    + constructor.
      * unfold letter, in_range, m26, SHIFT. lia.
      * constructor.
        -- unfold letter, in_range, m26. lia.
        -- apply IH. exact Hrest.
Qed.

Theorem figshift_stream_is_text :
  forall m0 msg, wf_msg msg -> text (encode m0 msg).
Proof.
  intros m0 msg Hwf. unfold encode. apply figshift_stream_is_text_aux. exact Hwf.
Qed.

(** ** Full round-trip THROUGH the cipher (encode -> Rimekey2 -> dec -> decode = id).

    The SHIFT symbol is, to Rimekey2, just the plaintext letter [Z]/residue [25]: the cipher is
    applied to the [text] [encode m0 msg] and inverted by [rimekey2_dec] (its round-trip holds for
    ANY keyed alphabet [pi] and needs only [text]), after which [decode] undoes the encoding layer.
    Security is INHERITED verbatim — the cipher sees an ordinary letter stream — not improved. *)
Theorem figshift_cipher_roundtrip :
  forall pi m0 primer msg,
    wf_msg msg ->
    decode m0 (rimekey2_dec pi primer (rimekey2_enc pi primer (encode m0 msg))) = msg.
Proof.
  intros pi m0 primer msg Hwf.
  rewrite rimekey2_roundtrip by (apply figshift_stream_is_text; exact Hwf).
  apply figshift_roundtrip. exact Hwf.
Qed.

(** ** Overhead bound: extra symbols = mode SWITCHES, not per-figure.

    [switches cur msg] counts the mode changes as [encode] walks [msg] from [cur]: a symbol in the
    current bank costs 0, a symbol in the other bank costs 1 (and moves the mode).  This is EXACTLY
    the number of [SHIFT] residues [encode] emits, so the encoded length is [length msg + switches].
    A contiguous run of [r] figures inside letters therefore costs ONE shift to enter (and one more
    to leave when letters resume), i.e. [2] per figures run — NOT [2] per figure. *)
Fixpoint switches (cur : mode) (msg : list symbol) : nat :=
  match msg with
  | [] => 0
  | s :: rest =>
      if mode_eqb (sym_mode s) cur
      then switches cur rest
      else S (switches (sym_mode s) rest)
  end.

(** Exact accounting: encoded length is the message length plus the number of switches. *)
Lemma encode_length_exact :
  forall msg cur, length (encode_aux cur msg) = (length msg + switches cur msg)%nat.
Proof.
  induction msg as [| s rest IH]; intros cur.
  - reflexivity.
  - simpl. destruct (mode_eqb (sym_mode s) cur) eqn:Emode.
    + simpl. rewrite IH. reflexivity.
    + simpl. rewrite IH. lia.
Qed.

(** The headline bound: overhead is at most the switch count. *)
Theorem encode_length_bound :
  forall m0 msg, (length (encode m0 msg) <= length msg + switches m0 msg)%nat.
Proof.
  intros m0 msg. unfold encode. rewrite encode_length_exact. lia.
Qed.

(** Switches never exceed the message length (each switch is charged to a distinct symbol) — so in
    the very worst case (every symbol alternates banks) the overhead at most DOUBLES the length; in
    the common case (rare figures in long letter runs) it is negligible. *)
Lemma switches_le_length :
  forall msg cur, (switches cur msg <= length msg)%nat.
Proof.
  induction msg as [| s rest IH]; intros cur.
  - reflexivity.
  - simpl. destruct (mode_eqb (sym_mode s) cur); simpl.
    + specialize (IH cur). lia.
    + specialize (IH (sym_mode s)). lia.
Qed.

Theorem encode_length_worstcase :
  forall m0 msg, (length (encode m0 msg) <= 2 * length msg)%nat.
Proof.
  intros m0 msg. unfold encode. rewrite encode_length_exact.
  pose proof (switches_le_length msg m0). lia.
Qed.

(** *** A run of figures inside letters costs exactly TWO shifts (enter + leave), NOT two per
    figure.  Concretely: [k] letters, then [r >= 1] figures, then more letters, starting in
    [Letters], incurs exactly [2] switches regardless of [r] — the per-run (not per-symbol) claim,
    pinned as a computable lemma so the CAS witness can check the identical accounting. *)
Definition mk (m : mode) (r : Z) : symbol := Sym m r.

Lemma figures_run_costs_two :
  forall r1 r2 r3 r4,
    switches Letters
      [ mk Letters r1; mk Figures r2; mk Figures r3; mk Letters r4 ] = 2%nat.
Proof. intros. reflexivity. Qed.

(** And the overhead for that run is 2 residues regardless of the run length: encoding the same
    shape with a LONGER figures run ([r] figures) still emits exactly two [SHIFT]s. *)
Lemma figures_run_len_short :
  length (encode Letters
    [ mk Letters 0; mk Figures 1; mk Figures 2; mk Letters 3 ]) = 6%nat.
Proof. reflexivity. Qed.

Lemma figures_run_len_long :
  length (encode Letters
    [ mk Letters 0; mk Figures 1; mk Figures 2; mk Figures 3; mk Figures 4; mk Letters 5 ])
    = 8%nat.
Proof. reflexivity. Qed.

(** Both add exactly [2] over their symbol count (6 = 4+2, 8 = 6+2): the +2 is per RUN, invariant
    in the run length. *)

(** ** A concrete end-to-end test vector (pinned; matches [cas/50_figshift.gp]).

    Mixed message: [a b 1 2 c] modeled as Letters(0), Letters(1), Figures(1), Figures(2),
    Letters(2].  Starting in Letters, encode inserts a SHIFT before the first figure and a SHIFT
    before returning to letters:
        [0; 1; 25; 1; 2; 25; 2]   (length 7 = 5 symbols + 2 switches).
    Round-trips through the encoding layer and (with [pi_swap01]) through Rimekey2. *)
Definition demo_msg : list symbol :=
  [ mk Letters 0; mk Letters 1; mk Figures 1; mk Figures 2; mk Letters 2 ].

Lemma demo_wf : wf_msg demo_msg.
Proof.
  unfold wf_msg, demo_msg.
  repeat (constructor; [ unfold wf_symbol; simpl; lia | ]). constructor.
Qed.

Theorem demo_encode_value :
  encode Letters demo_msg = [0; 1; 25; 1; 2; 25; 2].
Proof. reflexivity. Qed.

Theorem demo_encode_length :
  length (encode Letters demo_msg) = (length demo_msg + 2)%nat.
Proof. reflexivity. Qed.

Theorem demo_layer_roundtrip :
  decode Letters (encode Letters demo_msg) = demo_msg.
Proof. reflexivity. Qed.

Theorem demo_cipher_roundtrip :
  decode Letters
    (rimekey2_dec pi_swap01 primer00
       (rimekey2_enc pi_swap01 primer00 (encode Letters demo_msg)))
  = demo_msg.
Proof. apply figshift_cipher_roundtrip. apply demo_wf. Qed.
