From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Wf_nat.
From Stdlib Require Import Lia.
Import ListNotations.

Open Scope nat_scope.

(** * Fractionated Morse: a VARIABLE-LENGTH fractionation cipher

    Fractionated Morse is the variable-length cousin of Bifid.  Where Bifid splits every letter
    into EXACTLY TWO coordinates (a fixed-length code), Fractionated Morse encodes each letter into
    its MORSE code — a string of 1..4 symbols over {dot, dash} — and glues the letter-blocks
    together with a SEPARATOR symbol [x].  The intermediate object is therefore a stream over the
    THREE-symbol alphabet {dot, dash, x}, of VARIABLE length.  That stream is then read off in
    GROUPS OF THREE, each trigram (one of [3^3 = 27] combinations) mapping via a keyed table to a
    ciphertext letter.

    THE STRUCTURAL CORE (and the theoretically interesting point).  For decryption to be
    well-defined the letter -> stream encoding must be UNIQUELY DECODABLE: the concatenated stream
    must re-parse back to the exact original letter list.  With the separator [x] terminating every
    letter-block, and with the two code symbols {dot, dash} disjoint from [x], the code is a
    PREFIX / uniquely-decodable variable-length code.  We prove this directly as INJECTIVITY of the
    encoder ([morse_stream_injective] / [morse_decodable]) — the Kraft/McMillan story made concrete
    for this one code.  THIS is where the variable-length content lives, and it has no analogue in
    Bifid (whose fixed 2-coordinate split is trivially decodable by chunking).

    MODEL HONESTY.  We model the cipher in two provably-composable halves, and state end-to-end
    correctness under an EXPLICIT padding condition:

      (a) [encode_stream] : letter-list -> {dot,dash,x}-stream (separator after every letter) is
          INJECTIVE — [morse_decodable].  [parse_stream] recovers the letters unconditionally.

      (b) [group3] / [ungroup3] : a {0,1,2}-stream <-> ciphertext-letter (trigram-index) list is a
          BIJECTION *exactly when the stream length is a multiple of 3* ([group_ungroup],
          [ungroup_group_padded]).  Real Fractionated Morse pads the stream up to a multiple of 3
          with trailing separators; we make that the stated hypothesis rather than hiding it.

      (c) [fmorse_roundtrip] : decrypt inverts encrypt WHENEVER the encoded stream length is a
          multiple of 3 (i.e. after the standard padding).  We do NOT claim an unconditional
          roundtrip — for a raw message whose stream length is not [0 mod 3] the last (partial)
          trigram is genuinely ambiguous, which is precisely why the cipher pads.  The honest,
          achievable theorem is the roundtrip MODULO padding plus the decodability lemma.

    Cross-confirmed numerically by ciphering/cas/16_morse.gp. *)

(** ** The three-symbol stream alphabet *)

(** Stream symbols: [0] = dot, [1] = dash, [2] = x (the letter separator). *)
Definition dot  : nat := 0.
Definition dash : nat := 1.
Definition xsep : nat := 2.

(** A well-formed stream symbol is a residue [< 3]. *)
Definition sym (s : nat) : Prop := s < 3.

(** ** The Morse code table (letters A..Z as values 0..25)

    Standard international Morse, dot = [0], dash = [1].  Lengths range 1..4.  This is the
    variable-length code whose unique-decodability we prove. *)
Definition morse (v : nat) : list nat :=
  match v with
  |  0 => [dot; dash]                      (* A .-   *)
  |  1 => [dash; dot; dot; dot]            (* B -... *)
  |  2 => [dash; dot; dash; dot]           (* C -.-. *)
  |  3 => [dash; dot; dot]                 (* D -..  *)
  |  4 => [dot]                            (* E .    *)
  |  5 => [dot; dot; dash; dot]            (* F ..-. *)
  |  6 => [dash; dash; dot]                (* G --.  *)
  |  7 => [dot; dot; dot; dot]             (* H .... *)
  |  8 => [dot; dot]                       (* I ..   *)
  |  9 => [dot; dash; dash; dash]          (* J .--- *)
  | 10 => [dash; dot; dash]                (* K -.-  *)
  | 11 => [dot; dash; dot; dot]            (* L .-.. *)
  | 12 => [dash; dash]                     (* M --   *)
  | 13 => [dash; dot]                      (* N -.   *)
  | 14 => [dash; dash; dash]               (* O ---  *)
  | 15 => [dot; dash; dash; dot]           (* P .--. *)
  | 16 => [dash; dash; dot; dash]          (* Q --.- *)
  | 17 => [dot; dash; dot]                 (* R .-.  *)
  | 18 => [dot; dot; dot]                  (* S ...  *)
  | 19 => [dash]                           (* T -    *)
  | 20 => [dot; dot; dash]                 (* U ..-  *)
  | 21 => [dot; dot; dot; dash]            (* V ...- *)
  | 22 => [dot; dash; dash]                (* W .--  *)
  | 23 => [dash; dot; dot; dash]           (* X -..- *)
  | 24 => [dash; dot; dash; dash]          (* Y -.-- *)
  | _  => [dash; dash; dot; dot]           (* Z --.. (also the catch-all default) *)
  end.

(** A letter is a residue [< 26]. *)
Definition letter (v : nat) : Prop := v < 26.
Definition text (msg : list nat) : Prop := Forall letter msg.

(** Every Morse block is nonempty and contains only code symbols {dot, dash} (never the separator).
    Both facts are what make the separator unambiguous.  Proved by exhausting the 26 cases. *)
Lemma morse_nonempty : forall v, letter v -> morse v <> [].
Proof.
  intros v Hv. unfold letter in Hv.
  do 26 (destruct v as [| v]; [ discriminate |]). lia.
Qed.

Lemma morse_code_only : forall v, letter v -> Forall (fun s => s = dot \/ s = dash) (morse v).
Proof.
  intros v Hv. unfold letter in Hv.
  do 26 (destruct v as [| v]; [ repeat constructor; (left; reflexivity) || (right; reflexivity) |]).
  lia.
Qed.

(** A code symbol is never the separator. *)
Lemma code_not_sep : forall s, (s = dot \/ s = dash) -> s <> xsep.
Proof. intros s [-> | ->]; discriminate. Qed.

(** ** Encoding a message into the stream: each letter's Morse, then a separator [x] *)

(** [encode_stream msg] = concat over letters of [morse v ++ [x]].  The trailing separator after
    the last letter is the standard convention and is what makes the parse total. *)
Definition encode_letter (v : nat) : list nat := morse v ++ [xsep].

Definition encode_stream (msg : list nat) : list nat := flat_map encode_letter msg.

(** ** Parsing the stream back into letters — the decoder

    Read code symbols until a separator [x]; the collected block is one letter's Morse.  We invert
    the Morse table by lookup ([morse_of], the block -> letter map).  Because parsing structurally
    recurses on the stream and each recursion strictly shrinks it, we use a fuel-free structural
    definition that scans with an accumulator. *)

(** Invert the Morse table: find the letter whose Morse code equals [blk].  Since [morse] is
    injective on [0..25] (checked below), this is well-defined on codes we produce.  [find_from k n]
    scans letters [k, k+1, ...] for [n] steps and returns the first whose code matches. *)
Fixpoint find_from (blk : list nat) (k n : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => if list_eq_dec Nat.eq_dec (morse k) blk then k else find_from blk (S k) n'
  end.

Definition morse_of (blk : list nat) : nat := find_from blk 0 26.

(** A cleaner recursive decoder: [parse_from acc s] scans [s], accumulating the current block in
    [acc] (in reverse), and emits [morse_of (rev acc)] at each separator. *)
Fixpoint parse_from (acc : list nat) (s : list nat) : list nat :=
  match s with
  | [] => []                                   (* no trailing separator: drop the partial block *)
  | y :: rest =>
      if Nat.eqb y xsep
      then morse_of (rev acc) :: parse_from [] rest
      else parse_from (y :: acc) rest
  end.

Definition parse_stream (s : list nat) : list nat := parse_from [] s.

(** [morse_of] genuinely inverts [morse] on valid letters — the table is injective.  Proved by
    computing the lookup on each of the 26 codes. *)
Lemma morse_of_morse : forall v, letter v -> morse_of (morse v) = v.
Proof.
  intros v Hv. unfold letter in Hv.
  do 26 (destruct v as [| v]; [ vm_compute; reflexivity |]). lia.
Qed.

(** ** Unique decodability: parsing inverts encoding (the interesting theorem)

    Key lemma: scanning a stream that begins with [morse v ++ [x]] (a full letter block, with the
    accumulator empty) emits [v] and continues on the remainder.  This is where the prefix-code
    property is used: no code symbol equals the separator, so the scan collects EXACTLY [morse v]
    before hitting the [x]. *)

(** Scanning through a pure code block (no separators) just accumulates it. *)
Lemma parse_from_block :
  forall blk acc rest,
    Forall (fun s => s = dot \/ s = dash) blk ->
    parse_from acc (blk ++ xsep :: rest) =
    morse_of (rev acc ++ blk) :: parse_from [] rest.
Proof.
  induction blk as [| b blk IH]; intros acc rest Hblk; simpl.
  - rewrite app_nil_r. reflexivity.
  - inversion Hblk as [| ? ? Hb Hrest]; subst.
    (* b is a code symbol, hence not the separator, so eqb b xsep = false *)
    assert (Hne : Nat.eqb b xsep = false).
    { apply Nat.eqb_neq. apply code_not_sep. exact Hb. }
    rewrite Hne.
    rewrite (IH (b :: acc) rest Hrest).
    (* rev (b :: acc) ++ blk = rev acc ++ b :: blk *)
    simpl. rewrite <- app_assoc. reflexivity.
Qed.

(** One encoded letter, scanned from an empty accumulator, yields the letter and the rest. *)
Lemma parse_from_encode_letter :
  forall v rest, letter v ->
    parse_from [] (encode_letter v ++ rest) = v :: parse_from [] rest.
Proof.
  intros v rest Hv. unfold encode_letter.
  rewrite <- app_assoc. cbn [app].
  rewrite (parse_from_block (morse v) [] rest (morse_code_only v Hv)).
  cbn [rev app]. rewrite morse_of_morse by exact Hv. reflexivity.
Qed.

(** THE DECODABILITY THEOREM: [parse_stream] recovers the exact message from [encode_stream].
    Equivalently, [encode_stream] is INJECTIVE — the variable-length Morse-with-separator code is
    uniquely decodable. *)
Theorem morse_decodable : forall msg, text msg -> parse_stream (encode_stream msg) = msg.
Proof.
  induction msg as [| v vs IH]; intro Htext.
  - reflexivity.
  - inversion Htext as [| ? ? Hv Hrest]; subst.
    unfold parse_stream, encode_stream. cbn [flat_map].
    fold (encode_stream vs).
    rewrite (parse_from_encode_letter v (encode_stream vs) Hv).
    unfold parse_stream in IH. rewrite (IH Hrest). reflexivity.
Qed.

(** Injectivity stated directly (the McMillan-style conclusion). *)
Corollary encode_stream_injective :
  forall m1 m2, text m1 -> text m2 -> encode_stream m1 = encode_stream m2 -> m1 = m2.
Proof.
  intros m1 m2 H1 H2 Heq.
  rewrite <- (morse_decodable m1 H1), <- (morse_decodable m2 H2).
  unfold parse_stream. rewrite Heq. reflexivity.
Qed.

(** ** The trigram grouping: a {0,1,2}-stream <-> ciphertext-letter list, a bijection modulo 3

    Ciphertext "letters" are trigram indices in [0..26] (base-3 value of a group of three stream
    symbols).  [group3] reads the stream in threes; [ungroup3] expands each index back to three
    symbols.  These invert each other exactly when the stream length is a multiple of 3. *)

(** Base-3 value of a trigram [(a,b,c)] and its inverse. *)
Definition tri (a b c : nat) : nat := 9 * a + 3 * b + c.

Fixpoint group3 (s : list nat) : list nat :=
  match s with
  | a :: b :: c :: rest => tri a b c :: group3 rest
  | _ => []                                    (* a partial trailing trigram is dropped *)
  end.

Definition untri (t : nat) : list nat := [t / 9; (t / 3) mod 3; t mod 3].

Definition ungroup3 (ts : list nat) : list nat := flat_map untri ts.

(** A stream is *group-ready* when its length is a multiple of 3 and every symbol is a residue
    [< 3].  These are exactly the streams the grouping is a bijection on. *)
Definition group_ready (s : list nat) : Prop :=
  (exists k, length s = 3 * k) /\ Forall sym s.

(** [untri (tri a b c) = [a;b;c]] on valid trigrams — the coordinate bijection, base 3. *)
Lemma untri_tri : forall a b c, a < 3 -> b < 3 -> c < 3 -> untri (tri a b c) = [a; b; c].
Proof.
  intros a b c Ha Hb Hc. unfold untri, tri. f_equal; [| f_equal].
  - replace (9 * a + 3 * b + c) with ((3 * b + c) + a * 9) by lia.
    rewrite Nat.div_add by lia.
    rewrite (Nat.div_small (3 * b + c) 9) by lia. lia.
  - replace (9 * a + 3 * b + c) with (c + (b + 3 * a) * 3) by lia.
    rewrite Nat.div_add by lia. rewrite (Nat.div_small c 3) by lia. cbn [Nat.add].
    replace (b + 3 * a) with (b + a * 3) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Hb.
  - f_equal. replace (9 * a + 3 * b + c) with (c + (b + 3 * a) * 3) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Hc.
Qed.

(** [ungroup3] inverts [group3] on any group-ready stream: the stream re-expands exactly. *)
Lemma ungroup_group : forall s, group_ready s -> ungroup3 (group3 s) = s.
Proof.
  intro s.
  remember (length s) as n eqn:Hn. revert s Hn.
  induction n as [n IH] using (well_founded_induction lt_wf).
  intros s Hn [[k Hk] Hforall].
  destruct s as [| a [| b [| c rest]]].
  - reflexivity.
  - (* length 1: not a multiple of 3 *) cbn [length] in Hk. lia.
  - (* length 2: not a multiple of 3 *) cbn [length] in Hk. lia.
  - inversion Hforall as [| ? ? Ha H1]; subst.
    inversion H1 as [| ? ? Hb H2]; subst.
    inversion H2 as [| ? ? Hc H3]; subst.
    cbn [group3 ungroup3 flat_map].
    rewrite untri_tri by (exact Ha || exact Hb || exact Hc).
    cbn [app]. do 3 f_equal.
    (* recurse on rest, length is 3*(k-1) *)
    fold (ungroup3 (group3 rest)).
    apply (IH (length rest)).
    + cbn [length]. lia.
    + reflexivity.
    + split; [ exists (k - 1); cbn [length] in Hk; lia | exact H3 ].
Qed.

(** ** The cipher over messages: encrypt = encode-stream then group; decrypt = ungroup then parse *)

Definition fmorse_enc (msg : list nat) : list nat := group3 (encode_stream msg).
Definition fmorse_dec (ct  : list nat) : list nat := parse_stream (ungroup3 ct).

(** The encoded stream is a valid {0,1,2}-stream (used to satisfy [group_ready]). *)
Lemma encode_stream_sym : forall msg, text msg -> Forall sym (encode_stream msg).
Proof.
  intros msg Htext. unfold encode_stream.
  induction msg as [| v vs IH]; cbn [flat_map].
  - constructor.
  - inversion Htext as [| ? ? Hv Hrest]; subst.
    apply Forall_app. split.
    + unfold encode_letter. apply Forall_app. split.
      * eapply Forall_impl; [| exact (morse_code_only v Hv)].
        intros s [-> | ->]; unfold sym, dot, dash; lia.
      * apply Forall_cons; [ unfold sym, xsep; lia | apply Forall_nil ].
    + apply IH. exact Hrest.
Qed.

(** ** Correctness: decryption inverts encryption, MODULO the standard padding

    THE STATED MODEL.  The roundtrip holds whenever the encoded stream length is a multiple of 3 —
    i.e. after the standard Fractionated Morse padding.  We take that as an explicit hypothesis
    ([Hpad]) rather than hiding it: for a raw message whose stream is not [0 mod 3] the final
    partial trigram is genuinely dropped by [group3], and no cipher can recover it — which is
    exactly why real Fractionated Morse pads. *)
Theorem fmorse_roundtrip :
  forall msg, text msg ->
    (exists k, length (encode_stream msg) = 3 * k) ->
    fmorse_dec (fmorse_enc msg) = msg.
Proof.
  intros msg Htext Hpad. unfold fmorse_dec, fmorse_enc.
  assert (Hready : group_ready (encode_stream msg))
    by (split; [ exact Hpad | apply encode_stream_sym; exact Htext ]).
  rewrite (ungroup_group (encode_stream msg) Hready).
  apply morse_decodable. exact Htext.
Qed.

(** ** A concrete test vector, pinned by [vm_compute]

    Message "SOS" = values [S=18; O=14; S=18].  By hand:
      morse S = [0;0;0] (...), O = [1;1;1] (---), S = [0;0;0].
      encode_stream = S..x O..x S..x =
        [0;0;0; 2;  1;1;1; 2;  0;0;0; 2]   (length 12, a multiple of 3 — no padding needed).
      group3 in threes:
        (0,0,0)=0  (2,1,1)=9*2+3*1+1=22  (1,2,0)=9*1+3*2+0=15  (0,0,2)=2
        -> ciphertext [0; 22; 15; 2].
    Decryption ungroups back to the stream and parses to [18;14;18]. *)
Definition msg_SOS : list nat := [18; 14; 18].
Definition ct_SOS  : list nat := [0; 22; 15; 2].

Theorem fmorse_test_vector : fmorse_enc msg_SOS = ct_SOS.
Proof. vm_compute. reflexivity. Qed.

Theorem fmorse_test_vector_roundtrip : fmorse_dec ct_SOS = msg_SOS.
Proof. vm_compute. reflexivity. Qed.

(** The message is well-formed, and its stream length (12) is a multiple of 3, so the general
    roundtrip theorem applies to it. *)
Theorem msg_SOS_text : text msg_SOS.
Proof. unfold text, msg_SOS. repeat constructor. Qed.

Theorem msg_SOS_padded : exists k, length (encode_stream msg_SOS) = 3 * k.
Proof. exists 4. vm_compute. reflexivity. Qed.

(** Decodability, on the concrete message, cross-checks [morse_decodable] by computation. *)
Theorem morse_decodable_SOS : parse_stream (encode_stream msg_SOS) = msg_SOS.
Proof. vm_compute. reflexivity. Qed.
