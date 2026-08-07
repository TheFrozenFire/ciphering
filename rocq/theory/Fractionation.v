From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Fractionation: the reusable base-[b] coordinate-code and its diffusion gain

    This is the cipher-agnostic *fractionation* axis of the theory — the "3rd consumer" lift that
    [Bifid.v] (base-5), [Polybius.v] (base-10-packed) and Fractionated Morse all re-derive.  A
    fractionation cipher does three things:

      (1) SPLIT each plaintext letter [v < b*b] into its two base-[b] COORDINATES
          [(v / b, v mod b)] — a row and a column, both [< b];
      (2) reshuffle the resulting [2n] coordinate stream by some PERMUTATION of positions;
      (3) RECOMBINE the reshuffled stream in pairs, each pair [(r,c)] becoming an output
          letter [r*b + c].

    The two boundary pieces — the split (1) and the recombine (3) — are a *base-[b] coordinate
    bijection*, generalizing Bifid's [split_letter]/[join_coords] and Polybius's [polybius] pack.
    The middle piece (2) is the [Sym(2n)]-on-positions layer of [PermutationCipher] (the same
    [apply_perm] the transposition class uses), here on the coordinate slots rather than the
    letter slots.

    THE HEADLINE — DIFFUSION GAIN (THEORY.md §7).  A *pure* position permutation of the LETTERS
    (a transposition) has BRANCH NUMBER 1: it only MOVES a letter, so a single-letter change
    perturbs exactly one output letter, forever (this is precisely why Glacis's permutation-only
    diffusion never avalanches).  Fractionation permutes the COORDINATES instead, so one input
    letter's two coordinates can land in TWO DIFFERENT output letters — BRANCH NUMBER >= 2.  We
    prove that honestly: if the permutation carries the row of input letter [i] into output letter
    [q1] and the column of input letter [i] into a *different* output letter [q2] (and leaves the
    other coordinate feeding each of those outputs untouched), then changing input letter [i]
    changes BOTH output letters [q1] and [q2].  That value-mixing — one input influencing two
    outputs — is the diffusion primitive a permutation-only network structurally lacks.

    Cross-confirmed numerically by ciphering/cas/27_fractionation.gp. *)

(** ** 1. The base-[b] coordinate bijection

    [to_coord b v = (v / b, v mod b)] is the square coordinate of letter [v]; [from_coord] recombines
    a coordinate pair back into a letter.  Together they generalize Bifid's [split_letter]/
    [join_coords] and Polybius's coordinate pack — the fractionation square as a bijection. *)

Definition to_coord (b v : nat) : nat * nat := (v / b, v mod b).
Definition from_coord (b : nat) (rc : nat * nat) : nat := (fst rc) * b + (snd rc).

(** Recombining a split letter gives it back — UNCONDITIONALLY (any [v], any base [0 < b]). *)
Lemma from_to_coord : forall b v, 0 < b -> from_coord b (to_coord b v) = v.
Proof.
  intros b v Hb. unfold from_coord, to_coord. simpl.
  rewrite Nat.mul_comm. symmetry. apply Nat.div_mod_eq.
Qed.

(** Splitting a recombined pair gives the pair back when the column [c < b] (the row [r] is
    unconstrained — the square is a bijection on the valid coordinate rectangle). *)
Lemma to_from_coord : forall b r c, c < b -> to_coord b (from_coord b (r, c)) = (r, c).
Proof.
  intros b r c Hc. unfold to_coord, from_coord. simpl.
  rewrite Nat.div_add_l by lia.
  rewrite (Nat.div_small c b) by lia.
  rewrite Nat.add_0_r.
  replace (r * b + c) with (c + r * b) by lia.
  rewrite Nat.Div0.mod_add.
  rewrite (Nat.mod_small c b) by lia.
  reflexivity.
Qed.

(** ** 2. The digit-stream: fractionate a whole message, then recombine

    [to_digits b] splits each letter into its two coordinates and flattens; [from_digits b] reads
    the stream back off in pairs.  This is the split->recombine bijection at the heart of Bifid and
    Polybius (before any permutation is applied), stated on lists. *)

Definition digits_of (b v : nat) : list nat := [v / b; v mod b].
Definition to_digits (b : nat) (msg : list nat) : list nat := flat_map (digits_of b) msg.

Fixpoint from_digits (b : nat) (ds : list nat) : list nat :=
  match ds with
  | r :: c :: rest => (r * b + c) :: from_digits b rest
  | _ => []
  end.

(** Recombining a fractionated message gives it back, for every message whose letters fit the
    [b x b] square ([v < b*b]).  (No range bound is even needed here: [from_digits] of a
    [digits_of] pair is [ (v/b)*b + v mod b = v ] by Euclid — the [< b*b] hypothesis is carried
    only to match the intended domain and the [to_from] direction.) *)
Lemma from_to_digits :
  forall b msg, 0 < b -> Forall (fun v => v < b * b) msg ->
    from_digits b (to_digits b msg) = msg.
Proof.
  intros b msg Hb Hmsg. induction msg as [| v vs IH].
  - reflexivity.
  - inversion Hmsg as [| ? ? Hv Hrest]; subst.
    unfold to_digits in *. cbn [flat_map digits_of app from_digits].
    rewrite IH by exact Hrest.
    rewrite Nat.mul_comm. rewrite <- Nat.div_mod_eq. reflexivity.
Qed.

(** ** 3. The coordinate stream, indexed

    [to_coords] is [to_digits] under the fractionation name; [from_coords] is [from_digits].  Below
    we read out individual coordinate positions, which is what the diffusion argument needs.  The
    natural-order stream of a message is [r0; c0; r1; c1; ...]: input letter [i]'s ROW sits at
    position [2*i], its COLUMN at position [2*i+1]. *)

Definition to_coords (b : nat) (msg : list nat) : list nat := flat_map (digits_of b) msg.
Definition from_coords (b : nat) := from_digits b.

Lemma to_coords_length : forall b msg, length (to_coords b msg) = 2 * length msg.
Proof.
  intros b msg. unfold to_coords. induction msg as [| v vs IH]; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

Lemma to_coords_nth_even :
  forall b msg i, i < length msg -> nth (2 * i) (to_coords b msg) 0 = nth i msg 0 / b.
Proof.
  intros b msg. unfold to_coords. induction msg as [| v vs IH]; intros i Hi.
  - simpl in Hi. lia.
  - destruct i as [| i'].
    + reflexivity.
    + cbn [length] in Hi. cbn [flat_map digits_of app].
      replace (2 * S i') with (S (S (2 * i'))) by lia.
      cbn [nth]. apply IH. lia.
Qed.

Lemma to_coords_nth_odd :
  forall b msg i, i < length msg -> nth (2 * i + 1) (to_coords b msg) 0 = nth i msg 0 mod b.
Proof.
  intros b msg. unfold to_coords. induction msg as [| v vs IH]; intros i Hi.
  - simpl in Hi. lia.
  - destruct i as [| i'].
    + reflexivity.
    + cbn [length] in Hi. cbn [flat_map digits_of app].
      replace (2 * S i' + 1) with (S (S (2 * i' + 1))) by lia.
      cbn [nth]. apply IH. lia.
Qed.

(** LOCALITY: changing input letter [i] touches ONLY coordinate positions [2*i] and [2*i+1].
    Every other coordinate position agrees between two messages that differ only at index [i].
    This is exactly what forces a pure transposition's branch number to 1 and what fractionation
    then exploits: the two changed positions can be scattered into different outputs. *)
Lemma to_coords_nth_other :
  forall b msg1 msg2 i k,
    length msg1 = length msg2 ->
    (forall j, j <> i -> nth j msg1 0 = nth j msg2 0) ->
    k <> 2 * i -> k <> 2 * i + 1 ->
    nth k (to_coords b msg1) 0 = nth k (to_coords b msg2) 0.
Proof.
  intros b msg1 msg2 i k Hlen Hagree Hk0 Hk1.
  destruct (Nat.lt_ge_cases k (2 * length msg1)) as [Hin | Hout].
  - destruct (Nat.Even_or_Odd k) as [[j Hj] | [j Hj]].
    + assert (Hji : j <> i) by lia.
      rewrite Hj. replace (2 * j) with (2 * j) by lia.
      rewrite !to_coords_nth_even by lia.
      rewrite Hagree by exact Hji. reflexivity.
    + assert (Hji : j <> i) by lia.
      rewrite Hj. replace (j + j + 1) with (2 * j + 1) by lia.
      rewrite !to_coords_nth_odd by lia.
      rewrite Hagree by exact Hji. reflexivity.
  - rewrite !nth_overflow by (rewrite to_coords_length; lia). reflexivity.
Qed.

(** Every coordinate of a well-formed message (letters [< b*b]) is a valid square coordinate
    ([< b]): the row [v / b < b] because [v < b*b], and the column [v mod b < b]. *)
Lemma to_coords_entries_lt :
  forall b msg k, 0 < b -> Forall (fun v => v < b * b) msg ->
    nth k (to_coords b msg) 0 < b.
Proof.
  intros b msg k Hb Hmsg.
  destruct (Nat.lt_ge_cases k (2 * length msg)) as [Hin | Hout].
  - destruct (Nat.Even_or_Odd k) as [[j Hj] | [j Hj]].
    + assert (Hj' : j < length msg) by lia.
      rewrite Hj. replace (2 * j) with (2 * j) by lia.
      rewrite to_coords_nth_even by lia.
      apply Nat.Div0.div_lt_upper_bound.
      exact (proj1 (Forall_nth _ _) Hmsg j 0 Hj').
    + assert (Hj' : j < length msg) by lia.
      rewrite Hj. replace (j + j + 1) with (2 * j + 1) by lia.
      rewrite to_coords_nth_odd by lia.
      apply Nat.mod_upper_bound. lia.
  - rewrite nth_overflow by (rewrite to_coords_length; lia). exact Hb.
Qed.

(** ** 4. The fractionating cipher: split, permute coordinates, recombine

    [fract_enc b perm msg] fractionates [msg] into its [2n]-coordinate stream, gathers the stream
    through [perm] (a [Sym(2n)] element on coordinate positions), and re-pairs.  This is exactly
    [Bifid.bifid_enc] with the specific "rows-then-cols" [split_idx] abstracted to an ARBITRARY
    coordinate permutation. *)

Definition fract_enc (b : nat) (perm : list nat) (msg : list nat) : list nat :=
  from_coords b (apply_perm 0 perm (to_coords b msg)).

Definition enc_stream (b : nat) (perm : list nat) (msg : list nat) : list nat :=
  apply_perm 0 perm (to_coords b msg).

Lemma enc_stream_nth :
  forall b perm msg p,
    p < length perm ->
    nth p (enc_stream b perm msg) 0 = nth (nth p perm 0) (to_coords b msg) 0.
Proof.
  intros b perm msg p Hp. unfold enc_stream.
  apply (apply_perm_nth 0 perm (to_coords b msg) p Hp).
Qed.

(** [from_digits] at output index [q] reads coordinate-stream positions [2*q] and [2*q+1]. *)
Lemma from_digits_nth :
  forall b ds q, 2 * q + 1 < length ds ->
    nth q (from_digits b ds) 0 = (nth (2 * q) ds 0) * b + (nth (2 * q + 1) ds 0).
Proof.
  intros b ds q. revert ds. induction q as [| q' IH]; intros ds Hq.
  - destruct ds as [| r [| c rest]]; simpl in Hq; try lia. reflexivity.
  - destruct ds as [| r [| c rest]]; simpl in Hq; try lia.
    cbn [from_digits].
    replace (2 * S q') with (S (S (2 * q'))) by lia.
    replace (2 * S q' + 1) with (S (S (2 * q' + 1))) by lia.
    cbn [nth]. apply IH. cbn [length] in Hq. lia.
Qed.

(** OUTPUT-LETTER VALUE.  Output letter [q] of the fractionating cipher is
    [ src0 * b + src1 ], where [src0]/[src1] are the coordinate-stream values drawn from source
    positions [nth (2*q) perm] and [nth (2*q+1) perm].  So each output letter depends on exactly
    the two source positions its two slots of [perm] name. *)
Lemma out_letter_value :
  forall b perm msg q,
    2 * q + 1 < length perm ->
    nth q (fract_enc b perm msg) 0 =
      (nth (nth (2 * q) perm 0) (to_coords b msg) 0) * b
      + (nth (nth (2 * q + 1) perm 0) (to_coords b msg) 0).
Proof.
  intros b perm msg q Hq. unfold fract_enc. fold (enc_stream b perm msg).
  rewrite from_digits_nth.
  - rewrite !enc_stream_nth by lia. reflexivity.
  - unfold enc_stream. rewrite apply_perm_length. exact Hq.
Qed.

(** An output letter's value is injective in its coordinate PAIR: two messages whose two feeding
    coordinates differ (in row or column) yield different output letters — provided all four
    coordinates are valid ([< b]).  This is base-[b] positional uniqueness. *)
Lemma out_letter_differs :
  forall b perm msg1 msg2 q,
    0 < b ->
    2 * q + 1 < length perm ->
    nth (nth (2 * q) perm 0) (to_coords b msg1) 0 < b ->
    nth (nth (2 * q) perm 0) (to_coords b msg2) 0 < b ->
    nth (nth (2 * q + 1) perm 0) (to_coords b msg1) 0 < b ->
    nth (nth (2 * q + 1) perm 0) (to_coords b msg2) 0 < b ->
    ( nth (nth (2 * q) perm 0) (to_coords b msg1) 0
        <> nth (nth (2 * q) perm 0) (to_coords b msg2) 0
      \/ nth (nth (2 * q + 1) perm 0) (to_coords b msg1) 0
        <> nth (nth (2 * q + 1) perm 0) (to_coords b msg2) 0 ) ->
    nth q (fract_enc b perm msg1) 0 <> nth q (fract_enc b perm msg2) 0.
Proof.
  intros b perm msg1 msg2 q Hb Hq Hu0 Hw0 Hu1 Hw1 Hdiff.
  rewrite !out_letter_value by exact Hq.
  set (r1 := nth (nth (2 * q) perm 0) (to_coords b msg1) 0) in *.
  set (r2 := nth (nth (2 * q) perm 0) (to_coords b msg2) 0) in *.
  set (c1 := nth (nth (2 * q + 1) perm 0) (to_coords b msg1) 0) in *.
  set (c2 := nth (nth (2 * q + 1) perm 0) (to_coords b msg2) 0) in *.
  intro Heq.
  assert (Hc : c1 = c2).
  { assert (H1 : (r1 * b + c1) mod b = c1).
    { replace (r1 * b + c1) with (c1 + r1 * b) by lia. rewrite Nat.Div0.mod_add.
      apply Nat.mod_small; lia. }
    assert (H2 : (r2 * b + c2) mod b = c2).
    { replace (r2 * b + c2) with (c2 + r2 * b) by lia. rewrite Nat.Div0.mod_add.
      apply Nat.mod_small; lia. }
    rewrite <- H1, <- H2, Heq. reflexivity. }
  assert (Hr : r1 = r2) by nia.
  destruct Hdiff as [Hd | Hd]; contradiction.
Qed.

(** ** 5. THE DIFFUSION-GAIN THEOREM (branch number >= 2)

    Setup.  [msg1] and [msg2] have equal length and differ only at input index [i].  Two output
    indices [q1 <> q2] are named, both in range ([2*q+1 < length perm], i.e. their letters exist).
    The permutation SCATTERS letter [i]'s two coordinates into these two different outputs:

      - the ROW of letter [i] (source position [2*i]) is one of the two slots feeding output [q1],
        and the OTHER slot feeding [q1] is some position [<> 2*i, <> 2*i+1] (unchanged);
      - the COLUMN of letter [i] (source position [2*i+1]) is one of the two slots feeding output
        [q2], and the OTHER slot feeding [q2] is some position [<> 2*i, <> 2*i+1] (unchanged).

    Both messages are well-formed (letters [< b*b]).  Changing letter [i] changes its row digit AND
    its column digit ([nth i msg1 / b <> nth i msg2 / b] and [nth i msg1 mod b <> nth i msg2 mod b]).

    CONCLUSION.  Both output letters [q1] AND [q2] change.  A SINGLE input-letter change reaches
    TWO output letters — branch number >= 2.  A pure position permutation of the letters can never
    do this (locality, [to_coords_nth_other]: its change is confined to one moved letter). *)

Section DiffusionGain.
  Variable b : nat.
  Variable perm : list nat.
  Variable msg1 msg2 : list nat.
  Variable i q1 q2 : nat.

  Hypothesis Hb : 0 < b.
  Hypothesis Hlen : length msg1 = length msg2.
  Hypothesis Hwf1 : Forall (fun v => v < b * b) msg1.
  Hypothesis Hwf2 : Forall (fun v => v < b * b) msg2.
  Hypothesis Hagree : forall j, j <> i -> nth j msg1 0 = nth j msg2 0.
  Hypothesis Hi : i < length msg1.

  Hypothesis Hq1 : 2 * q1 + 1 < length perm.
  Hypothesis Hq2 : 2 * q2 + 1 < length perm.
  Hypothesis Hq_distinct : q1 <> q2.

  (** The two slots of [perm] feeding output [q]; naming them keeps the hypotheses readable. *)
  Let s0 (q : nat) := nth (2 * q) perm 0.
  Let s1 (q : nat) := nth (2 * q + 1) perm 0.

  (** Output [q1] receives letter [i]'s ROW (source position [2*i]) at one of its two slots. *)
  Hypothesis Hrow_in_q1 : s0 q1 = 2 * i \/ s1 q1 = 2 * i.

  (** Output [q2] receives letter [i]'s COLUMN (source position [2*i+1]) at one of its two slots.
      Since [q1 <> q2] these are two DIFFERENT output letters — the coordinates are scattered.
      (Base-[b] positional injectivity, [out_letter_differs], makes each affected output change
      regardless of what its OTHER feeding slot does, so no "other slot unchanged" premise is
      needed — a changed row/column alone flips the output letter.) *)
  Hypothesis Hcol_in_q2 : s0 q2 = 2 * i + 1 \/ s1 q2 = 2 * i + 1.

  (** The actual perturbation: both digits of letter [i] change. *)
  Hypothesis Hrow_changed : nth i msg1 0 / b <> nth i msg2 0 / b.
  Hypothesis Hcol_changed : nth i msg1 0 mod b <> nth i msg2 0 mod b.

  (** A coordinate value at ANY source position is a valid coordinate ([< b]), both messages. *)
  Let coord_lt1 s : nth s (to_coords b msg1) 0 < b := to_coords_entries_lt b msg1 s Hb Hwf1.
  Let coord_lt2 s : nth s (to_coords b msg2) 0 < b := to_coords_entries_lt b msg2 s Hb Hwf2.

  (** Output [q1] changes: its slot holding letter [i]'s row carries a changed value, the other
      slot is unchanged, so the coordinate pair differs. *)
  Theorem diffusion_output_q1_changes :
    nth q1 (fract_enc b perm msg1) 0 <> nth q1 (fract_enc b perm msg2) 0.
  Proof.
    apply (out_letter_differs b perm msg1 msg2 q1 Hb Hq1);
      [ apply coord_lt1 | apply coord_lt2 | apply coord_lt1 | apply coord_lt2 |].
    destruct Hrow_in_q1 as [Hs0 | Hs1].
    - left. fold (s0 q1). rewrite Hs0.
      rewrite (to_coords_nth_even b msg1 i Hi).
      rewrite (to_coords_nth_even b msg2 i) by lia.
      exact Hrow_changed.
    - right. fold (s1 q1). rewrite Hs1.
      rewrite (to_coords_nth_even b msg1 i Hi).
      rewrite (to_coords_nth_even b msg2 i) by lia.
      exact Hrow_changed.
  Qed.

  (** Output [q2] changes: symmetric, via letter [i]'s COLUMN. *)
  Theorem diffusion_output_q2_changes :
    nth q2 (fract_enc b perm msg1) 0 <> nth q2 (fract_enc b perm msg2) 0.
  Proof.
    apply (out_letter_differs b perm msg1 msg2 q2 Hb Hq2);
      [ apply coord_lt1 | apply coord_lt2 | apply coord_lt1 | apply coord_lt2 |].
    destruct Hcol_in_q2 as [Hs0 | Hs1].
    - left. fold (s0 q2). rewrite Hs0.
      rewrite (to_coords_nth_odd b msg1 i Hi).
      rewrite (to_coords_nth_odd b msg2 i) by lia.
      exact Hcol_changed.
    - right. fold (s1 q2). rewrite Hs1.
      rewrite (to_coords_nth_odd b msg1 i Hi).
      rewrite (to_coords_nth_odd b msg2 i) by lia.
      exact Hcol_changed.
  Qed.

  (** THE DIFFUSION GAIN, stated as one conjunction: a single input-letter change reaches TWO
      DISTINCT output letters.  Branch number >= 2 — the value-mixing a permutation-only diffusion
      layer (Glacis) cannot provide. *)
  Theorem diffusion_branch_two :
    q1 <> q2 /\
    nth q1 (fract_enc b perm msg1) 0 <> nth q1 (fract_enc b perm msg2) 0 /\
    nth q2 (fract_enc b perm msg1) 0 <> nth q2 (fract_enc b perm msg2) 0.
  Proof.
    split; [ exact Hq_distinct |].
    split; [ apply diffusion_output_q1_changes | apply diffusion_output_q2_changes ].
  Qed.

End DiffusionGain.

(** ** 6. A concrete small fractionating map exhibiting the diffusion gain

    Two input letters, base [b = 3] (a [3x3] square, letters [0..8]).  The coordinate stream of
    [ [v0; v1] ] is [ [r0; c0; r1; c1] ] (positions 0,1,2,3).  We choose the permutation

        perm = [0; 3; 2; 1]

    which is a genuine element of [Sym(4)] that does NOT keep either letter's two coordinates
    together: output letter 0 reads (pos 0, pos 3) = (r0, c1), output letter 1 reads
    (pos 2, pos 1) = (r1, c0).  So letter 0's ROW feeds output 0 and letter 0's COLUMN feeds
    output 1 — flipping input letter 0 must change BOTH outputs.

    Concretely: encrypting [ [0; 0] ] gives [ [0; 0] ]; encrypting [ [4; 0] ] (change letter 0
    from 0 to 4 = row 1, col 1) gives [ [3; 1] ] — BOTH output letters changed.  Contrast a pure
    position permutation [ [1; 0] ] on the LETTERS: it would only swap them, changing exactly one
    output position. *)

Definition demo_perm : list nat := [0; 3; 2; 1].

Theorem demo_enc_base : fract_enc 3 demo_perm [0; 0] = [0; 0].
Proof. vm_compute. reflexivity. Qed.

Theorem demo_enc_flip : fract_enc 3 demo_perm [4; 0] = [3; 1].
Proof. vm_compute. reflexivity. Qed.

(** Flipping input letter 0 (from 0 to 4) changes BOTH output letters — two positions differ. *)
Theorem demo_two_outputs_change :
  let c1 := fract_enc 3 demo_perm [0; 0] in
  let c2 := fract_enc 3 demo_perm [4; 0] in
  nth 0 c1 0 <> nth 0 c2 0 /\ nth 1 c1 0 <> nth 1 c2 0.
Proof. vm_compute. split; discriminate. Qed.

(** Contrast: a pure position permutation of the LETTERS ([apply_perm] directly on the letter
    list, no fractionation) only MOVES a letter — changing input letter 0 changes exactly ONE
    output position (branch number 1).  Swapping [ [a; x] ] by [ [1;0] ] puts [a] at position 1;
    changing [a] changes only position 1.  This is the Glacis failure mode. *)
Theorem transposition_one_output_changes :
  let t := fun m => apply_perm 0 [1; 0] m in
  let c1 := t [0; 5] in
  let c2 := t [4; 5] in
  (* exactly one output position differs *)
  nth 0 c1 0 = nth 0 c2 0 /\ nth 1 c1 0 <> nth 1 c2 0.
Proof. vm_compute. split; [ reflexivity | discriminate ]. Qed.
