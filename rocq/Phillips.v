From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Phillips: a PERIOD-8 polyalphabetic built from ONE 5x5 keyed square by row-permutation

    The Phillips cipher (British, WWI) is the middle ground between a simple substitution (ONE
    alphabet) and a Quagmire (arbitrarily many INDEPENDENT keyed alphabets).  It derives EIGHT
    related keyed squares from a SINGLE base 5x5 square by a fixed sequence of ROW SWAPS, then
    enciphers the message in blocks of five letters, block [i] through square [i mod 8] (an overall
    period of [5 * 8 = 40] letters).  Within a square, a letter is enciphered to the one DIAGONALLY
    DOWN-AND-RIGHT of it: position [(r,c) -> ((r+1) mod 5, (c+1) mod 5)], wrapping at the bottom row
    and right column.  Decryption is the opposite step, [(r,c) -> ((r-1) mod 5, (c-1) mod 5)].

    THE EIGHT SQUARES (verified against dcode.fr's Phillips construction).  Writing rows [0..4] of
    the base square, the eight grids are the following ROW ORDERS (a permutation of the base rows):

        grid 1: [0;1;2;3;4]   (base)
        grid 2: [1;0;2;3;4]   (base, swap rows 0 & 1)
        grid 3: [2;1;0;3;4]   (base, swap rows 0 & 2)
        grid 4: [3;1;2;0;4]   (base, swap rows 0 & 3)
        grid 5: [4;1;2;3;0]   (base, swap rows 0 & 4)
        grid 6: [1;4;2;3;0]   (grid 5, swap rows 0 & 1)
        grid 7: [2;1;4;3;0]   (grid 5, swap rows 0 & 2)
        grid 8: [3;1;2;4;0]   (grid 5, swap rows 0 & 3)

    THE MODELING (the point of this file).  The crucial observation is that permuting the ROWS of a
    square and then reading the letter at [(r+1, c+1)] is the SAME as: take the base [position ->
    letter] bijection [sq], compose it with a fixed [position -> position] bijection [pi_s] that
    encodes "which base cell grid [s] shows at [(r+1 mod 5, c+1 mod 5)] relative to where the input
    letter sits".  So each of the eight per-square enciphering maps is a SUBSTITUTION — a bijection
    of the 25-letter alphabet — hence invertible; and the whole cipher is a Vigenere-style
    polyalphabetic whose "schedule" is the period-8 block index.  We realize each square as a
    length-25 index list (a permutation of [0..24], via [is_perm] from [PermutationCipher]); the
    down-right enciphering as a fixed position permutation composed with it; and prove:

      - [phillips_square_invertible] : each of the eight per-square substitutions has an inverse
        (its [inv_index]) that undoes it on every letter — the substitution round-trip, per square.
      - [phillips_roundtrip]         : the FULL block cipher (period-8 schedule over 5-letter blocks)
        decrypts to the original message.
      - concrete test vectors ([vm_compute]).

    We reuse the transposition layer's [is_perm]/[inv_index]/[find_first] machinery: a per-square
    Phillips map IS a permutation index list, and its round-trip IS [inv_index]'s round-trip read at
    the symbol level, exactly as [Substitution.v] does for the monoalphabetic case.

    Cross-confirmed numerically by ciphering/cas/21_phillips.gp. *)

(** ** The down-right position step, as a permutation of [0..24]

    A position [p < 25] decodes row-major as [(p/5, p%5)].  The Phillips step sends [(r,c)] to
    [((r+1) mod 5, (c+1) mod 5)]; the inverse step subtracts one from each (i.e. adds 4 mod 5).
    Both are permutations of [0..24].  We tabulate them as index lists so everything below is a
    finite [is_perm] fact discharged by [vm_compute]. *)

Definition prow (p : nat) : nat := p / 5.
Definition pcol (p : nat) : nat := p mod 5.
Definition pmk  (r c : nat) : nat := 5 * r + c.

(** Down-right: [(r,c) -> (r+1 mod 5, c+1 mod 5)].  As a function on a raw position. *)
Definition step_dr (p : nat) : nat := pmk ((prow p + 1) mod 5) ((pcol p + 1) mod 5).
(** Up-left: the inverse step [(r,c) -> (r+4 mod 5, c+4 mod 5)]. *)
Definition step_ul (p : nat) : nat := pmk ((prow p + 4) mod 5) ((pcol p + 4) mod 5).

(** Tabulated as length-25 index lists over positions [0..24]. *)
Definition dr_index : list nat := map step_dr (seq 0 25).
Definition ul_index : list nat := map step_ul (seq 0 25).

(** Both are permutations of [0..24] (finite check). *)
Lemma dr_is_perm : is_perm dr_index 25.
Proof.
  unfold is_perm. split; [| split].
  - reflexivity.
  - vm_compute. repeat (apply NoDup_cons;
      [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. vm_compute. do 25 (destruct j as [| j]; [ tauto |]). lia.
Qed.

Lemma ul_is_perm : is_perm ul_index 25.
Proof.
  unfold is_perm. split; [| split].
  - reflexivity.
  - vm_compute. repeat (apply NoDup_cons;
      [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. vm_compute. do 25 (destruct j as [| j]; [ tauto |]). lia.
Qed.

(** ** The eight squares as row-permutations of a base square

    A base square is a length-25 [position -> letter] list [base] (a permutation of [0..24]).  Grid
    [s] is [base] with its rows reordered by [row_order s], a permutation of [{0,..,4}].  We build
    each grid by gathering rows. *)

(** The eight row orders, verified against the dcode.fr construction (see header). *)
Definition row_orders : list (list nat) :=
  [ [0;1;2;3;4];
    [1;0;2;3;4];
    [2;1;0;3;4];
    [3;1;2;0;4];
    [4;1;2;3;0];
    [1;4;2;3;0];
    [2;1;4;3;0];
    [3;1;2;4;0] ].

(** Reorder the rows of [base] by [ord] (a list of 5 row indices): the new square has, at row [i],
    the base's row [nth i ord]. *)
Definition reorder_rows (ord : list nat) (base : list nat) : list nat :=
  flat_map (fun i => map (fun c => nth (pmk i c) base 0) (seq 0 5)) ord.

(** Grid [s] (0-based, [s < 8]) of a base square. *)
Definition grid (base : list nat) (s : nat) : list nat :=
  reorder_rows (nth s row_orders []) base.

(** ** A per-square Phillips substitution, as a permutation index list on letters

    Enciphering a LETTER through grid [g] (a [position -> letter] list): find the letter's position
    in [g], take the down-right neighbour's position, read the letter there.  As an index list on
    the alphabet [0..24], this is [phil_alpha g = map (fun l => letter at step_dr(pos of l in g)) ..].
    Equivalently it is the composition [g o step_dr o g^{-1}] read as a table — a conjugate of the
    fixed position permutation by the square, hence a permutation of the alphabet. *)

Definition pos_in (g : list nat) (l : nat) : nat := find_first l g.

(** The alphabet map of grid [g]: at plaintext letter [l], the ciphertext letter. *)
Definition phil_alpha (g : list nat) : list nat :=
  map (fun l => nth (step_dr (pos_in g l)) g 0) (seq 0 25).

(** ** The concrete base square (keyword PHILLIPS, Z omitted) and the eight grids

    Standard keyed square: keyword PHILLIPS with duplicates removed (P H I L S), then the remaining
    letters A B C D E F G ... (omitting Z, which Phillips drops).  Row-major:

        P H I L S / A B C D E / F G J K M / N O Q R T / U V W X Y

    Letters A=0..Y=24 (Z=25 omitted).  P=15 H=7 I=8 L=11 S=18, then A0 B1 C2 D3 E4 F5 G6 J9 K10 M12
    N13 O14 Q16 R17 T19 U20 V21 W22 X23 Y24. *)
Definition base_sq : list nat :=
  [ 15; 7; 8; 11; 18;    (* P H I L S *)
    0; 1; 2; 3; 4;       (* A B C D E *)
    5; 6; 9; 10; 12;     (* F G J K M *)
    13; 14; 16; 17; 19;  (* N O Q R T *)
    20; 21; 22; 23; 24 ]. (* U V W X Y *)

(** The base square is a permutation of [0..24]. *)
Lemma base_is_perm : is_perm base_sq 25.
Proof.
  unfold is_perm. split; [| split].
  - reflexivity.
  - vm_compute. repeat (apply NoDup_cons;
      [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. vm_compute. do 25 (destruct j as [| j]; [ tauto |]). lia.
Qed.

(** Each grid is a permutation of [0..24] (finite check for all eight). *)
Lemma grid_is_perm : forall s, s < 8 -> is_perm (grid base_sq s) 25.
Proof.
  intros s Hs.
  do 8 (destruct s as [| s]; [
    unfold is_perm; split; [ reflexivity | split;
      [ vm_compute; repeat (apply NoDup_cons;
          [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]);
        apply NoDup_nil
      | intros j Hj; vm_compute; do 25 (destruct j as [| j]; [ tauto |]); lia ] ] |]).
  lia.
Qed.

(** Each per-square alphabet [phil_alpha (grid base_sq s)] is a permutation of [0..24] — the eight
    Phillips substitutions are genuine elements of Sym(25). *)
Lemma phil_alpha_is_perm : forall s, s < 8 -> is_perm (phil_alpha (grid base_sq s)) 25.
Proof.
  intros s Hs.
  do 8 (destruct s as [| s]; [
    unfold is_perm; split; [ reflexivity | split;
      [ vm_compute; repeat (apply NoDup_cons;
          [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]);
        apply NoDup_nil
      | intros j Hj; vm_compute; do 25 (destruct j as [| j]; [ tauto |]); lia ] ] |]).
  lia.
Qed.

(** ** Per-symbol substitution through a permutation alphabet (reused from the Substitution layer)

    Enciphering one letter [l] through alphabet [sigma] reads [sigma] at index [l]; decrypting reads
    the inverse alphabet [inv_index sigma 25].  These are the same [subst_symbol]-shaped maps as
    [Substitution.v], specialized to the 25-letter Phillips alphabet.  The round-trip is exactly
    [inv_index]'s [is_inverse_index] read at the symbol level. *)

Definition subst_sym (sigma : list nat) (l : nat) : nat := nth l sigma 0.
Definition subst_sym_inv (sigma : list nat) (l : nat) : nat := nth l (inv_index sigma 25) 0.

(** The per-square inverse fact: [sigma^{-1} o sigma = id] on the 25-letter alphabet. *)
Lemma subst_sym_inverse :
  forall sigma l,
    is_perm sigma 25 -> l < 25 ->
    subst_sym_inv sigma (subst_sym sigma l) = l.
Proof.
  intros sigma l Hperm Hl.
  unfold subst_sym_inv, subst_sym.
  destruct Hperm as (Hlen & Hnd & Hcov).
  (* forward lookup stays in range *)
  assert (Hfwd : nth l sigma 0 < 25).
  { pose proof (is_perm_indices_ok sigma 25 (conj Hlen (conj Hnd Hcov))) as [_ Hb].
    apply Hb. exact Hl. }
  set (v := nth l sigma 0) in *.
  assert (Hin_v : In v sigma) by (apply nth_In; rewrite Hlen; exact Hl).
  rewrite inv_index_nth by exact Hfwd.
  (* [find_first v sigma] is the index whose value is [v]; by NoDup it is [l]. *)
  assert (Hff_val : nth (find_first v sigma) sigma 0 = v)
    by (apply find_first_correct; exact Hin_v).
  assert (Hff_bound : find_first v sigma < 25)
    by (rewrite <- Hlen; apply find_first_bound; exact Hin_v).
  apply (proj1 (NoDup_nth sigma 0) Hnd).
  - rewrite Hlen. exact Hff_bound.
  - rewrite Hlen. exact Hl.
  - rewrite Hff_val. reflexivity.
Qed.

(** *** HEADLINE 1 — each of the eight per-square substitutions is invertible.

    For every grid [s < 8], enciphering a letter through the Phillips substitution
    [phil_alpha (grid base_sq s)] and then decrypting through its inverse alphabet returns the
    original letter. *)
Theorem phillips_square_invertible :
  forall s l,
    s < 8 -> l < 25 ->
    subst_sym_inv (phil_alpha (grid base_sq s)) (subst_sym (phil_alpha (grid base_sq s)) l) = l.
Proof.
  intros s l Hs Hl.
  apply subst_sym_inverse; [ apply phil_alpha_is_perm; exact Hs | exact Hl ].
Qed.

(** ** The period-8 block schedule and the full block cipher

    Block [i] (a group of five letters) is enciphered through square [i mod 8].  We encipher a flat
    list position-by-position: symbol at absolute position [n] belongs to block [n / 5], hence uses
    square [(n / 5) mod 8].  [sched n] names that square. *)

Definition sched (n : nat) : nat := (n / 5) mod 8.

Lemma sched_lt : forall n, sched n < 8.
Proof. intro n. unfold sched. apply Nat.mod_upper_bound. lia. Qed.

(** Encipher/decipher one symbol at absolute position [n]. *)
Definition phil_enc_sym (n l : nat) : nat := subst_sym     (phil_alpha (grid base_sq (sched n))) l.
Definition phil_dec_sym (n l : nat) : nat := subst_sym_inv (phil_alpha (grid base_sq (sched n))) l.

(** Position-indexed enciphering of a whole message (a list of letter codes [< 25]). *)
Fixpoint enc_from (n : nat) (msg : list nat) : list nat :=
  match msg with
  | []      => []
  | l :: ls => phil_enc_sym n l :: enc_from (S n) ls
  end.
Fixpoint dec_from (n : nat) (ct : list nat) : list nat :=
  match ct with
  | []      => []
  | l :: ls => phil_dec_sym n l :: dec_from (S n) ls
  end.

Definition phil_enc (msg : list nat) : list nat := enc_from 0 msg.
Definition phil_dec (ct  : list nat) : list nat := dec_from 0 ct.

Definition text (msg : list nat) : Prop := Forall (fun l => l < 25) msg.

(** The per-symbol round-trip at an arbitrary absolute position: decrypt inverts encrypt.  This is
    [phillips_square_invertible] specialized to the schedule's chosen square. *)
Lemma phil_sym_roundtrip :
  forall n l, l < 25 -> phil_dec_sym n (phil_enc_sym n l) = l.
Proof.
  intros n l Hl. unfold phil_dec_sym, phil_enc_sym.
  apply phillips_square_invertible; [ apply sched_lt | exact Hl ].
Qed.

(** *** HEADLINE 2 — the full period-8 block cipher round-trips.

    Decrypting the ciphertext of any in-range message (offset-generalized so the two index-aligned
    traversals stay in lockstep on the schedule) returns the original message. *)
Lemma dec_enc_from :
  forall msg n, Forall (fun l => l < 25) msg -> dec_from n (enc_from n msg) = msg.
Proof.
  induction msg as [| l ls IH]; intros n Hall.
  - reflexivity.
  - simpl. inversion Hall as [| ? ? Hl Hrest]; subst.
    rewrite phil_sym_roundtrip by exact Hl.
    rewrite IH by exact Hrest. reflexivity.
Qed.

Theorem phillips_roundtrip :
  forall msg, text msg -> phil_dec (phil_enc msg) = msg.
Proof.
  intros msg Htext. unfold phil_dec, phil_enc. apply dec_enc_from. exact Htext.
Qed.

(** Encryption is injective on in-range messages — the concrete face of injectivity from the
    round-trip. *)
Theorem phillips_enc_injective :
  forall msg1 msg2, text msg1 -> text msg2 -> phil_enc msg1 = phil_enc msg2 -> msg1 = msg2.
Proof.
  intros msg1 msg2 Ht1 Ht2 Henc.
  rewrite <- (phillips_roundtrip msg1 Ht1), <- (phillips_roundtrip msg2 Ht2).
  unfold phil_dec. rewrite Henc. reflexivity.
Qed.

(** ** Concrete test vectors (pinned by [vm_compute])

    We pin the eight grids' first entries, one per-square enciphering, and a full-message round-trip
    that crosses a block boundary (11 letters spans blocks 0,1,2 — squares 0,1,2). *)

(** The eight grids of [base_sq], pinned. *)
Theorem grid1_value : grid base_sq 0 = base_sq.
Proof. vm_compute. reflexivity. Qed.

(** Grid 6 (index 5) row order [1;4;2;3;0]: rows B-row, Y-row, JG-row, N-row, P-row of the base. *)
Theorem grid6_value :
  grid base_sq 5 =
    [ 0; 1; 2; 3; 4;        (* base row 1: A B C D E *)
      20; 21; 22; 23; 24;   (* base row 4: U V W X Y *)
      5; 6; 9; 10; 12;      (* base row 2: F G J K M *)
      13; 14; 16; 17; 19;   (* base row 3: N O Q R T *)
      15; 7; 8; 11; 18 ].   (* base row 0: P H I L S *)
Proof. vm_compute. reflexivity. Qed.

(** A single per-square enciphering.  In grid 1 (base), P is at position 0 = (row 0, col 0).
    Down-right -> (row 1, col 1) = position 6 = letter 'B' = code 1.  So enc of P (code 15) is 1. *)
Theorem phil_sym_test : phil_enc_sym 0 15 = 1.
Proof. vm_compute. reflexivity. Qed.

Theorem phil_sym_test_roundtrip : phil_dec_sym 0 1 = 15.
Proof. vm_compute. reflexivity. Qed.

(** A full-message test crossing block boundaries: 11 letters (blocks 0,1,2 -> squares 0,1,2).
    Plaintext = P H I L L I P S A B C (codes below), Z omitted so all letters are in [0..24]. *)
Definition msg_test : list nat := [15; 7; 8; 11; 11; 8; 15; 18; 0; 1; 2].

Theorem phil_enc_test :
  phil_enc msg_test = [1; 2; 3; 4; 4; 10; 6; 5; 7; 8; 11].
Proof. vm_compute. reflexivity. Qed.

Theorem phil_roundtrip_test : phil_dec (phil_enc msg_test) = msg_test.
Proof. vm_compute. reflexivity. Qed.
