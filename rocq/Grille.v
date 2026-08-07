From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Turning (Fleissner) grille + Swagman: the C4- and Latin-square-STRUCTURED
      transposition class

    Columnar transposition (see [Columnar.v]) is the *arbitrary*-permutation member of the
    transposition class: its key is any element of Sym(n) on the columns, unconstrained.  The
    ciphers here are the SYMMETRY-STRUCTURED members — their read-out permutation is not chosen
    freely but is FORCED by a symmetry:

      - the **turning grille** by the cyclic group C4 (four 90-degree rotations of an n x n
        stencil), and
      - **Swagman** by a k x k Latin square (each of [0..k-1] once per row and once per column).

    In both, the permutation is *valid* (a genuine bijection of the position set) exactly because
    the symmetry PARTITIONS the grid.  That partition property is the interesting content and the
    whole point of this file; once it holds, round-trip correctness and multiset-preservation are
    inherited verbatim from [RocqProofs.PermutationCipher] (the same [apply_perm] / [inv_index] /
    [perm_index_roundtrip] used by [Columnar.v] and [Bifid.v] — this file is that library's third
    consumer).

    Cross-confirmed numerically by ciphering/cas/15_grille.gp. *)

(** ** The turning grille as a rotation on cell indices

    An [n x n] grid ([n] even) has cells [0..n*n-1]; cell [(r,c)] is [r*n + c].  A 90-degree
    CLOCKWISE turn sends [(r,c)] to [(c, n-1-r)], i.e. on the flat index:

        [rot n (r*n + c) = c*n + (n-1-r)].

    A grille is a stencil with [n*n/4] holes.  Write letters through the holes, turn the stencil
    90 degrees, write more; after four turns every cell has been written exactly once.  Modelled
    as a permutation: read the holes in order, then the holes turned once, twice, thrice.  The
    VALIDITY constraint (what makes it a transposition at all) is that these four rotations
    PARTITION the [n*n] cells — each cell is uncovered by exactly one rotation. *)

Definition rot (n : nat) (cell : nat) : nat :=
  (cell mod n) * n + (n - 1 - cell / n).

(** [rot] preserves the cell range: a cell [< n*n] maps to a cell [< n*n]. *)
Lemma rot_bound :
  forall n cell, 0 < n -> cell < n * n -> rot n cell < n * n.
Proof.
  intros n cell Hn Hcell. unfold rot.
  assert (Hmod : cell mod n < n) by (apply Nat.mod_upper_bound; lia).
  assert (Hsub : n - 1 - cell / n < n) by lia.
  nia.
Qed.

(** ** The grille read-out index list

    [grille_indices n holes] is the order in which cells are filled across the four turns:
    the holes, then their images under one turn, two turns, three turns.  This one list *is* the
    grille permutation. *)
Definition rot_holes (n k : nat) (holes : list nat) : list nat :=
  List.map (fun c => Nat.iter k (rot n) c) holes.

Definition grille_indices (n : nat) (holes : list nat) : list nat :=
  rot_holes n 0 holes ++ rot_holes n 1 holes ++ rot_holes n 2 holes ++ rot_holes n 3 holes.

Lemma rot_holes_length :
  forall n k holes, length (rot_holes n k holes) = length holes.
Proof. intros n k holes. unfold rot_holes. apply List.length_map. Qed.

Lemma grille_indices_length :
  forall n holes, length (grille_indices n holes) = 4 * length holes.
Proof.
  intros n holes. unfold grille_indices.
  rewrite !length_app, !rot_holes_length. lia.
Qed.

(** ** A NoDup list of length [m] whose entries are all [< m] covers [0..m-1]

    This is the bridge from the grille's PARTITION property (no cell covered twice, and there are
    exactly [n*n] slots each in range) to full coverage — hence to [is_perm].  A general fact
    about position lists, reusable for any symmetry-structured transposition. *)
Lemma nodup_full_covers :
  forall (l : list nat) (m : nat),
    length l = m ->
    NoDup l ->
    (forall x, In x l -> x < m) ->
    forall j, j < m -> In j l.
Proof.
  intros l m Hlen Hnd Hrange j Hj.
  assert (Hincl : incl l (seq 0 m)).
  { intros x Hx. apply in_seq. split; [ lia |]. simpl. apply Hrange. exact Hx. }
  assert (Hincl2 : incl (seq 0 m) l).
  { apply NoDup_length_incl.
    - exact Hnd.
    - rewrite length_seq, Hlen. apply Nat.le_refl.
    - exact Hincl. }
  apply Hincl2. apply in_seq. lia.
Qed.

(** ** Validity of a grille: the four rotations partition the grid

    A grille on an [n x n] board is VALID when
      - [n] is positive (so cells are indexed [0..n*n-1]),
      - it has exactly [n*n/4] holes (four turns of them fill the whole board), and
      - its read-out index list has NO DUPLICATES.
    The no-duplicate condition is precisely the C4-partition property: since there are
    [4 * (n*n/4) = n*n] slots and no two coincide, they are exactly the [n*n] cells.  We package
    this as a predicate so the concrete-grille obligation is a single decidable check. *)
Definition valid_grille (n : nat) (holes : list nat) : Prop :=
  0 < n /\
  4 * length holes = n * n /\
  Forall (fun c => c < n * n) holes /\
  NoDup (grille_indices n holes).

(** Each rotated-hole list stays in range: rotations of in-range cells are in-range cells. *)
Lemma rot_holes_in_range :
  forall n k holes,
    0 < n ->
    Forall (fun c => c < n * n) holes ->
    Forall (fun c => c < n * n) (rot_holes n k holes).
Proof.
  intros n k holes Hn Hf. unfold rot_holes.
  apply Forall_map. eapply Forall_impl; [| exact Hf].
  intros c Hc. simpl.
  induction k as [| k' IH]; simpl.
  - exact Hc.
  - apply rot_bound; [ exact Hn | exact IH ].
Qed.

(** Every cell of a grille's read-out is a valid position [< n*n]. *)
Lemma grille_indices_in_range :
  forall n holes,
    0 < n ->
    Forall (fun c => c < n * n) holes ->
    forall x, In x (grille_indices n holes) -> x < n * n.
Proof.
  intros n holes Hn Hf x Hx.
  unfold grille_indices in Hx.
  rewrite !in_app_iff in Hx.
  assert (Hall : forall k, In x (rot_holes n k holes) -> x < n * n).
  { intros k Hin.
    pose proof (rot_holes_in_range n k holes Hn Hf) as Hr.
    rewrite Forall_forall in Hr. apply Hr. exact Hin. }
  destruct Hx as [H | [H | [H | H]]]; eapply Hall; exact H.
Qed.

(** ** The headline: a valid grille yields a permutation of the [n*n] cells

    The read-out list has length [n*n] (four turns of [n*n/4] holes), no duplicates (the C4
    partition), and every entry is in range — so by [nodup_full_covers] it covers every cell,
    i.e. it is an element of Sym(n*n). *)
Theorem grille_key_perm :
  forall n holes,
    valid_grille n holes ->
    is_perm (grille_indices n holes) (n * n).
Proof.
  intros n holes (Hn & Hcount & Hrange & Hnd).
  assert (Hlen : length (grille_indices n holes) = n * n).
  { rewrite grille_indices_length. lia. }
  unfold is_perm. split; [| split].
  - exact Hlen.
  - exact Hnd.
  - apply (nodup_full_covers (grille_indices n holes) (n * n)).
    + exact Hlen.
    + exact Hnd.
    + apply grille_indices_in_range; [ exact Hn | exact Hrange ].
Qed.

(** ** The cipher, over opaque letters ([list Z])

    Encryption gathers the message through the grille read-out order; decryption gathers the
    ciphertext through the inverse index list.  As with columnar, nothing inspects a letter's
    value — only positions move. *)

Definition grille_enc (n : nat) (holes : list nat) (msg : list Z) : list Z :=
  apply_perm 0%Z (grille_indices n holes) msg.

Definition grille_dec (n : nat) (holes : list nat) (ct : list Z) : list Z :=
  apply_perm 0%Z (inv_index (grille_indices n holes) (n * n)) ct.

(** ** Correctness: decrypt inverts encrypt, for any valid grille and full board.

    Immediate from the cipher-agnostic [perm_index_roundtrip]: the grille read-out is a
    permutation ([grille_key_perm]), and gathering by a permutation then its inverse is the
    identity. *)
Theorem grille_roundtrip :
  forall n holes msg,
    valid_grille n holes ->
    length msg = n * n ->
    grille_dec n holes (grille_enc n holes msg) = msg.
Proof.
  intros n holes msg Hvalid Hlen.
  unfold grille_dec, grille_enc.
  apply (perm_index_roundtrip 0%Z (grille_indices n holes) msg (n * n)).
  - exact Hlen.
  - apply grille_key_perm. exact Hvalid.
Qed.

(** ** The multiset of letters is preserved (transposition moves, never substitutes). *)
Theorem grille_is_permutation :
  forall n holes msg,
    valid_grille n holes ->
    length msg = n * n ->
    Permutation (grille_enc n holes msg) msg.
Proof.
  intros n holes msg Hvalid Hlen.
  unfold grille_enc.
  apply (apply_perm_is_permutation 0%Z (grille_indices n holes) msg (n * n)).
  - exact Hlen.
  - apply grille_key_perm. exact Hvalid.
Qed.

(** ** A concrete 4x4 grille, pinned by [vm_compute]

    Board [n = 4], 4 holes at cells [[0;1;2;5]] (one from each C4-orbit of the 16 cells:
    the orbits are [{0,3,15,12}], [{1,7,14,8}], [{2,11,13,4}], [{5,6,10,9}]).  The read-out order
    across the four turns is [[0;1;2;5; 3;7;11;6; 15;14;13;10; 12;8;4;9]] — a permutation of
    [0..15], as [grille4_key_is_perm] certifies.  Cross-checked in ciphering/cas/15_grille.gp. *)

Definition grille4_holes : list nat := [0; 1; 2; 5].

Theorem grille4_indices_value :
  grille_indices 4 grille4_holes = [0; 1; 2; 5; 3; 7; 11; 6; 15; 14; 13; 10; 12; 8; 4; 9].
Proof. vm_compute. reflexivity. Qed.

Theorem grille4_valid : valid_grille 4 grille4_holes.
Proof.
  unfold valid_grille. split; [ lia | split; [ reflexivity | split ]].
  - unfold grille4_holes. repeat constructor; simpl; lia.
  - rewrite grille4_indices_value.
    repeat (constructor; [ simpl; intuition (try lia) |]). constructor.
Qed.

Theorem grille4_key_is_perm : is_perm (grille_indices 4 grille4_holes) 16.
Proof.
  change 16 with (4 * 4). apply grille_key_perm. exact grille4_valid.
Qed.

(* ABCDEFGHIJKLMNOP as residues A=0..P=15 *)
Definition msg_ABCD : list Z :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15]%Z.
(* the read-out [0;1;2;5;3;7;11;6;15;14;13;10;12;8;4;9] gathered from msg_ABCD *)
Definition ct_grille4 : list Z :=
  [0;1;2;5;3;7;11;6;15;14;13;10;12;8;4;9]%Z.

Theorem grille4_test_vector :
  grille_enc 4 grille4_holes msg_ABCD = ct_grille4.
Proof. vm_compute. reflexivity. Qed.

Theorem grille4_test_vector_roundtrip :
  grille_dec 4 grille4_holes ct_grille4 = msg_ABCD.
Proof. vm_compute. reflexivity. Qed.

(** * Swagman: a transposition governed by a k x k Latin square

    Swagman writes the message into a [k x k] block and permutes positions *within each column*
    by a Latin square [L]: [L] is a [k x k] array in which each of [0..k-1] appears exactly once
    per row and once per column.  Row [i] of [L] tells how the [i]-th intake reorders the [k]
    rows; the Latin property guarantees each source cell is read exactly once — again a PARTITION,
    now enforced by the Latin-square symmetry rather than by C4.

    We model the single-block Swagman permutation on the [k*k] cells of one block.  With cell
    [(r,c)] flattened as [r*k + c], the Swagman read-out sends output cell [(i,c)] to source cell
    [(L[i][c], c)]: within each column [c], the entries of column [c] of [L] (a permutation of
    [0..k-1], by the Latin property down columns) permute the rows.  The index list is:

        [swagman_indices k L = [ nth c (nth i L []) * k + c | i <- 0..k-1, c <- 0..k-1 ]].

    As with the grille, once we know the read-out has no duplicates and is in range on a valid
    Latin square, [is_perm] follows from [nodup_full_covers] and everything else is inherited.
    We prove the general partition->permutation and round-trip theorems from a [valid_swagman]
    bundle (in-range + NoDup of the read-out — the concrete no-collision witness of the Latin
    property), and pin a concrete [3 x 3] Latin square with [vm_compute].  (Deriving NoDup
    abstractly from the row/column Latin axioms is a straightforward but longer combinatorial
    argument; we scope this file to the partition-driven permutation core, exactly as for the
    grille, and discharge the Latin property concretely on the test square.) *)

Definition swagman_indices (k : nat) (L : list (list nat)) : list nat :=
  flat_map (fun i => List.map (fun c => nth c (nth i L []) 0 * k + c) (seq 0 k)) (seq 0 k).

(** [list_sum] of a constant-[w] list over [seq 0 m] is [m * w]. *)
Lemma list_sum_const_seq :
  forall m w, list_sum (List.map (fun _ : nat => w) (seq 0 m)) = m * w.
Proof.
  intros m w. induction m as [| m' IH]; simpl.
  - reflexivity.
  - rewrite <- seq_shift, map_map. simpl.
    replace (List.map (fun _ : nat => w) (seq 1 m'))
       with (List.map (fun _ : nat => w) (seq 0 m')).
    2:{ rewrite <- seq_shift, map_map. reflexivity. }
    rewrite IH. lia.
Qed.

Lemma swagman_indices_length :
  forall k L, length (swagman_indices k L) = k * k.
Proof.
  intros k L. unfold swagman_indices.
  rewrite flat_map_concat_map, length_concat, map_map.
  erewrite map_ext with (g := fun _ => k).
  2:{ intro i. rewrite List.length_map, List.length_seq. reflexivity. }
  apply list_sum_const_seq.
Qed.

Definition valid_swagman (k : nat) (L : list (list nat)) : Prop :=
  0 < k /\
  Forall (fun x => x < k * k) (swagman_indices k L) /\
  NoDup (swagman_indices k L).

Theorem swagman_key_perm :
  forall k L,
    valid_swagman k L ->
    is_perm (swagman_indices k L) (k * k).
Proof.
  intros k L (Hk & Hrange & Hnd).
  assert (Hlen : length (swagman_indices k L) = k * k) by apply swagman_indices_length.
  unfold is_perm. split; [| split].
  - exact Hlen.
  - exact Hnd.
  - apply (nodup_full_covers (swagman_indices k L) (k * k)).
    + exact Hlen.
    + exact Hnd.
    + intros x Hx. rewrite Forall_forall in Hrange. apply Hrange. exact Hx.
Qed.

Definition swagman_enc (k : nat) (L : list (list nat)) (msg : list Z) : list Z :=
  apply_perm 0%Z (swagman_indices k L) msg.

Definition swagman_dec (k : nat) (L : list (list nat)) (ct : list Z) : list Z :=
  apply_perm 0%Z (inv_index (swagman_indices k L) (k * k)) ct.

Theorem swagman_roundtrip :
  forall k L msg,
    valid_swagman k L ->
    length msg = k * k ->
    swagman_dec k L (swagman_enc k L msg) = msg.
Proof.
  intros k L msg Hvalid Hlen.
  unfold swagman_dec, swagman_enc.
  apply (perm_index_roundtrip 0%Z (swagman_indices k L) msg (k * k)).
  - exact Hlen.
  - apply swagman_key_perm. exact Hvalid.
Qed.

(** ** A concrete 3x3 Latin square, pinned by [vm_compute]

    [L = [[0;1;2];[1;2;0];[2;0;1]]] — the cyclic Latin square of order 3.  Its Swagman read-out
    is a permutation of [0..8]. *)

Definition swagman3_L : list (list nat) :=
  [[0; 1; 2]; [1; 2; 0]; [2; 0; 1]].

Theorem swagman3_indices_value :
  swagman_indices 3 swagman3_L = [0; 4; 8; 3; 7; 2; 6; 1; 5].
Proof. vm_compute. reflexivity. Qed.

Theorem swagman3_valid : valid_swagman 3 swagman3_L.
Proof.
  unfold valid_swagman. split; [ lia | split ].
  - rewrite swagman3_indices_value.
    repeat (constructor; [ simpl; lia |]). constructor.
  - rewrite swagman3_indices_value.
    repeat (constructor; [ simpl; intuition (try lia) |]). constructor.
Qed.

Theorem swagman3_key_is_perm : is_perm (swagman_indices 3 swagman3_L) 9.
Proof.
  change 9 with (3 * 3). apply swagman_key_perm. exact swagman3_valid.
Qed.

Definition msg_swag3 : list Z := [0;1;2;3;4;5;6;7;8]%Z.
Definition ct_swag3 : list Z := [0;4;8;3;7;2;6;1;5]%Z.

Theorem swagman3_test_vector :
  swagman_enc 3 swagman3_L msg_swag3 = ct_swag3.
Proof. vm_compute. reflexivity. Qed.

Theorem swagman3_test_vector_roundtrip :
  swagman_dec 3 swagman3_L ct_swag3 = msg_swag3.
Proof. vm_compute. reflexivity. Qed.
