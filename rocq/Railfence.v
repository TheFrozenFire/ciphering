From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Rail fence + route: the GEOMETRY-STRUCTURED transposition class

    Columnar transposition (see [Columnar.v]) is the *arbitrary*-permutation member of the
    transposition class: its key is any element of Sym(W) on the columns, chosen freely.  The
    turning grille and Swagman (see [Grille.v]) are the SYMMETRY-STRUCTURED members: their
    read-out is FORCED by a group action (C4) or a Latin square.  The ciphers here are the
    GEOMETRY-STRUCTURED members — their read-out permutation is not chosen at all but is FIXED by
    a *traversal geometry* over a grid or zigzag path:

      - the **rail fence** writes the message in a zigzag down [R] rails and back up, then reads
        it off rail by rail; the permutation is entirely determined by [(R, n)], with no key, and
      - a **route** cipher writes the message row-major into a [W]-column grid and reads it out
        along a geometric route (here: column by column — a "route" that is again fixed by [(W, n)]).

    In every case the read-out is a genuine bijection of the position set because the traversal
    *partitions* the positions: each position is visited exactly once.  We capture that partition
    once, abstractly, as [partition_by_key_perm] — grouping [seq 0 n] by any key function whose
    values land in [{0,..,B-1}] and concatenating the buckets is a permutation of [seq 0 n].  Both
    the rail fence (key = which rail) and the columnar route (key = which physical column) are then
    one-line instances, and round-trip correctness + multiset-preservation are inherited verbatim
    from [RocqProofs.PermutationCipher] (the same [apply_perm] / [inv_index] / [perm_index_roundtrip]
    used by [Columnar.v] and [Grille.v] — this file is that library's next consumer).

    Cross-confirmed numerically by ciphering/cas/17_railfence.gp. *)

(** ** The reusable partition-by-key permutation

    [buckets f B n = flat_map (fun k => filter (fun i => f i =? k) (seq 0 n)) (seq 0 B)] is the
    "stable partition" of [{0,..,n-1}] by the key function [f]: it lists the positions whose key is
    [0], then those whose key is [1], and so on up to [B-1], each bucket in increasing order.  When
    every position's key is [< B], no position is dropped and none is duplicated — so the whole
    thing is a permutation of [seq 0 n].  This is the single geometric fact both ciphers rest on. *)

Definition buckets (f : nat -> nat) (B n : nat) : list nat :=
  flat_map (fun k => filter (fun i => Nat.eqb (f i) k) (seq 0 n)) (seq 0 B).

(** Splitting a list by a boolean predicate and concatenating both halves is a permutation of the
    original — the elementary "partition preserves the multiset" fact, proven inline as the stdlib
    has no ready-made [Permutation (filter p l ++ filter (negb p) l) l]. *)
Lemma filter_partition_perm :
  forall (p : nat -> bool) (l : list nat),
    Permutation (filter p l ++ filter (fun x => negb (p x)) l) l.
Proof.
  intros p l. induction l as [| x xs IH]; simpl; [ apply Permutation_refl |].
  destruct (p x) eqn:Hpx; simpl.
  - apply Permutation_cons; [ reflexivity | exact IH ].
  - (* x goes to the second half: (filter p xs) ++ (x :: filter negp xs) ~ x :: xs *)
    rewrite <- Permutation_middle. apply Permutation_cons; [ reflexivity | exact IH ].
Qed.

(** Pre-removing the [lo]-keyed elements does not change the bucket for any [k <> lo]. *)
Lemma filter_key_remove_other :
  forall (f : nat -> nat) (lo k : nat) (l : list nat),
    k <> lo ->
    filter (fun i => Nat.eqb (f i) k) (filter (fun i => negb (Nat.eqb (f i) lo)) l)
    = filter (fun i => Nat.eqb (f i) k) l.
Proof.
  intros f lo k l Hne. induction l as [| x xs IH]; simpl; [ reflexivity |].
  destruct (Nat.eqb (f x) lo) eqn:Hxlo; simpl.
  - apply Nat.eqb_eq in Hxlo.
    assert (Hxk : Nat.eqb (f x) k = false) by (apply Nat.eqb_neq; lia).
    rewrite Hxk. exact IH.
  - destruct (Nat.eqb (f x) k) eqn:Hxk; simpl; [ f_equal |]; exact IH.
Qed.

(** Over any key list [ks] none of whose members is [lo], pre-removing the [lo]-keyed elements
    leaves every bucket unchanged — the flat_map form of [filter_key_remove_other]. *)
Lemma flat_map_bucket_remove_other :
  forall (f : nat -> nat) (lo : nat) (ks l : list nat),
    ~ In lo ks ->
    flat_map (fun k => filter (fun i => Nat.eqb (f i) k) l) ks =
    flat_map (fun k => filter (fun i => Nat.eqb (f i) k)
                          (filter (fun i => negb (Nat.eqb (f i) lo)) l)) ks.
Proof.
  intros f lo ks l Hlo. induction ks as [| k ks' IH]; simpl; [ reflexivity |].
  rewrite <- IH by (intro Hin; apply Hlo; right; exact Hin).
  f_equal. symmetry. apply filter_key_remove_other.
  intro Heq. apply Hlo. left. exact Heq.
Qed.

(** A helper: a list partitioned by an in-range key over the bucket range [seq lo B'] is a
    permutation of exactly the elements whose key sits in [[lo, lo+B')].  Stated over an arbitrary
    starting list [l] so the induction on the bucket range goes through. *)
Lemma flat_map_filter_key_perm :
  forall (l : list nat) (f : nat -> nat) (lo B' : nat),
    (forall i, In i l -> lo <= f i < lo + B') ->
    Permutation
      (flat_map (fun k => filter (fun i => Nat.eqb (f i) k) l) (seq lo B'))
      l.
Proof.
  intros l f lo B'. revert l lo.
  induction B' as [| B'' IH]; intros l lo Hrange.
  - (* no buckets: every key would need lo <= f i < lo, impossible, so l is empty *)
    simpl. destruct l as [| x xs].
    + apply Permutation_refl.
    + exfalso. specialize (Hrange x (or_introl eq_refl)). lia.
  - (* buckets lo, lo+1, .., lo+B''.  Split l on (f i =? lo). *)
    simpl.
    (* First, rewrite each later bucket to run on the leftovers (f i <> lo): the buckets for
       k in [seq (S lo) B''] are unaffected (filter_key_remove_other). *)
    assert (Hrest :
      flat_map (fun k => filter (fun i => Nat.eqb (f i) k) l) (seq (S lo) B'') =
        flat_map (fun k => filter (fun i => Nat.eqb (f i) k)
                              (filter (fun i => negb (Nat.eqb (f i) lo)) l)) (seq (S lo) B'')).
    { apply flat_map_bucket_remove_other.
      intro Hin. apply in_seq in Hin. lia. }
    rewrite Hrest.
    (* IH on the leftover list; then partition-permutation joins the head bucket. *)
    assert (Hleftover_range :
      forall i, In i (filter (fun i => negb (Nat.eqb (f i) lo)) l) ->
                S lo <= f i < S lo + B'').
    { intros i Hi. apply filter_In in Hi. destruct Hi as [Hin Hneg].
      apply negb_true_iff in Hneg. apply Nat.eqb_neq in Hneg.
      specialize (Hrange i Hin). lia. }
    rewrite (IH (filter (fun i => negb (Nat.eqb (f i) lo)) l) (S lo) Hleftover_range).
    apply filter_partition_perm.
Qed.

(** The headline abstract lemma: buckets over [0..B-1] of an in-range key are a permutation of
    [seq 0 n]. *)
Lemma buckets_perm :
  forall f B n,
    (forall i, i < n -> f i < B) ->
    Permutation (buckets f B n) (seq 0 n).
Proof.
  intros f B n Hkey. unfold buckets.
  apply (flat_map_filter_key_perm (seq 0 n) f 0 B).
  intros i Hi. apply in_seq in Hi. destruct Hi as [_ Hi]. specialize (Hkey i Hi). lia.
Qed.

(** From the permutation we get [is_perm] for free: same length, no duplicates ([seq] has none),
    and coverage (a [Permutation] preserves membership).  This is the bridge for every
    geometry-structured read-out. *)
Lemma buckets_is_perm :
  forall f B n,
    (forall i, i < n -> f i < B) ->
    is_perm (buckets f B n) n.
Proof.
  intros f B n Hkey.
  pose proof (buckets_perm f B n Hkey) as Hperm.
  unfold is_perm. split; [| split].
  - rewrite (Permutation_length Hperm). apply length_seq.
  - apply (Permutation_NoDup (Permutation_sym Hperm)). apply seq_NoDup.
  - intros j Hj. apply (Permutation_in _ (Permutation_sym Hperm)).
    apply in_seq. lia.
Qed.

(** * Rail fence *)

(** ** Which rail a position sits on

    Writing down rails [0,1,..,R-1] then back up [R-2,..,1] then down again is a zigzag of period
    [2*(R-1)].  Within one period, index [p] is on rail [p] on the way down ([p < R]) and on rail
    [2*(R-1) - p] on the way up.  For [R = 1] the "period" degenerates; we special-case it so the
    single rail is [0] for every position. *)
Definition rail_of (R i : nat) : nat :=
  match R with
  | 0 => 0
  | 1 => 0
  | _ => let cyc := 2 * (R - 1) in
         let p := i mod cyc in
         if p <? R then p else cyc - p
  end.

(** Every position lands on a rail [< R] (for [R > 0]).  This is the key-in-range fact that turns
    the rail-fence read-out into a permutation. *)
Lemma rail_of_bound :
  forall R i, 0 < R -> rail_of R i < R.
Proof.
  intros R i HR. unfold rail_of.
  destruct R as [| [| R'']]; [ lia | lia |].
  set (cyc := 2 * (S (S R'') - 1)).
  assert (Hcyc : cyc = 2 * (S R'')) by (unfold cyc; lia).
  set (p := i mod cyc).
  assert (Hp : p < cyc).
  { unfold p. apply Nat.mod_upper_bound. lia. }
  destruct (p <? S (S R'')) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. exact Hlt.
  - apply Nat.ltb_ge in Hlt. lia.
Qed.

(** ** The rail-fence read-out index list

    Read rail [0] top to bottom (i.e. the positions whose rail is [0], in increasing order), then
    rail [1], and so on.  This is exactly [buckets (rail_of R) R n]: the partition of [{0,..,n-1}]
    by rail.  No key — the permutation is a pure function of [(R, n)]. *)
Definition railfence_indices (R n : nat) : list nat :=
  buckets (rail_of R) R n.

(** The read-out is a permutation of the [n] positions: the zigzag visits each once. *)
Theorem railfence_key_perm :
  forall R n, 0 < R -> is_perm (railfence_indices R n) n.
Proof.
  intros R n HR. unfold railfence_indices.
  apply buckets_is_perm. intros i Hi. apply rail_of_bound. exact HR.
Qed.

(** ** The cipher, over opaque letters ([list Z])

    Encryption gathers the message through the rail read-out order; decryption gathers the
    ciphertext through the inverse index list.  As in [Columnar.v] / [Grille.v], nothing inspects a
    letter's value — only positions move. *)

Definition railfence_enc (R n : nat) (msg : list Z) : list Z :=
  apply_perm 0%Z (railfence_indices R n) msg.

Definition railfence_dec (R n : nat) (ct : list Z) : list Z :=
  apply_perm 0%Z (inv_index (railfence_indices R n) n) ct.

(** ** Correctness: decrypt inverts encrypt, for any [R > 0] and matching length. *)
Theorem railfence_roundtrip :
  forall R n msg,
    0 < R ->
    length msg = n ->
    railfence_dec R n (railfence_enc R n msg) = msg.
Proof.
  intros R n msg HR Hlen.
  unfold railfence_dec, railfence_enc.
  apply (perm_index_roundtrip 0%Z (railfence_indices R n) msg n).
  - exact Hlen.
  - apply railfence_key_perm. exact HR.
Qed.

(** ** The multiset of letters is preserved (transposition moves, never substitutes). *)
Theorem railfence_is_permutation :
  forall R n msg,
    0 < R ->
    length msg = n ->
    Permutation (railfence_enc R n msg) msg.
Proof.
  intros R n msg HR Hlen.
  unfold railfence_enc.
  apply (apply_perm_is_permutation 0%Z (railfence_indices R n) msg n).
  - exact Hlen.
  - apply railfence_key_perm. exact HR.
Qed.

(** ** The canonical test vector, pinned by [vm_compute]

    The textbook rail-fence example: "WEAREDISCOVEREDFLEEATONCE" (25 letters) on [R = 3] rails
    enciphers to "WECRLTEERDSOEEFEAOCAIVDEN".  The read-out index list is
    [[0;4;8;12;16;20;24; 1;3;5;7;9;11;13;15;17;19;21;23; 2;6;10;14;18;22]] — rail 0 (every 4th
    from 0), then rail 1 (the odd positions), then rail 2 (every 4th from 2).  Cross-checked in
    ciphering/cas/17_railfence.gp. *)

Theorem railfence3_indices_value :
  railfence_indices 3 25
  = [0;4;8;12;16;20;24; 1;3;5;7;9;11;13;15;17;19;21;23; 2;6;10;14;18;22].
Proof. vm_compute. reflexivity. Qed.

(* WEAREDISCOVEREDFLEEATONCE as residues A=0..Z=25 *)
Definition msg_RAIL : list Z :=
  [22;4;0;17;4;3;8;18;2;14;21;4;17;4;3;5;11;4;4;0;19;14;13;2;4]%Z.
(* WECRLTEERDSOEEFEAOCAIVDEN *)
Definition ct_RAIL : list Z :=
  [22;4;2;17;11;19;4;4;17;3;18;14;4;4;5;4;0;14;2;0;8;21;3;4;13]%Z.

Theorem railfence3_test_vector :
  railfence_enc 3 25 msg_RAIL = ct_RAIL.
Proof. vm_compute. reflexivity. Qed.

Theorem railfence3_test_vector_roundtrip :
  railfence_dec 3 25 ct_RAIL = msg_RAIL.
Proof. vm_compute. reflexivity. Qed.

Theorem railfence3_key_is_perm : is_perm (railfence_indices 3 25) 25.
Proof. apply railfence_key_perm. lia. Qed.

(** * A route cipher: column read-out of a [W]-column grid

    A "route" cipher writes the message row-major into a [W]-column grid and reads it out along a
    fixed geometric route.  The cleanest route is *by columns*: read column [0] top to bottom, then
    column [1], and so on.  As a partition-by-key this is [buckets (fun i => i mod W) W n]: group
    the positions by their column [i mod W].  (This is exactly complete columnar transposition with
    the IDENTITY key — geometry, not a keyed choice; a genuine spiral route is the same partition
    idea with a serpentine key function, left as noted scope.)

    We model the column route solidly and inherit everything.  Requires [W | n] (a full grid) so
    the route is a clean bijection, matching the complete-columnar convention in [Columnar.v]. *)

Definition route_col_indices (W n : nat) : list nat :=
  buckets (fun i => i mod W) W n.

Theorem route_col_key_perm :
  forall W n, 0 < W -> is_perm (route_col_indices W n) n.
Proof.
  intros W n HW. unfold route_col_indices.
  apply buckets_is_perm. intros i Hi. apply Nat.mod_upper_bound. lia.
Qed.

Definition route_col_enc (W n : nat) (msg : list Z) : list Z :=
  apply_perm 0%Z (route_col_indices W n) msg.

Definition route_col_dec (W n : nat) (ct : list Z) : list Z :=
  apply_perm 0%Z (inv_index (route_col_indices W n) n) ct.

Theorem route_col_roundtrip :
  forall W n msg,
    0 < W ->
    length msg = n ->
    route_col_dec W n (route_col_enc W n msg) = msg.
Proof.
  intros W n msg HW Hlen.
  unfold route_col_dec, route_col_enc.
  apply (perm_index_roundtrip 0%Z (route_col_indices W n) msg n).
  - exact Hlen.
  - apply route_col_key_perm. exact HW.
Qed.

Theorem route_col_is_permutation :
  forall W n msg,
    0 < W ->
    length msg = n ->
    Permutation (route_col_enc W n msg) msg.
Proof.
  intros W n msg HW Hlen.
  unfold route_col_enc.
  apply (apply_perm_is_permutation 0%Z (route_col_indices W n) msg n).
  - exact Hlen.
  - apply route_col_key_perm. exact HW.
Qed.

(** ** A concrete route test vector, pinned by [vm_compute]

    Message "WEAREDISCOVEREDFLEEATONC" (24 letters) into a [W = 4]-column grid, read by columns:
    the index list is [[0;4;8;12;16;20; 1;5;9;13;17;21; 2;6;10;14;18;22; 3;7;11;15;19;23]].
    Cross-checked in ciphering/cas/17_railfence.gp. *)

Theorem route_col4_indices_value :
  route_col_indices 4 24
  = [0;4;8;12;16;20; 1;5;9;13;17;21; 2;6;10;14;18;22; 3;7;11;15;19;23].
Proof. vm_compute. reflexivity. Qed.

(* WEAREDISCOVEREDFLEEATONC as residues A=0..Z=25 *)
Definition msg_ROUTE : list Z :=
  [22;4;0;17;4;3;8;18;2;14;21;4;17;4;3;5;11;4;4;0;19;14;13;2]%Z.

Theorem route_col4_test_vector_roundtrip :
  route_col_dec 4 24 (route_col_enc 4 24 msg_ROUTE) = msg_ROUTE.
Proof. vm_compute. reflexivity. Qed.

Theorem route_col4_key_is_perm : is_perm (route_col_indices 4 24) 24.
Proof. apply route_col_key_perm. lia. Qed.
