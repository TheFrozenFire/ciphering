From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope nat_scope.

(** * Columnar transposition: a cipher of the pure-permutation (Sym(n)) class

    Every cipher in [CipherTheory]/[Vigenere.v]/[Beaufort.v] is a *substitution*: it
    changes the letters while leaving their positions fixed.  Columnar transposition is the
    orthogonal move.  It leaves every letter UNCHANGED and only permutes their POSITIONS.
    Concretely, encryption is [ct[j] = pt[sigma(j)]] for a bijection [sigma] on
    [{0,..,n-1}] determined by the key.  There is no alphabet, no modulus, no residue
    arithmetic — the letters are opaque and could be [Z], [nat], or any type.  So the
    entire [CipherTheory] shift API (mshift/senc/schedules) does NOT apply here, and that is
    the key structural finding: transposition and substitution are different animals living
    in different halves of the symmetric-cipher world.

    What columnar transposition *is*, precisely:

    - Fix a width [W] and a *key* [key] that is a permutation of the columns [{0,..,W-1}]
      giving the order in which columns are read out.  Take a message whose length [n] is a
      multiple of [W], say [n = rows * W] (COMPLETE columnar — every column is full).
    - Write the message into [rows] rows of width [W] (row-major: position [(r,c)] holds
      [pt[r*W + c]]).  Read the columns in [key] order, each top to bottom.  The letter
      emitted at output position [t*rows + r] is the plaintext at [key[t] + r*W].

    Everything below is built on one reusable idea — GATHER a list through an index list —
    and one reusable theorem ([apply_perm_inverse]): gathering by a permutation, then
    gathering by its inverse index list, is the identity.  The columnar cipher is just this
    abstract fact with the concrete columnar index list plugged in.

    Cross-confirmed numerically by ciphering/cas/07_columnar.gp.

    (Incomplete columnar — where [W] does not divide [n], so the last few columns are one
    row shorter — is a straightforward extension: the read-out index list is the same
    "columns in key order, top to bottom" but skips the missing cells of the short columns.
    The permutation/inverse machinery below is unchanged; only the index-list *constructor*
    grows a length test.  We stay complete here for a clean, total bijection.) *)

(** ** Layer A (cipher-agnostic): applying a permutation to a list by an index list

    [apply_perm idx l] gathers [l] through [idx]: the output at position [j] is [l] at
    index [idx j].  When [idx] is a permutation of [{0,..,length l - 1}] this is exactly an
    element of the symmetric group Sym(n) acting on the list.  Letters have an arbitrary
    type [A]; nothing about an alphabet is assumed. *)

Section ApplyPerm.
  Context {A : Type}.
  Variable d : A.   (** default; never consulted on in-range indices *)

  Definition apply_perm (idx : list nat) (l : list A) : list A :=
    List.map (fun i => nth i l d) idx.

  Lemma apply_perm_length : forall idx l, length (apply_perm idx l) = length idx.
  Proof. intros idx l. unfold apply_perm. apply List.length_map. Qed.

  (** The read-out at output position [j] is the input at [nth j idx]. *)
  Lemma apply_perm_nth :
    forall idx l j,
      j < length idx ->
      nth j (apply_perm idx l) d = nth (nth j idx 0) l d.
  Proof.
    intros idx l j Hj. unfold apply_perm.
    rewrite (nth_indep (List.map (fun i => nth i l d) idx) d (nth 0 l d))
      by (rewrite List.length_map; exact Hj).
    exact (List.map_nth (fun i => nth i l d) idx 0 j).
  Qed.

End ApplyPerm.

(** A list [idx] is a *permutation index* of [n] when it has length [n] and every entry is a
    valid position [< n].  (Together with the inverse witness below this pins it to a genuine
    element of Sym(n); we keep the two pieces the roundtrip actually consumes.) *)
Definition indices_ok (idx : list nat) (n : nat) : Prop :=
  length idx = n /\ (forall j, j < n -> nth j idx 0 < n).

(** [is_inverse_index p inv n] says [inv] undoes [p] as index lists on [{0,..,n-1}]:
    reading [p] at [inv j] gives back [j].  That single equation — [p] composed with [inv]
    is the identity on positions — is the whole engine of round-trip correctness. *)
Definition is_inverse_index (p inv : list nat) (n : nat) : Prop :=
  forall j, j < n -> nth (nth j inv 0) p 0 = j.

(** ** The heart: gather by [p], then gather by its inverse [inv], is the identity.

    [apply_perm inv (apply_perm p l) = l] — the permutation-then-inverse-permutation law,
    proven cipher-agnostically for lists of any type.  Every transposition cipher's
    correctness is a corollary of this one lemma. *)
Section PermInverse.
  Context {A : Type}.
  Variable d : A.

  Lemma apply_perm_inverse :
    forall (p inv : list nat) (l : list A) (n : nat),
      length l = n ->
      indices_ok p n ->
      indices_ok inv n ->
      is_inverse_index p inv n ->
      apply_perm d inv (apply_perm d p l) = l.
  Proof.
    intros p inv l n Hl [Hpl _] [Hinvl Hinvr] Hinverse.
    (* Prove equal pointwise; both sides have length n. *)
    apply (nth_ext _ _ d d).
    - rewrite apply_perm_length, Hinvl. symmetry; exact Hl.
    - intros j Hj.
      rewrite apply_perm_length, Hinvl in Hj.
      rewrite apply_perm_nth by (rewrite Hinvl; exact Hj).
      (* The inner gather index [nth j inv] is in range, so unfold [apply_perm p l] there. *)
      assert (Hidx : nth j inv 0 < n) by (apply Hinvr; exact Hj).
      rewrite apply_perm_nth by (rewrite Hpl; exact Hidx).
      rewrite Hinverse by exact Hj.
      reflexivity.
  Qed.

End PermInverse.

(** ** Layer B (cipher-agnostic): constructing the inverse index list

    Given a permutation index list [p] we build its inverse [inv_index p n] by, for each
    target position [j], recording where [j] sits inside [p].  [find_first] is the position
    lookup; [inv_index] tabulates it over [{0,..,n-1}].  We then discharge [indices_ok] and
    [is_inverse_index] from a clean "[p] is a permutation of [{0,..,n-1}]" bundle: length,
    no duplicates, and full coverage.  This is the reusable Sym(n) inverse. *)

Fixpoint find_first (x : nat) (l : list nat) : nat :=
  match l with
  | []      => 0
  | y :: ys => if Nat.eqb y x then 0 else S (find_first x ys)
  end.

Lemma find_first_bound :
  forall x l, In x l -> find_first x l < length l.
Proof.
  intros x l. induction l as [| y ys IH]; intro Hin.
  - inversion Hin.
  - simpl. destruct (Nat.eqb y x) eqn:Hy.
    + lia.
    + apply Nat.eqb_neq in Hy. simpl in Hin.
      destruct Hin as [Heq | Hin']; [ subst; contradiction |].
      specialize (IH Hin'). lia.
Qed.

Lemma find_first_correct :
  forall x l, In x l -> nth (find_first x l) l 0 = x.
Proof.
  intros x l. induction l as [| y ys IH]; intro Hin.
  - inversion Hin.
  - simpl. destruct (Nat.eqb y x) eqn:Hy.
    + apply Nat.eqb_eq in Hy. exact Hy.
    + apply Nat.eqb_neq in Hy. simpl in Hin.
      destruct Hin as [Heq | Hin']; [ subst; contradiction |].
      apply IH. exact Hin'.
Qed.

Definition inv_index (p : list nat) (n : nat) : list nat :=
  List.map (fun j => find_first j p) (seq 0 n).

Lemma inv_index_length : forall p n, length (inv_index p n) = n.
Proof.
  intros p n. unfold inv_index. rewrite List.length_map, List.length_seq. reflexivity.
Qed.

Lemma inv_index_nth :
  forall p n j, j < n -> nth j (inv_index p n) 0 = find_first j p.
Proof.
  intros p n j Hj. unfold inv_index.
  rewrite (nth_indep (List.map (fun k => find_first k p) (seq 0 n)) 0
                     ((fun k => find_first k p) 0))
    by (rewrite List.length_map, List.length_seq; exact Hj).
  rewrite (List.map_nth (fun k => find_first k p) (seq 0 n) 0 j).
  rewrite seq_nth by exact Hj. reflexivity.
Qed.

(** The reusable permutation bundle: [p] realizes an element of Sym(n). *)
Definition is_perm (p : list nat) (n : nat) : Prop :=
  length p = n /\ NoDup p /\ (forall j, j < n -> In j p).

Lemma is_perm_indices_ok :
  forall p n, is_perm p n -> indices_ok p n.
Proof.
  intros p n (Hlen & _ & Hcov). split; [ exact Hlen |].
  intros j Hj.
  (* nth j p is one of p's entries; each entry is < n because entries are exactly {0..n-1} *)
  assert (Hin : In (nth j p 0) p) by (apply nth_In; rewrite Hlen; exact Hj).
  (* every member of p is < n: p has n distinct members all covered from {0..n-1} *)
  (* Use: members are exactly the covered set; but simplest is a counting argument.
     Instead: since (forall k<n, In k p) and length p = n and NoDup p, p is a permutation
     of seq 0 n, so every element is < n. *)
  assert (Hincl : incl (seq 0 n) p).
  { intros k Hk. apply Hcov. apply in_seq in Hk. lia. }
  assert (Hperm : forall x, In x p -> x < n).
  { (* p and seq 0 n have equal length n, NoDup p, and seq incl p => p incl seq => members<n *)
    apply NoDup_length_incl with (l' := p) in Hincl.
    - intros x Hxin.
      assert (Hin2 : In x (seq 0 n)) by (apply Hincl; exact Hxin).
      apply in_seq in Hin2. lia.
    - apply seq_NoDup.
    - rewrite length_seq, Hlen. reflexivity. }
  apply Hperm. exact Hin.
Qed.

Lemma inv_index_is_perm_inverse :
  forall p n, is_perm p n ->
    indices_ok (inv_index p n) n /\ is_inverse_index p (inv_index p n) n.
Proof.
  intros p n Hperm. destruct Hperm as (Hlen & Hnd & Hcov).
  split.
  - split; [ apply inv_index_length |].
    intros j Hj. rewrite inv_index_nth by exact Hj.
    rewrite <- Hlen. apply find_first_bound. apply Hcov. exact Hj.
  - intros j Hj. rewrite inv_index_nth by exact Hj.
    apply find_first_correct. apply Hcov. exact Hj.
Qed.

(** Master round-trip for any permutation index list: gathering by [p] then by its computed
    inverse restores the list.  This is the cipher-agnostic correctness of *every* keyed
    transposition; concrete columnar correctness below is one instance. *)
Theorem perm_index_roundtrip :
  forall {A : Type} (d : A) (p : list nat) (l : list A) (n : nat),
    length l = n -> is_perm p n ->
    apply_perm d (inv_index p n) (apply_perm d p l) = l.
Proof.
  intros A d p l n Hl Hperm.
  destruct (inv_index_is_perm_inverse p n Hperm) as [Hok Hinv].
  apply (apply_perm_inverse d p (inv_index p n) l n).
  - exact Hl.
  - apply is_perm_indices_ok. exact Hperm.
  - exact Hok.
  - exact Hinv.
Qed.

(** ** Layer C (the columnar cipher): the concrete key-driven index list

    [columnar_indices key W rows] is the read-out order: for each column [t] in key order
    ([t] ranges over [0..W-1], the key giving the physical column [nth t key]), emit that
    column top to bottom ([r] over [0..rows-1]).  The letter at output position [t*rows + r]
    is the plaintext at [nth t key + r*W].  This one list *is* the columnar permutation. *)
Definition columnar_indices (key : list nat) (W rows : nat) : list nat :=
  flat_map (fun t => List.map (fun r => nth t key 0 + r * W) (seq 0 rows)) (seq 0 W).

Lemma columnar_indices_length :
  forall key W rows, length (columnar_indices key W rows) = W * rows.
Proof.
  intros key W rows. unfold columnar_indices.
  rewrite flat_map_concat_map.
  rewrite length_concat.
  rewrite map_map.
  (* each inner map has length rows; there are W of them *)
  erewrite map_ext with (g := fun _ => rows).
  2:{ intro t. rewrite List.length_map, List.length_seq. reflexivity. }
  (* list_sum of a constant [rows] over seq 0 W = W * rows *)
  clear. induction W as [| W' IH]; simpl.
  - reflexivity.
  - rewrite <- seq_shift, map_map. simpl.
    (* seq 1 W' shifted; recompute *)
    replace (List.map (fun _ : nat => rows) (seq 1 W'))
       with (List.map (fun _ : nat => rows) (seq 0 W')).
    2:{ rewrite <- seq_shift, map_map. reflexivity. }
    rewrite IH. lia.
Qed.

(** Coverage: every position [j < W*rows] is produced.  Decode [j] as column [j mod W]
    (which [key] hits, being a permutation of the columns) and row [j / W]. *)
Lemma columnar_indices_covers :
  forall key W rows,
    is_perm key W ->
    forall j, j < W * rows -> In j (columnar_indices key W rows).
Proof.
  intros key W rows (Hkl & Hknd & Hkcov) j Hj.
  assert (HW : 0 < W) by (destruct W; [ simpl in Hj; lia | lia ]).
  set (c := j mod W). set (r := j / W).
  assert (Hc : c < W) by (apply Nat.mod_upper_bound; lia).
  assert (Hr : r < rows).
  { unfold r. apply Nat.Div0.div_lt_upper_bound. lia. }
  assert (Hin_c : In c key) by (apply Hkcov; exact Hc).
  set (t := find_first c key).
  assert (Ht : t < W) by (unfold t; rewrite <- Hkl; apply find_first_bound; exact Hin_c).
  assert (Hnth : nth t key 0 = c) by (unfold t; apply find_first_correct; exact Hin_c).
  assert (Hdecode : j = nth t key 0 + r * W).
  { rewrite Hnth. unfold c, r.
    assert (Hdm : j = W * (j / W) + j mod W) by (apply Nat.div_mod_eq).
    lia. }
  unfold columnar_indices. apply in_flat_map.
  exists t. split.
  - apply in_seq. lia.
  - apply in_map_iff. exists r. split.
    + symmetry. exact Hdecode.
    + apply in_seq. lia.
Qed.

(** Therefore the columnar read-out is a genuine permutation of the position set. *)
Theorem columnar_key_perm :
  forall key W rows,
    is_perm key W ->
    is_perm (columnar_indices key W rows) (W * rows).
Proof.
  intros key W rows Hperm.
  unfold is_perm. split; [| split].
  - apply columnar_indices_length.
  - (* NoDup from seq 0 n included in the list, equal length *)
    apply NoDup_incl_NoDup with (l := seq 0 (W * rows)).
    + apply seq_NoDup.
    + rewrite columnar_indices_length, length_seq. reflexivity.
    + intros k Hk. apply in_seq in Hk.
      apply columnar_indices_covers; [ exact Hperm | lia ].
  - intros j Hj. apply columnar_indices_covers; [ exact Hperm | exact Hj ].
Qed.

(** ** Layer D: the cipher, over opaque letters ([list Z])

    Encryption gathers the plaintext through the columnar read-out order; decryption gathers
    the ciphertext through the inverse index list.  Nothing touches the letters' *values* —
    only their positions move.  We instantiate over [Z] (letters A=0..Z=25 as in Vigenere),
    but the definitions and proofs never inspect a letter, so any element type would do.
    We stay in [nat_scope] (positions are the arithmetic that matters); letter values are
    [Z] literals, which need no scope. *)

Definition columnar_enc (key : list nat) (W rows : nat) (msg : list Z) : list Z :=
  apply_perm 0%Z (columnar_indices key W rows) msg.

Definition columnar_dec (key : list nat) (W rows : nat) (ct : list Z) : list Z :=
  apply_perm 0%Z (inv_index (columnar_indices key W rows) (W * rows)) ct.

(** ** Correctness: decrypt inverts encrypt, for any valid key and full grid.

    Immediate from the cipher-agnostic [perm_index_roundtrip]: the columnar read-out is a
    permutation ([columnar_key_perm]), and gathering by a permutation then its inverse is the
    identity.  This is the whole payload — [columnar_roundtrip] is [apply_perm_inverse] with
    the columnar permutation plugged in. *)
Theorem columnar_roundtrip :
  forall key W rows msg,
    is_perm key W ->
    length msg = W * rows ->
    columnar_dec key W rows (columnar_enc key W rows msg) = msg.
Proof.
  intros key W rows msg Hkey Hlen.
  unfold columnar_dec, columnar_enc.
  apply (perm_index_roundtrip 0%Z (columnar_indices key W rows) msg (W * rows)).
  - exact Hlen.
  - apply columnar_key_perm. exact Hkey.
Qed.

(** ** The multiset of letters is preserved (transposition moves, never substitutes).

    Encryption is a permutation of the plaintext list, so ciphertext and plaintext are equal
    as multisets — the defining feature of the transposition class, and what a frequency
    count is blind to.  Proven from [columnar_key_perm] plus the fact that gathering a list
    through a permutation of its position set yields a [Permutation] of it. *)
Theorem columnar_is_permutation :
  forall key W rows msg,
    is_perm key W ->
    length msg = W * rows ->
    Permutation (columnar_enc key W rows msg) msg.
Proof.
  intros key W rows msg Hkey Hlen.
  (* enc is a rearrangement; decryption recovers msg by another gather, and both are
     length-preserving.  We show enc(msg) is a permutation by exhibiting its inverse gather. *)
  apply Permutation_sym.
  (* msg = dec(enc msg); and enc msg is enc msg — use that gathering preserves membership.
     Concretely: msg and columnar_enc are related by the roundtrip, and a list equal to a
     gather of another via a bijective index list is a permutation of it. *)
  (* Simplest robust route: NoDup positions + coverage => the index list is a permutation of
     seq, hence apply_perm is a permutation of the original. *)
  assert (Hperm := columnar_key_perm key W rows Hkey).
  destruct Hperm as (Hidxlen & Hidxnd & Hidxcov).
  unfold columnar_enc, apply_perm.
  (* map (fun i => nth i msg 0) idx, where idx is a permutation of seq 0 n.  Then this map is
     a permutation of map (fun i => nth i msg 0) (seq 0 n) = msg. *)
  assert (Hpidx : Permutation (columnar_indices key W rows) (seq 0 (W * rows))).
  { apply NoDup_Permutation_bis; [ exact Hidxnd | | ].
    - rewrite length_seq, Hidxlen. apply Nat.le_refl.
    - intros x Hx.
      assert (Hxb : x < W * rows).
      { pose proof (is_perm_indices_ok (columnar_indices key W rows) (W * rows)
                     (conj Hidxlen (conj Hidxnd Hidxcov))) as [_ Hb].
        apply In_nth with (d := 0) in Hx. destruct Hx as [k [Hk Hnthk]].
        rewrite Hidxlen in Hk. specialize (Hb k Hk). rewrite Hnthk in Hb. exact Hb. }
      apply in_seq. lia. }
  rewrite (Permutation_map (fun i => nth i msg 0%Z) Hpidx).
  (* map (fun i => nth i msg 0) (seq 0 n) = msg *)
  replace (List.map (fun i => nth i msg 0%Z) (seq 0 (W * rows))) with msg.
  - apply Permutation_refl.
  - apply nth_ext with (d := 0%Z) (d' := 0%Z).
    + rewrite List.length_map, length_seq. exact Hlen.
    + intros k Hk.
      rewrite (nth_indep (List.map (fun i => nth i msg 0%Z) (seq 0 (W * rows))) 0%Z
                         ((fun i => nth i msg 0%Z) 0))
        by (rewrite List.length_map, length_seq; rewrite Hlen in Hk; exact Hk).
      rewrite (List.map_nth (fun i => nth i msg 0%Z) (seq 0 (W * rows)) 0 k).
      rewrite seq_nth by (rewrite Hlen in Hk; exact Hk). reflexivity.
Qed.

(** ** A concrete test vector, pinned by [vm_compute]

    Keyword ZEBRAS gives the physical-column read order [key = [4;2;1;3;5;0]] (columns sorted
    by keyword letter).  Width [W = 6], and the 24-letter message
    WEAREDISCOVEREDFLEEATONC (rows = 4) enciphers to EVLNACDTESEAROFODEECWIRE.  This is the
    textbook complete-columnar example, computed independently and cross-checked in
    ciphering/cas/07_columnar.gp. *)

Definition zebras_key : list nat := [4; 2; 1; 3; 5; 0].
(* WEAREDISCOVEREDFLEEATONC *)
Definition msg_WEARE : list Z :=
  [22;4;0;17;4;3;8;18;2;14;21;4;17;4;3;5;11;4;4;0;19;14;13;2]%Z.
(* EVLNACDTESEAROFODEECWIRE *)
Definition ct_EVLNA : list Z :=
  [4;21;11;13;0;2;3;19;4;18;4;0;17;14;5;14;3;4;4;2;22;8;17;4]%Z.

Theorem columnar_test_vector :
  columnar_enc zebras_key 6 4 msg_WEARE = ct_EVLNA.
Proof. vm_compute. reflexivity. Qed.

Theorem columnar_test_vector_roundtrip :
  columnar_dec zebras_key 6 4 ct_EVLNA = msg_WEARE.
Proof. vm_compute. reflexivity. Qed.

(** The key really is a permutation of the 6 columns (so the general theorems apply to it). *)
Theorem zebras_key_is_perm : is_perm zebras_key 6.
Proof.
  unfold is_perm, zebras_key. split; [ reflexivity | split ].
  - repeat constructor; simpl; intuition (try lia).
  - intros j Hj.
    (* j in {0..5}: check membership by case *)
    do 6 (destruct j as [| j]; [ simpl; tauto |]). lia.
Qed.
