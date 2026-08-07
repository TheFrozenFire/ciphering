From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Columnar transposition: a cipher of the pure-permutation (Sym(n)) class

    Every cipher in [CipherTheory]/[Vigenere.v]/[Beaufort.v] is a *substitution*: it changes the
    letters while leaving their positions fixed.  Columnar transposition is the orthogonal move —
    it leaves every letter UNCHANGED and only permutes their POSITIONS.  Concretely, encryption is
    [ct[j] = pt[sigma(j)]] for a bijection [sigma] on [{0,..,n-1}] determined by the key: no
    alphabet, no modulus, no residue arithmetic.  The reusable [Sym(n)]-on-positions algebra
    (gather-by-index-list, the inverse index list, [perm_index_roundtrip],
    [apply_perm_is_permutation]) lives in [RocqProofs.PermutationCipher]; this file supplies only
    the columnar-specific key-driven index list and instantiates the cipher over [list Z].

    What columnar transposition *is*, precisely:

    - Fix a width [W] and a *key* that is a permutation of the columns [{0,..,W-1}] giving the
      column read-out order.  Take a message of length [n = rows * W] (COMPLETE columnar).
    - Write it into [rows] rows of width [W] (row-major).  Read the columns in [key] order, each
      top to bottom.  The letter emitted at output position [t*rows + r] is the plaintext at
      [key[t] + r*W].

    Cross-confirmed numerically by ciphering/cas/07_columnar.gp.

    (Incomplete columnar — [W] not dividing [n] — is a straightforward extension: same
    "columns in key order, top to bottom" read-out, skipping the missing cells of short columns.
    The permutation/inverse machinery is unchanged; only the index-list constructor grows a length
    test.  We stay complete here for a clean, total bijection.) *)

(** ** The concrete key-driven index list

    [columnar_indices key W rows] is the read-out order: for each column [t] in key order
    ([t] over [0..W-1], the physical column being [nth t key]), emit that column top to bottom
    ([r] over [0..rows-1]).  The letter at output position [t*rows + r] is the plaintext at
    [nth t key + r*W].  This one list *is* the columnar permutation. *)
Definition columnar_indices (key : list nat) (W rows : nat) : list nat :=
  flat_map (fun t => List.map (fun r => nth t key 0 + r * W) (seq 0 rows)) (seq 0 W).

Lemma columnar_indices_length :
  forall key W rows, length (columnar_indices key W rows) = W * rows.
Proof.
  intros key W rows. unfold columnar_indices.
  rewrite flat_map_concat_map.
  rewrite length_concat.
  rewrite map_map.
  erewrite map_ext with (g := fun _ => rows).
  2:{ intro t. rewrite List.length_map, List.length_seq. reflexivity. }
  clear. induction W as [| W' IH]; simpl.
  - reflexivity.
  - rewrite <- seq_shift, map_map. simpl.
    replace (List.map (fun _ : nat => rows) (seq 1 W'))
       with (List.map (fun _ : nat => rows) (seq 0 W')).
    2:{ rewrite <- seq_shift, map_map. reflexivity. }
    rewrite IH. lia.
Qed.

(** Coverage: every position [j < W*rows] is produced.  Decode [j] as column [j mod W] (which
    [key] hits, being a permutation of the columns) and row [j / W]. *)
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
  - apply NoDup_incl_NoDup with (l := seq 0 (W * rows)).
    + apply seq_NoDup.
    + rewrite columnar_indices_length, length_seq. reflexivity.
    + intros k Hk. apply in_seq in Hk.
      apply columnar_indices_covers; [ exact Hperm | lia ].
  - intros j Hj. apply columnar_indices_covers; [ exact Hperm | exact Hj ].
Qed.

(** ** The cipher, over opaque letters ([list Z])

    Encryption gathers the plaintext through the columnar read-out order; decryption gathers the
    ciphertext through the inverse index list.  Nothing inspects a letter's *value* — only
    positions move.  We instantiate over [Z] (A=0..Z=25 as in Vigenere), but the definitions never
    look at a letter, so any element type would do. *)

Definition columnar_enc (key : list nat) (W rows : nat) (msg : list Z) : list Z :=
  apply_perm 0%Z (columnar_indices key W rows) msg.

Definition columnar_dec (key : list nat) (W rows : nat) (ct : list Z) : list Z :=
  apply_perm 0%Z (inv_index (columnar_indices key W rows) (W * rows)) ct.

(** ** Correctness: decrypt inverts encrypt, for any valid key and full grid.

    Immediate from the cipher-agnostic [perm_index_roundtrip]: the columnar read-out is a
    permutation ([columnar_key_perm]), and gathering by a permutation then its inverse is the
    identity. *)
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

    Encryption is a permutation of the plaintext list, so ciphertext and plaintext are equal as
    multisets — the defining feature of the transposition class, and what a frequency count is
    blind to.  A one-line instance of the reusable [apply_perm_is_permutation]. *)
Theorem columnar_is_permutation :
  forall key W rows msg,
    is_perm key W ->
    length msg = W * rows ->
    Permutation (columnar_enc key W rows msg) msg.
Proof.
  intros key W rows msg Hkey Hlen.
  unfold columnar_enc.
  apply (apply_perm_is_permutation 0%Z (columnar_indices key W rows) msg (W * rows)).
  - exact Hlen.
  - apply columnar_key_perm. exact Hkey.
Qed.

(** ** A concrete test vector, pinned by [vm_compute]

    Keyword ZEBRAS gives the physical-column read order [key = [4;2;1;3;5;0]].  Width [W = 6], and
    the 24-letter message WEAREDISCOVEREDFLEEATONC (rows = 4) enciphers to EVLNACDTESEAROFODEECWIRE
    — the textbook complete-columnar example, cross-checked in ciphering/cas/07_columnar.gp. *)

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
    do 6 (destruct j as [| j]; [ simpl; tauto |]). lia.
Qed.
