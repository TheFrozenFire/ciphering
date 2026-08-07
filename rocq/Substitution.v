From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.
Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Substitution: the simple / keyed monoalphabetic cipher as Sym(26) on the ALPHABET

    A *simple substitution* applies one fixed bijection [sigma] of the 26-letter alphabet to
    every symbol: [c_i = sigma(p_i)], and decrypts with [sigma^{-1}].  This is the whole symmetric
    group [Sym(26)] — 26! keys — the most general monoalphabetic cipher.  Where a transposition
    (Columnar.v) is an element of [Sym(n)] acting on POSITIONS (letters opaque, positions move),
    a substitution is an element of [Sym(26)] acting on the ALPHABET (positions fixed, each letter's
    VALUE is remapped).  The two are orthogonal faces of the same permutation algebra.

    KEY MODELING CHOICE.  We represent [sigma] as a length-26 index list that is a permutation of
    [{0,..,25}] — i.e. [is_perm sigma 26] from [RocqProofs.PermutationCipher].  Encryption replaces a
    letter [x] (a residue 0..25) by [nth (Z.to_nat x) sigma 0].  Note the ROLE REVERSAL versus
    [apply_perm]: there the index list is walked position-by-position and each entry is used to
    GATHER from the message; here the index list is the alphabet map and each MESSAGE VALUE is used
    to index INTO it.  So [apply_perm]'s position-gather shape does not fit directly — the natural
    model is [map (fun x => nth (Z.to_nat x) sigma 0) msg], a per-symbol table lookup.  The inverse
    alphabet is [inv_index sigma 26], reused verbatim from the transposition layer, and the crux is a
    single per-symbol fact: [nth (nth x sigma) sigma^{-1} = x] on the alphabet ([sigma^{-1} o sigma =
    id]).  That fact IS [is_inverse_index sigma (inv_index sigma 26) 26] read at the symbol level;
    the whole message-level round-trip is its pointwise lift over [map].

    Cross-confirmed numerically by ciphering/cas/09_substitution.gp. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25 (as in Vigenere/Columnar). *)
Definition m26 : Z := 26.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** The alphabet-permutation-on-symbols layer

    [subst_symbol sigma x] applies the alphabet map [sigma] to one letter [x]: it reads [sigma] at
    index [x].  This is the substitution counterpart of [mshift] (which was the shift layer's single
    symbol map).  Everything below is a pointwise lift of this one function over a message. *)

Definition subst_symbol (sigma : list nat) (x : Z) : Z :=
  Z.of_nat (nth (Z.to_nat x) sigma 0%nat).

Definition subst_enc (sigma : list nat) (msg : list Z) : list Z :=
  List.map (subst_symbol sigma) msg.

Definition subst_dec (sigma : list nat) (ct : list Z) : list Z :=
  List.map (subst_symbol (inv_index sigma 26)) ct.

(** ** The per-symbol inverse fact: [sigma^{-1} o sigma = id] on the alphabet.

    This is the substitution analogue of [mshift_correct] — the single-symbol round-trip.  It is a
    thin Z-level wrapper over [PermutationCipher]'s [is_inverse_index]: gathering a value out of
    [sigma] and then back out of [inv_index sigma 26] returns the original letter.  Note the index
    lists are used here as an ALPHABET map, not as a position gather, but the underlying inverse
    equation is exactly the one the transposition layer already established. *)
Lemma subst_symbol_inverse :
  forall sigma x,
    is_perm sigma 26 ->
    letter x ->
    subst_symbol (inv_index sigma 26) (subst_symbol sigma x) = x.
Proof.
  intros sigma x Hperm Hx.
  unfold subst_symbol.
  (* [x] is a residue < 26, so [Z.to_nat x] is a valid alphabet index. *)
  assert (Hxn : (Z.to_nat x < 26)%nat).
  { unfold letter, in_range, m26 in Hx. lia. }
  assert (Hlen : length sigma = 26%nat) by (destruct Hperm as (H & _ & _); exact H).
  assert (Hnd : NoDup sigma) by (destruct Hperm as (_ & H & _); exact H).
  (* The forward lookup [nth (Z.to_nat x) sigma 0] lands back in [0..25]. *)
  assert (Hfwd : (nth (Z.to_nat x) sigma 0%nat < 26)%nat).
  { pose proof (is_perm_indices_ok sigma 26 Hperm) as [_ Hb].
    apply Hb. exact Hxn. }
  rewrite Nat2Z.id.
  (* The crux is the [sigma^{-1} o sigma = id] composition:
     [nth (nth (Z.to_nat x) sigma 0) inv 0 = Z.to_nat x].  [inv_index_nth] rewrites the outer
     [nth ... inv] to a [find_first]; [find_first] returns the FIRST index of the looked-up value,
     which by [NoDup]-injectivity of [nth] is the original index [Z.to_nat x]. *)
  set (v := nth (Z.to_nat x) sigma 0%nat) in *.
  assert (Hin_v : In v sigma) by (apply nth_In; rewrite Hlen; exact Hxn).
  assert (Hcompose :
    nth v (inv_index sigma 26) 0%nat = Z.to_nat x).
  { rewrite inv_index_nth by exact Hfwd.
    (* [find_first v sigma] is an index whose value is [v]; by NoDup it is [Z.to_nat x]. *)
    assert (Hff_val : nth (find_first v sigma) sigma 0%nat = v)
      by (apply find_first_correct; exact Hin_v).
    assert (Hff_bound : (find_first v sigma < 26)%nat)
      by (rewrite <- Hlen; apply find_first_bound; exact Hin_v).
    apply (proj1 (NoDup_nth sigma 0%nat) Hnd).
    - rewrite Hlen. exact Hff_bound.
    - rewrite Hlen. exact Hxn.
    - rewrite Hff_val. reflexivity. }
  rewrite Hcompose.
  apply Z2Nat.id.
  unfold letter, in_range, m26 in Hx. lia.
Qed.

(** ** Message-level round-trip: decrypt inverts encrypt.

    A one-line pointwise lift of [subst_symbol_inverse] over [map] (via [map_map] and
    [map_ext_in]), for any alphabet permutation and any in-range message. *)
Theorem subst_roundtrip :
  forall sigma msg,
    is_perm sigma 26 ->
    text msg ->
    subst_dec sigma (subst_enc sigma msg) = msg.
Proof.
  intros sigma msg Hperm Htext.
  unfold subst_dec, subst_enc.
  rewrite List.map_map.
  rewrite <- (List.map_id msg) at 2.
  apply List.map_ext_in.
  intros x Hin.
  apply subst_symbol_inverse; [ exact Hperm |].
  unfold text in Htext. rewrite Forall_forall in Htext. apply Htext. exact Hin.
Qed.

(** ** Encryption is injective on in-range messages.

    Two in-range plaintexts with equal ciphertexts are equal — the concrete face of
    [CipherTheory.cipher_enc_injective], here proven directly from the round-trip. *)
Theorem subst_enc_injective :
  forall sigma msg1 msg2,
    is_perm sigma 26 ->
    text msg1 -> text msg2 ->
    subst_enc sigma msg1 = subst_enc sigma msg2 ->
    msg1 = msg2.
Proof.
  intros sigma msg1 msg2 Hperm Ht1 Ht2 Henc.
  rewrite <- (subst_roundtrip sigma msg1 Hperm Ht1).
  rewrite <- (subst_roundtrip sigma msg2 Hperm Ht2).
  unfold subst_dec. rewrite Henc. reflexivity.
Qed.

(** ** Substitution preserves the multiset of the ALPHABET (not of the message).

    [subst_enc] is a bijection on the 26 letters applied pointwise, so the tabulated cipher alphabet
    [map sigma [0..25]] is itself a permutation of [0..25].  Unlike a transposition (which preserves
    the MESSAGE multiset), a substitution preserves the ALPHABET multiset — which is exactly why
    frequency analysis breaks it: letter frequencies are relabelled, not destroyed. *)
Theorem subst_alphabet_is_permutation :
  forall sigma,
    is_perm sigma 26 ->
    Permutation.Permutation sigma (seq 0 26).
Proof.
  intros sigma Hperm.
  destruct Hperm as (Hlen & Hnd & Hcov).
  apply Permutation.NoDup_Permutation_bis; [ exact Hnd | | ].
  - rewrite length_seq, Hlen. apply Nat.le_refl.
  - intros x Hx.
    pose proof (is_perm_indices_ok sigma 26 (conj Hlen (conj Hnd Hcov))) as [_ Hb].
    apply In_nth with (d := 0%nat) in Hx. destruct Hx as [k [Hk Hnthk]].
    rewrite Hlen in Hk. specialize (Hb k Hk). rewrite Hnthk in Hb.
    apply in_seq. lia.
Qed.

(** ** A keyed-alphabet constructor: keyword -> length-26 permutation.

    The classic keyed alphabet: write the keyword first with duplicate letters removed, then append
    the remaining letters of the alphabet in order.  We build it as an index list over [0..25].

    [dedup_app] appends [ys] to [acc]-order, keeping only letters not already present; running it as
    [keyword ++ (0..25)] and deduplicating yields the keyed alphabet.  [Nat.eqb]-based membership
    keeps it computable so [vm_compute] can pin a concrete example. *)

Fixpoint mem_nat (x : nat) (l : list nat) : bool :=
  match l with
  | []      => false
  | y :: ys => if Nat.eqb y x then true else mem_nat x ys
  end.

(** Append the elements of [src] onto [acc] (order preserved) skipping any already in [acc].
    [acc] is built in REVERSE for a tail-recursive scan; we reverse once at the end. *)
Fixpoint keyed_scan (acc : list nat) (src : list nat) : list nat :=
  match src with
  | []      => acc
  | y :: ys => if mem_nat y acc then keyed_scan acc ys else keyed_scan (acc ++ [y]) ys
  end.

(** The keyed alphabet from a keyword given as a list of residues [0..25]. *)
Definition keyed_alphabet (keyword : list nat) : list nat :=
  keyed_scan [] (keyword ++ seq 0 26).

(** *** A concrete keyed alphabet, proven to be a permutation of the 26 letters.

    Keyword KEYWORD = [10;4;24;22;14;17;3] (K,E,Y,W,O,R,D).  Deduplicated it stays 7 letters, then
    the remaining 19 letters of the alphabet follow in order. *)
Definition kw_KEYWORD : list nat := [10; 4; 24; 22; 14; 17; 3]%nat.

Definition alpha_KEYWORD : list nat := keyed_alphabet kw_KEYWORD.

(** The tabulated keyed alphabet, pinned by computation (K E Y W O R D then the rest). *)
Theorem alpha_KEYWORD_value :
  alpha_KEYWORD =
    [10; 4; 24; 22; 14; 17; 3;
     0; 1; 2; 5; 6; 7; 8; 9; 11; 12; 13; 15; 16; 18; 19; 20; 21; 23; 25]%nat.
Proof. vm_compute. reflexivity. Qed.

(** It is a genuine element of Sym(26): length 26, no duplicates, covers every letter. *)
Theorem alpha_KEYWORD_is_perm : is_perm alpha_KEYWORD 26.
Proof.
  unfold is_perm. split; [| split].
  - vm_compute. reflexivity.
  - rewrite alpha_KEYWORD_value.
    repeat (apply NoDup_cons; [ simpl; intro Hc; repeat (destruct Hc as [Hc | Hc]; [ discriminate |]); exact Hc |]).
    apply NoDup_nil.
  - intros j Hj. rewrite alpha_KEYWORD_value.
    do 26 (destruct j as [| j]; [ simpl; tauto |]). lia.
Qed.

(** ** A keyed-alphabet test vector, pinned by [vm_compute].

    Enciphering the word HELLO = [7;4;11;11;14] under the KEYWORD alphabet.  Reading the tabulated
    cipher alphabet at each plaintext residue: H(7)->0, E(4)->14, L(11)->6, L(11)->6, O(14)->9, i.e.
    [0;14;6;6;9] = "AOGGJ".  Round-trip returns HELLO. *)
Definition msg_HELLO : list Z := [7; 4; 11; 11; 14].
Definition ct_AOGGJ  : list Z := [0; 14; 6; 6; 9].

Theorem subst_test_vector :
  subst_enc alpha_KEYWORD msg_HELLO = ct_AOGGJ.
Proof. vm_compute. reflexivity. Qed.

Theorem subst_test_vector_roundtrip :
  subst_dec alpha_KEYWORD ct_AOGGJ = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.
