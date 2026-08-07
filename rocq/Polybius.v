From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Polybius / Checkerboard + Nihilist substitution: the fractionation-to-additive BRIDGE

    This file formalizes two coupled objects of cipher class 4:

    - The **Polybius square** (a.k.a. checkerboard): a bijection between the 25 letters of a
      5x5 square and the two-digit "coordinate numbers" [{11,..,55}].  A letter with residue
      value [v] in [0..24] sits at row [r = v / 5] and column [c = v mod 5] (both in [0..4]),
      and is written as the decimal number [10*(r+1) + (c+1) = 10*r + c + 11].  This is a clean
      INJECTION of the alphabet into the integers, exactly like Bifid's split_letter / join_coords
      but PACKED into a single base-10 number instead of a coordinate pair.

    - **Nihilist substitution**: encode each plaintext letter to its Polybius number, encode a
      repeating keyword to Polybius numbers too, and ADD them positionally (like Vigenere, but on
      the two-digit numbers, as an INTEGER add — no carry reduction, no mod):
          [c_i = polybius(p_i) + polybius(key[i mod L])].
      Decryption subtracts the key's Polybius number and decodes.

    WHY THIS IS THE BRIDGE.  Nihilist is the first cipher here that *composes* a FRACTIONATION
    layer (the Polybius coordinate code, shared in spirit with Bifid and Fractionated Morse) with
    an ADDITIVE TRANSLATION layer (the Vigenere-style keyed shift, [CipherTheory.AbelianTranslation]
    over [(Z, +)]).  The coordinate code turns letters into a subset of the integers on which
    ordinary integer addition is a group operation; the key then translates by an element of that
    same group.  Correctness therefore splits cleanly into two independent inverses — decode inverts
    encode (the square is a bijection), and subtract-key inverts add-key (the group is [(Z, +)]) —
    and Nihilist's roundtrip is exactly their composition.

    Cross-confirmed numerically by ciphering/cas/20_polybius.gp. *)

(** ** The 5x5 Polybius square as a number code *)

(** Letters are residues [0..24]; [letter v] says [v] is a valid square entry. *)
Definition letter (v : Z) : Prop := 0 <= v < 25.
Definition text (msg : list Z) : Prop := Forall letter msg.

(** The two coordinates of a letter (row, col in [0..4]) and the packed Polybius number
    (row+1)(col+1) written in decimal, i.e. a value in [{11,..,55}]. *)
Definition prow (v : Z) : Z := v / 5.
Definition pcol (v : Z) : Z := v mod 5.
Definition polybius (v : Z) : Z := 10 * prow v + pcol v + 11.

(** Decode a Polybius number back to a letter value: strip the [+11] offset, split the tens and
    units digits (each a coordinate), and recombine [5*row + col]. *)
Definition unpolybius (num : Z) : Z :=
  let d := num - 11 in
  5 * (d / 10) + (d mod 10).

(** *** The square is a bijection on valid letters *)

(** Decode inverts encode on any valid letter — the Polybius square is injective/invertible. *)
Theorem polybius_roundtrip : forall v, letter v -> unpolybius (polybius v) = v.
Proof.
  intros v Hv. unfold letter in Hv. unfold unpolybius, polybius, prow, pcol.
  (* row = v/5 in [0..4], col = v mod 5 in [0..4], so 10*row + col in [0..54];
     adding 11 then subtracting 11 recovers 10*row + col, whose tens digit is row, units col. *)
  assert (Hr : 0 <= v / 5 < 5).
  { split. apply Z.div_pos; [ lia | lia ]. apply Z.div_lt_upper_bound; lia. }
  assert (Hc : 0 <= v mod 5 < 5) by (apply Z.mod_pos_bound; lia).
  replace (10 * (v / 5) + v mod 5 + 11 - 11) with ((v / 5) * 10 + v mod 5) by ring.
  (* tens digit: ((v/5)*10 + col)/10 = row since 0 <= col < 10 *)
  rewrite (Z.div_add_l (v / 5) 10 (v mod 5)) by lia.
  rewrite (Z.div_small (v mod 5) 10) by lia.
  (* units digit: ((v/5)*10 + col) mod 10 = col *)
  replace ((v / 5) * 10 + v mod 5) with (v mod 5 + (v / 5) * 10) by ring.
  rewrite Z_mod_plus_full.
  rewrite (Z.mod_small (v mod 5) 10) by lia.
  (* recombine: 5*(v/5) + (v mod 5 + 0) = v *)
  rewrite Z.add_0_r.
  rewrite <- (Z.div_mod v 5) by lia. reflexivity.
Qed.

(** The Polybius number of any valid letter lies in [{11,..,55}]. *)
Lemma polybius_range : forall v, letter v -> 11 <= polybius v <= 55.
Proof.
  intros v Hv. unfold letter in Hv. unfold polybius, prow, pcol.
  assert (Hr : 0 <= v / 5 < 5).
  { split. apply Z.div_pos; [ lia | lia ]. apply Z.div_lt_upper_bound; lia. }
  assert (Hc : 0 <= v mod 5 < 5) by (apply Z.mod_pos_bound; lia).
  lia.
Qed.

(** Encode is injective (a corollary of the roundtrip). *)
Corollary polybius_injective :
  forall v1 v2, letter v1 -> letter v2 -> polybius v1 = polybius v2 -> v1 = v2.
Proof.
  intros v1 v2 H1 H2 Heq.
  rewrite <- (polybius_roundtrip v1 H1), <- (polybius_roundtrip v2 H2), Heq. reflexivity.
Qed.

(** ** Nihilist substitution: Polybius code + additive key over [(Z, +)]

    The keyed shift at a single position is exactly [CipherTheory]'s abelian translation over the
    integers: encrypt adds the key's Polybius number, decrypt subtracts it. *)

(** The Nihilist key schedule: position [i] uses key letter [key[i mod L]], encoded to Polybius. *)
Definition nih_sched (key : list Z) : nat -> Z :=
  fun i => polybius (nth (i mod length key) key 0).

(** Encrypt one symbol: encode the plaintext letter, add the key's Polybius number (integer add). *)
Definition nih_enc_sym (kpoly v : Z) : Z := polybius v + kpoly.

(** Decrypt one symbol: subtract the key's Polybius number, then decode back to a letter. *)
Definition nih_dec_sym (kpoly c : Z) : Z := unpolybius (c - kpoly).

(** The one-symbol roundtrip: subtracting the key exposes [polybius v], which decodes to [v]. *)
Theorem nih_sym_roundtrip :
  forall kpoly v, letter v -> nih_dec_sym kpoly (nih_enc_sym kpoly v) = v.
Proof.
  intros kpoly v Hv. unfold nih_dec_sym, nih_enc_sym.
  replace (polybius v + kpoly - kpoly) with (polybius v) by ring.
  apply polybius_roundtrip. exact Hv.
Qed.

(** The list cipher: index-aware maps over the message, driven by the periodic key schedule. *)
Definition nih_enc (key msg : list Z) : list Z :=
  mapi (fun i v => nih_enc_sym (nih_sched key i) v) msg.
Definition nih_dec (key ct : list Z) : list Z :=
  mapi (fun i c => nih_dec_sym (nih_sched key i) c) ct.

(** Length preservation (a cipher never adds or drops symbols). *)
Lemma nih_enc_length : forall key msg, length (nih_enc key msg) = length msg.
Proof. intros key msg. apply mapi_length. Qed.
Lemma nih_dec_length : forall key ct, length (nih_dec key ct) = length ct.
Proof. intros key ct. apply mapi_length. Qed.

(** ** Correctness: decryption inverts encryption given the key

    Straight from the reusable [mapi_from_pointwise_inverse] engine: the per-position decrypt
    ([subtract key, decode]) is a pointwise inverse of the per-position encrypt ([encode, add key])
    on every valid letter, so gathering with one after the other is the identity. *)
Theorem nihilist_roundtrip :
  forall key msg, text msg -> nih_dec key (nih_enc key msg) = msg.
Proof.
  intros key msg Htext. unfold nih_dec, nih_enc, mapi.
  apply (mapi_from_pointwise_inverse letter
           (fun i v => nih_enc_sym (nih_sched key i) v)
           (fun i c => nih_dec_sym (nih_sched key i) c)).
  - intros j v Hv. apply nih_sym_roundtrip. exact Hv.
  - exact Htext.
Qed.

(** ** Concrete test vector, pinned by [vm_compute]

    Canonical square (I/J merged not needed here — we use the clean 25-letter identity square)
        A B C D E / F G H I K / L M N O P / Q R S T U / V W X Y Z
    so letter value [v] sits at [(v/5, v mod 5)] and encodes to [10*(v/5) + (v mod 5) + 11].

    Plaintext "HELLO" = [7;4;10;10;13]:
        H=7  -> row 1 col 2 -> 23
        E=4  -> row 0 col 4 -> 15
        L=10 -> row 2 col 0 -> 31
        L=10 -> row 2 col 0 -> 31
        O=13 -> row 2 col 3 -> 34
    Key "KEY" = [K=9; E=4; Y=23], repeating, Polybius numbers:
        K=9  -> row 1 col 4 -> 25
        E=4  -> row 0 col 4 -> 15
        Y=23 -> row 4 col 3 -> 54
    Positional integer sums (key repeats K,E,Y,K,E over the 5 letters):
        23+25=48, 15+15=30, 31+54=85, 31+25=56, 34+15=49.  *)
Definition msg_HELLO : list Z := [7; 4; 10; 10; 13].
Definition key_KEY   : list Z := [9; 4; 23].
Definition ct_HELLO  : list Z := [48; 30; 85; 56; 49].

Theorem nih_test_vector : nih_enc key_KEY msg_HELLO = ct_HELLO.
Proof. vm_compute. reflexivity. Qed.

Theorem nih_test_vector_roundtrip : nih_dec key_KEY ct_HELLO = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** The Polybius numbers of "HELLO", pinned so the fractionation layer is checkable on its own. *)
Theorem polybius_HELLO : List.map polybius msg_HELLO = [23; 15; 31; 31; 34].
Proof. vm_compute. reflexivity. Qed.

(** The message is well-formed (all letters in range), so the general theorems apply to it. *)
Theorem msg_HELLO_text : text msg_HELLO.
Proof. unfold text, msg_HELLO. repeat constructor; lia. Qed.
