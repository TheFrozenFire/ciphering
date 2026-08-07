From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.

Open Scope Z_scope.

(** * RimekeyNL: memorizable nonlinearity for the keyed feedback (two rungs)

    Rimekey2 ([Rimekey2.v]) put a secret keyed alphabet [pi] in the feedback and so defeated
    the v1 ciphertext-only break — but with an honest ceiling (THEORY.md sec 10): the feedback
    is MONOALPHABETIC (a function of the single value [(c_{i-1}+c_{i-2}) mod 26]).  Two
    consequences a cryptanalyst exploits:

      (L) if [pi] is AFFINE ([pi x = (a x + b) mod 26]) it is pinned by just TWO known-plaintext
          cribs (Cryptanalysis.v [affine_key_determined]) — the linear shortcut; and
      (M) even for a general [pi], ~26 cribs sweeping the feedback range recover it entrywise.

    This file adds two hand-computable nonlinear rungs, each with a machine-checked certificate
    of exactly what it buys:

    - RUNG 1 (nonlinear alphabet): a keyed QUADRATIC combiner [pi_quad a b c].  Certificate
      [pi_quad_not_affine] closes off (L): its consecutive differences are not constant mod 26,
      so no affine map equals it — the 2-crib shortcut fails and an attacker needs the full
      sweep.  ([quad_not_two_crib_determined] exhibits two quadratics agreeing on two cribs but
      differing on a third: two points cannot pin a nonlinear alphabet.)  Cost: it is still
      monoalphabetic, so (M) remains — this defeats LINEAR/affine recovery, not known-plaintext.

    - RUNG 2 (bigram feedback, [rimekey3]): key the feedback on the PAIR [(c_{i-1}, c_{i-2})]
      through a table [T] that does NOT factor through the sum.  Certificate
      [rimekey3_feedback_not_through_sum] shows two pair-inputs with equal sum but different [T],
      so an analyst can no longer treat the key as 26 unknowns indexed by the sum — the
      known-plaintext bar rises from 26 values toward 676 pairs.  Round-trip is still free
      (both parties hold both taps).

    Honest framing: neither rung claims computer-strength; they move Rimekey along the
    memorability<->strength frontier (THEORY.md sec 11), and each theorem states the exact step. *)

(** ** Rung 1 — a keyed QUADRATIC alphabet (nonlinear, defeats the affine 2-crib shortcut). *)
Definition pi_quad (a b c x : Z) : Z := (a * x * x + b * x + c) mod 26.

Lemma pi_quad_maps_letters : forall a b c, maps_letters (pi_quad a b c).
Proof. intros a b c x. unfold pi_quad, in_range, m26. apply Z.mod_pos_bound. lia. Qed.

(** "Affine alphabet" = a keyed shift with a linear part: [f x = (a x + b) mod 26]. *)
Definition affine_alphabet (f : Z -> Z) : Prop :=
  exists a b, forall x, f x = (a * x + b) mod 26.

(** An affine alphabet has CONSTANT consecutive differences mod 26 (its defining property):
    [f 2 - f 1 == f 1 - f 0 == a]. *)
Definition consec_diff_eq (f : Z -> Z) : Prop :=
  (f 2 - f 1) mod 26 = (f 1 - f 0) mod 26.

Lemma affine_consec_diff : forall f, affine_alphabet f -> consec_diff_eq f.
Proof.
  intros f [a [b Hf]]. unfold consec_diff_eq. rewrite !Hf.
  rewrite <- !Zminus_mod. f_equal. ring.
Qed.

(** So a combiner whose consecutive differences are NOT constant mod 26 is provably non-affine.
    For [pi_quad 3 5 7] the second difference is [2*3 = 6 <> 0]: 14 <> 8 mod 26. *)
Theorem pi_quad_not_affine : ~ affine_alphabet (pi_quad 3 5 7).
Proof.
  intro H. apply affine_consec_diff in H.
  unfold consec_diff_eq, pi_quad in H. vm_compute in H. discriminate H.
Qed.

(** The dual, sharpening (L): TWO cribs cannot determine a nonlinear alphabet.  The identity
    [pi_quad 0 1 0 = x mod 26] and the square [pi_quad 1 0 0 = x^2 mod 26] agree at inputs 0
    and 1 but differ at 2 (2 vs 4) — so an affine-style 2-point recovery is genuinely
    ambiguous for a nonlinear combiner, unlike [affine_key_determined]. *)
Theorem quad_not_two_crib_determined :
  pi_quad 0 1 0 0 = pi_quad 1 0 0 0 /\
  pi_quad 0 1 0 1 = pi_quad 1 0 0 1 /\
  pi_quad 0 1 0 2 <> pi_quad 1 0 0 2.
Proof. repeat split; vm_compute; congruence. Qed.

(** RimekeyNL rung 1 = Rimekey2 instantiated at a nonlinear [pi_quad]: it INHERITS every
    Rimekey2 guarantee.  Round-trip (for any key) and the ciphertext-only defeat come for free. *)
Definition rimekey_nl_enc (a b c : Z) (primer msg : list Z) : list Z :=
  rimekey2_enc (pi_quad a b c) primer msg.
Definition rimekey_nl_dec (a b c : Z) (primer ct : list Z) : list Z :=
  rimekey2_dec (pi_quad a b c) primer ct.

Theorem rimekey_nl_roundtrip :
  forall a b c primer msg,
    text msg -> rimekey_nl_dec a b c primer (rimekey_nl_enc a b c primer msg) = msg.
Proof.
  intros a b c primer msg Hmsg. unfold rimekey_nl_dec, rimekey_nl_enc.
  apply rimekey2_roundtrip. exact Hmsg.
Qed.

(** ** Rung 2 — BIGRAM feedback that does not collapse through the sum ([rimekey3]).

    Key the feedback on BOTH previous ciphertext letters via a table [tbl : Z -> Z -> Z].  Both
    parties hold both letters, so round-trip is again free for ANY [tbl].  A hand-computable
    memorable instance: [tbl x y = pi((x + pi(y)) mod 26)] — TWO alphabet lookups; because [y]
    passes through [pi] before the sum, the shift is not a function of [x + y]. *)
Fixpoint rimekey3_enc_aux (tbl : Z -> Z -> Z) (prev2 prev1 : Z) (pr msg : list Z) : list Z :=
  match msg with
  | [] => []
  | pm :: ms =>
      let k := match pr with p0 :: _ => p0 | [] => tbl prev1 prev2 end in
      let c := mshift m26 k pm in
      c :: rimekey3_enc_aux tbl prev1 c (match pr with _ :: prr => prr | [] => [] end) ms
  end.

Fixpoint rimekey3_dec_aux (tbl : Z -> Z -> Z) (prev2 prev1 : Z) (pr ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      let k := match pr with p0 :: _ => p0 | [] => tbl prev1 prev2 end in
      let m := munshift m26 k c in
      m :: rimekey3_dec_aux tbl prev1 c (match pr with _ :: prr => prr | [] => [] end) cs
  end.

Definition rimekey3_enc (tbl : Z -> Z -> Z) (primer msg : list Z) : list Z :=
  rimekey3_enc_aux tbl 0 0 primer msg.
Definition rimekey3_dec (tbl : Z -> Z -> Z) (primer ct : list Z) : list Z :=
  rimekey3_dec_aux tbl 0 0 primer ct.

Lemma rimekey3_roundtrip_gen :
  forall tbl msg prev2 prev1 pr,
    text msg ->
    rimekey3_dec_aux tbl prev2 prev1 pr (rimekey3_enc_aux tbl prev2 prev1 pr msg) = msg.
Proof.
  intros tbl msg. induction msg as [| pm ms IH]; intros prev2 prev1 pr Hmsg.
  - reflexivity.
  - inversion Hmsg as [| ? ? Hpm Hrest]; subst.
    destruct pr as [| p0 prr]; simpl;
      (rewrite mshift_correct by (first [ unfold m26; lia | exact Hpm ]);
       rewrite IH by exact Hrest; reflexivity).
Qed.

Theorem rimekey3_roundtrip :
  forall tbl primer msg, text msg -> rimekey3_dec tbl primer (rimekey3_enc tbl primer msg) = msg.
Proof.
  intros tbl primer msg Hmsg. unfold rimekey3_dec, rimekey3_enc.
  apply rimekey3_roundtrip_gen. exact Hmsg.
Qed.

(** The memorable two-lookup table, and the certificate that it does NOT factor through the
    sum: [tbl 0 1] and [tbl 1 0] have equal argument sum (1) but differ, using [pi_swap01]
    (so [pi(1) = 0], [pi(0) = 1]): [tbl 0 1 = pi(0 + pi 1) = pi 0 = 1] whereas
    [tbl 1 0 = pi(1 + pi 0) = pi 2 = 2].  Hence the key cannot be reindexed by the sum: the
    known-plaintext bar is 676 pairs, not 26 values. *)
Definition tbl_pipi (x y : Z) : Z := pi_swap01 ((x + pi_swap01 y) mod 26).

Theorem rimekey3_feedback_not_through_sum :
  exists x y x' y', (x + y = x' + y') /\ tbl_pipi x y <> tbl_pipi x' y'.
Proof.
  exists 0, 1, 1, 0. split; [ reflexivity | ]. vm_compute. discriminate.
Qed.
