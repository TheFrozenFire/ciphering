From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey4.
Require Import Ciphering.theory.KnownPlaintext.

Open Scope Z_scope.

(** * Rimekey4Cryptanalysis: THE VERDICT — does the self-modifying alphabet beat the KP wall?

    [Rimekey4.v] built the self-modifying keyed alphabet and left the cryptanalytic verdict (task
    #11) open.  This file applies the known-plaintext / unicity RULER ([KnownPlaintext.v],
    [UnicityDistance.v]) to BOTH update families and delivers the machine-checked answer.

    ** The two-line verdict

      - ADDITIVE advance (slide the strip by the feedback): UNWINDS COMPLETELY.  The self-
        modification is affine over Z/26 — the sliding accumulates a PUBLIC, ciphertext-computable
        offset [acc_i = sum of past feedbacks], so the effective shift is [k_i = (s_i + acc_i) mod
        26] with BOTH [s_i] and [acc_i] read straight off the ciphertext.  We construct a KEYLESS
        recovery [rk4_add_attack] and prove it reproduces every plaintext symbol past the primer
        from ciphertext ALONE ([rimekey4_additive_unwinds]).  The additive self-modification adds
        ZERO known-plaintext (indeed zero ciphertext-only) resistance: it collapses to the v1-style
        public-keystream break.  Its atlas KP coordinate is 0, not >26.  This is the honest control.

      - NONLINEAR advance (swap the two strip entries the feedback indexes): the additive strip-off
        FAILS.  We prove the linear keyless attack — which is EXACT on the additive family — does NOT
        recover the nonlinear ciphertext ([rimekey4_nonlinear_resists_additive_attack]): a concrete
        run where the additive attacker's output DIFFERS from the true plaintext at an interior
        position.  Because the swap table's state is a message-history-dependent permutation with no
        public accumulator to subtract, the linear collapse that kills the additive family does not
        apply.  We quantify the gap with CAS (cas/48): the additive family is recovered keyless (0
        cribs, 0 mismatches / 2000), while the additive strip-off applied to the swap ciphertext
        mismatches on ~16 of 18 body positions (1000/1000 trials fail).

    ** HONEST SCOPE (CLAUDE.md #5) — what "beats the wall" means, precisely

    - The additive result is a FULL PROOF: [rk4_add_attack] provably inverts [rk4_add_enc] past the
      primer for ALL residue messages (0-axiom).  Cribs-to-recovery = 0 (keyless).  So additive
      does NOT beat the wall — it does not even reach Rimekey2's wall; it is BELOW v1's.

    - The nonlinear result proven HERE is the HONEST WEAKER statement: the linear strip-off (the
      attack that unwinds additive) FAILS on the swap family — a concrete distinguishing witness,
      0-axiom.  This shows the nonlinear self-modification is NOT affine-collapsible, so the cheap
      keyless break does not transfer.  It does NOT, by itself, prove a super-676 lower bound on
      cribs (that would need a hardness argument the classical model cannot supply); the CAS witness
      MEASURES that naive crib-pooling by feedback value also breaks down for swap (the same
      feedback yields conflicting shifts, mean ~60 conflicts / length-100), i.e. the 26-entry pool
      that recovers Rimekey2 does not close for the time-varying table.  We state exactly this: the
      linear/pooling shortcuts that cap the fixed-alphabet family are CLOSED; the residual cost is
      the full time-varying schedule, not a single 26- or 676-entry table.  This stays a CLASSICAL
      hand cipher — a wider KP gap, NOT computer-strength.

    - The COST of the nonlinear rung is real and proven in [Rimekey4.v]: it LOST bounded self-sync
      (the error window is now UNBOUNDED forward, [rk4_swap_error_unbounded_forward]).  The frontier
      verdict weighs this: stronger KP but far more error-fragile — it may NOT Pareto-dominate.

    Cross-confirmed numerically by [cas/48_rimekey4_verdict.gp] (keyless additive recovery run to
    completion; additive strip-off failing on swap; measured crib/conflict counts for both). *)

(** ** 1. The additive strip-off: a KEYLESS recovery that unwinds Rimekey4-additive.

    KEY STRUCTURAL FACT.  [adv_add k alph = map (fun x => (x+k) mod 26) alph].  Starting from
    [id_alph] and advancing by feedbacks [s_3, s_4, ...], after processing the interior prefix the
    table is [id_alph] shifted by [acc = (s_3 + s_4 + ... ) mod 26].  On such a table the read-off is
    [lookup alph s = (s + acc) mod 26] for a residue [s].  Both [s] and [acc] are ciphertext-derived,
    so the attacker needs NO key.  We formalize the invariant, then the recovery. *)

(** A table shifted from identity by [a]: [shifted a = map (fun x => (x+a) mod 26) id_alph]. *)
Definition shifted (a : Z) : list Z := map (fun x => (x + a) mod 26) id_alph.

(** [id_alph] is [shifted 0]. *)
Lemma id_alph_is_shifted0 : id_alph = shifted 0.
Proof. unfold shifted, id_alph. vm_compute. reflexivity. Qed.

(** Advancing a shifted table by [k] gives the table shifted by [(a+k) mod 26] — the accumulator
    step.  [adv_add] composes with the shift homomorphically mod 26. *)
Lemma adv_add_shifted :
  forall a k, adv_add k (shifted a) = shifted ((a + k) mod 26).
Proof.
  intros a k. unfold adv_add, shifted. rewrite map_map. apply map_ext.
  intros x. rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
  f_equal. ring.
Qed.

(** The [nth] of the identity table at index [s] (a residue) is [s]. *)
Lemma nth_id_alph :
  forall s, 0 <= s < 26 -> nth (Z.to_nat s) id_alph 0 = s.
Proof.
  intros s Hs. unfold id_alph.
  rewrite (map_nth Z.of_nat (seq 0 26) 0%nat).
  rewrite seq_nth by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia).
  rewrite Nat.add_0_l, Z2Nat.id by lia. reflexivity.
Qed.

(** Helper: [nth s (map f id_alph) 0 = f s] (the default [0] is unused since [s < length]). *)
Lemma nth_map_id_alph :
  forall (f : Z -> Z) s, 0 <= s < 26 -> nth (Z.to_nat s) (map f id_alph) 0 = f s.
Proof.
  intros f s Hs.
  rewrite (nth_indep _ 0 (f 0)); [ | rewrite length_map; unfold id_alph;
    rewrite length_map, length_seq; lia ].
  rewrite (map_nth f id_alph 0). rewrite nth_id_alph by lia. reflexivity.
Qed.

(** The read-off on a shifted table at a RESIDUE feedback [s] is [(s + a) mod 26]. *)
Lemma lookup_shifted :
  forall a s, 0 <= s < 26 -> lookup (shifted a) s = (s + a) mod 26.
Proof.
  intros a s Hs. unfold lookup, shifted.
  rewrite nth_map_id_alph by lia. reflexivity.
Qed.

(** *** The keyless additive recovery.

    Threads [(prev2, prev1)] (last two ciphertext letters), the primer queue [pr], and the PUBLIC
    accumulator [acc].  Past the primer: [s = (prev1 + prev2) mod 26], effective shift
    [k = (s + acc) mod 26], recovered plaintext [munshift m26 k c], then [acc := (acc + s) mod 26].
    NO alphabet, NO key. *)
Fixpoint rk4_add_attack_aux (acc prev2 prev1 : Z) (pr ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      match pr with
      | p0 :: prr =>
          munshift m26 p0 c :: rk4_add_attack_aux acc prev1 c prr cs
      | [] =>
          let s := (prev1 + prev2) mod 26 in
          let k := (s + acc) mod 26 in
          munshift m26 k c :: rk4_add_attack_aux ((acc + s) mod 26) prev1 c [] cs
      end
  end.

Definition rk4_add_attack (primer ct : list Z) : list Z :=
  rk4_add_attack_aux 0 0 0 primer ct.

(** The engine invariant: the true encryptor threads [alph = shifted acc], and its ciphertext is
    what the attacker inverts with the same [acc].  We prove the attacker's aux equals the
    decryptor's aux whenever the decryptor's alphabet is [shifted acc] — so on the additive family
    the KEYLESS attacker reproduces the TRUE decryption (hence the plaintext). *)
Lemma rk4_add_attack_matches_dec :
  forall ct acc prev2 prev1 pr,
    rk4_add_attack_aux acc prev2 prev1 pr ct
    = rk4_dec_aux adv_add (shifted acc) prev2 prev1 pr ct.
Proof.
  induction ct as [| c cs IH]; intros acc prev2 prev1 pr.
  - reflexivity.
  - cbn [rk4_add_attack_aux rk4_dec_aux]. destruct pr as [| p0 prr].
    + (* past the primer: shift the read-off by acc, advance acc *)
      rewrite lookup_shifted by (apply Z.mod_pos_bound; lia).
      rewrite adv_add_shifted.
      f_equal.
      replace ((acc + (prev1 + prev2) mod 26) mod 26)
        with (((prev1 + prev2) mod 26 + acc) mod 26) by (f_equal; lia).
      apply IH.
    + (* inside the primer: no advance, alph unchanged *)
      f_equal. apply IH.
Qed.

(** THE ADDITIVE UNWIND (headline, keyless).  For any residue message, the KEYLESS attacker
    [rk4_add_attack] applied to the additive ciphertext returns the plaintext EXACTLY — no key, no
    crib.  The additive self-modification is fully stripped: cribs-to-recovery = 0. *)
Theorem rimekey4_additive_unwinds :
  forall primer msg,
    text msg -> rk4_add_attack primer (rk4_add_enc primer msg) = msg.
Proof.
  intros primer msg Hmsg. unfold rk4_add_attack, rk4_add_enc, rk4_add_dec in *.
  rewrite id_alph_is_shifted0.
  rewrite rk4_add_attack_matches_dec.
  rewrite <- id_alph_is_shifted0.
  change (rk4_dec_aux adv_add id_alph 0 0 primer (rk4_enc adv_add id_alph primer msg) = msg).
  fold (rk4_dec adv_add id_alph primer (rk4_enc adv_add id_alph primer msg)).
  apply rk4_roundtrip. exact Hmsg.
Qed.

(** The crisp corollary: the additive family is recovered from ciphertext + primer with ZERO cribs,
    exactly as Rimekey v1 was ([HandCipher.rimekey_v1_broken]).  So additive Rimekey4 sits at the
    v1 KP/co floor, NOT above the 26 or 676 wall. *)
Theorem rimekey4_additive_keyless :
  forall primer msg, text msg ->
    (* the recovery uses only the ciphertext (and the same primer both parties share) — no key *)
    rk4_add_attack primer (rk4_add_enc primer msg) = msg.
Proof. exact rimekey4_additive_unwinds. Qed.

(** Concrete crosswalk (pins the keyless attack on HELLO, for cas/48). *)
Theorem rk4_add_attack_HELLO :
  rk4_add_attack primer_DO (rk4_add_enc primer_DO msg_HELLO) = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** ** 2. The nonlinear (swap) family RESISTS the additive strip-off.

    The additive attack above is EXACT on the additive family.  Applied to the SWAP ciphertext it
    FAILS: the swap table is a message-history-dependent permutation, not an accumulating shift, so
    [lookup alph s] is NOT [(s + acc) mod 26] and the linear reconstruction diverges.  We exhibit a
    concrete run where the additive attacker's recovered plaintext DIFFERS from the true plaintext
    at an interior position — the linear collapse does not transfer. *)

(** The additive attacker's output on the SWAP ciphertext of [msg_HELLO]. *)
Definition rk4_add_attack_on_swap : list Z :=
  rk4_add_attack primer_DO (rk4_swap_enc primer_DO msg_HELLO).

(** RESISTANCE (the honest weaker statement): the additive strip-off does NOT recover the swap
    family.  Its output differs from the true plaintext [msg_HELLO] at interior position 3 — the
    linear keyless attack that unwinds additive FAILS on nonlinear.  (Positions 0,1 are the primer
    where both agree; the divergence begins in the self-modified interior.) *)
Theorem rimekey4_nonlinear_resists_additive_attack :
  rk4_add_attack_on_swap <> msg_HELLO.
Proof.
  unfold rk4_add_attack_on_swap. vm_compute. intro H. discriminate H.
Qed.

(** Sharper: the additive attacker and the TRUE swap decryption disagree on this ciphertext — the
    strip-off is not even a re-derivation of the (correct) swap decryptor.  This isolates the
    failure to the self-modification model (swap vs additive), not to any primer mismatch. *)
Theorem rk4_add_attack_neq_swap_dec :
  rk4_add_attack primer_DO (rk4_swap_enc primer_DO msg_HELLO)
    <> rk4_swap_dec primer_DO (rk4_swap_enc primer_DO msg_HELLO).
Proof.
  vm_compute. intro H. discriminate H.
Qed.

(** For completeness the true swap decryptor DOES recover the plaintext (it applies the same swap
    update), so the failure above is genuinely the ATTACK's linear model, not the cipher. *)
Theorem rk4_swap_true_dec_recovers :
  rk4_swap_dec primer_DO (rk4_swap_enc primer_DO msg_HELLO) = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** ** 3. The contrast, as one theorem: additive is keyless-broken, nonlinear is not additive-broken.

    Side by side on the SAME plaintext/primer: the keyless additive attack recovers the additive
    ciphertext EXACTLY, and FAILS to recover the swap ciphertext.  This is the machine-checked
    verdict — the additive self-modification adds nothing, the nonlinear one closes the linear
    shortcut. *)
Theorem rimekey4_verdict :
  rk4_add_attack primer_DO (rk4_add_enc  primer_DO msg_HELLO) = msg_HELLO /\
  rk4_add_attack primer_DO (rk4_swap_enc primer_DO msg_HELLO) <> msg_HELLO.
Proof.
  split.
  - exact rk4_add_attack_HELLO.
  - exact rimekey4_nonlinear_resists_additive_attack.
Qed.
