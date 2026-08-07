From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Permutation.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.ModularArithmetic.
Require Import RocqProofs.PermutationCipher.
Require Import Ciphering.Substitution.

Open Scope Z_scope.

(** * Confusion: the algebra of the SUBSTITUTION / CONFUSION axis, and the frequency weakness

    This file DEEPENS the confusion axis of the cipher theory (THEORY.md §6 confusion strata).
    "Confusion" (Shannon's term) is the layer that remaps letter *values* — the shift group
    (Caesar / Vigenere keystream), the affine group, and the full symmetric group [Sym(26)]
    (arbitrary monoalphabetic substitution).  Where [PermutationCipher] is the transposition side
    (permute POSITIONS, letters opaque) and [CipherTheory.AbelianTranslation] gives the additive
    shift structure, this file is the reusable *group-theoretic* content of the value-remapping
    side, plus the one cryptanalytic theorem that dooms the entire class.

    Four strata, each cross-confirmed numerically in ciphering/cas/26_confusion.gp:

    1. THE SHIFT GROUP is the cyclic group Z/26.  [mshift 26 k] is translation-by-[k];
       [CipherTheory.mshift_hom] is the group law.  We add the *order* facts: iterating
       [mshift 26 1] exactly 26 times is the identity (and no fewer), and the general
       [iterate (mshift 26 k) t x = mshift 26 ((k*t) mod 26) x].

    2. CYCLE STRUCTURE.  The orbit of a letter under [+k mod 26] has size [26 / gcd(k,26)];
       equivalently [mshift 26 k] iterated [26/gcd(k,26)] times returns the letter.  Proven in
       full generality via [Z.gcd_div_swap], then read off for the useful concrete cases
       k=1 (one 26-cycle), k=13 (thirteen 2-cycles), k=2 (two 13-cycles).

    3. THE AFFINE GROUP.  Composition of affine maps [x |-> a*x+b] is affine with parameters
       [(a2*a1 mod 26, a2*b1+b2 mod 26)]; the translations (a=1) are a subgroup that *is* the
       shift group; and the group has order [12*26 = 312] because [|(Z/26)^*| = 12].

    4. THE FREQUENCY-PRESERVATION WEAKNESS (the headline).  A fixed alphabet permutation
       [sigma] applied to a message merely RELABELS the letter-frequency histogram: the count
       of ciphertext letter [c] equals the count of plaintext letter [sigma^{-1} c].  Hence the
       ciphertext and plaintext histograms are the *same multiset* (a [Permutation]).  This is
       *why frequency analysis breaks every monoalphabetic substitution* — and, applied per key
       position, every polyalphabetic one: the cipher shuffles the frequency profile but never
       destroys it, so the attacker matches the shuffled profile against known language
       frequencies and recovers the key.

    CONVENTIONS.  Letters are residues A=0..Z=25; [mshift]/[in_range] come from [CipherTheory],
    [subst_symbol]/[inv_index]/[is_perm]/[letter]/[text] from [Substitution] and
    [PermutationCipher].  Every headline result is audited 0-axiom (Print Assumptions). *)

(** The alphabet modulus, matching [Substitution.m26]. *)
Definition m26 : Z := 26.

(** ** Stratum 1 — the shift group is cyclic Z/26

    [CipherTheory.mshift_hom] already gives the group law
    [mshift 26 k2 (mshift 26 k1 x) = mshift 26 ((k1+k2) mod 26) x] and [mshift_id] the identity
    [mshift 26 0 = id].  We reuse those and add the ORDER content by iterating the generator. *)

(** The general iterate law: applying [mshift 26 k] exactly [t] times is a single shift by
    [(k*t) mod 26].  This is the engine of every order/orbit fact below.  Proved by induction on
    [t] with [mshift_hom] closing the step. *)
Lemma iter_shift :
  forall k t x, in_range m26 x ->
    Nat.iter t (mshift m26 k) x = mshift m26 ((k * Z.of_nat t) mod m26) x.
Proof.
  intros k t x Hx. induction t as [| t IH].
  - simpl. rewrite Z.mul_0_r. rewrite Z.mod_0_l by (unfold m26; lia).
    rewrite mshift_id by exact Hx. reflexivity.
  - simpl Nat.iter. rewrite IH. rewrite mshift_hom. f_equal.
    rewrite Nat2Z.inj_succ. rewrite Zplus_mod_idemp_l. f_equal. ring.
Qed.

(** The generator [mshift 26 1] has ORDER 26: 26 iterations return the letter... *)
Lemma order26_id_all :
  forall x, in_range m26 x -> Nat.iter 26 (mshift m26 1) x = x.
Proof.
  intros x Hx. rewrite iter_shift by exact Hx.
  replace ((1 * Z.of_nat 26) mod m26) with 0 by (vm_compute; reflexivity).
  rewrite mshift_id by exact Hx. reflexivity.
Qed.

(** ...and NO fewer than 26 do: for any [0 < t < 26], [t] iterations move the letter 0.
    Hence 26 is the exact (minimal) order of the generator. *)
Lemma order26_minimal :
  forall t, (0 < t < 26)%nat -> Nat.iter t (mshift m26 1) 0 <> 0.
Proof.
  intros t Ht. rewrite iter_shift by (unfold in_range, m26; lia).
  unfold mshift, m26. rewrite Z.add_0_l. rewrite Z.mod_mod by lia.
  rewrite Z.mul_1_l. rewrite Z.mod_small by lia. lia.
Qed.

(** ** Stratum 2 — cycle structure: orbit size is [26 / gcd(k,26)]

    The orbit of a letter under repeated [+k mod 26] returns to the start after exactly
    [26 / gcd(k,26)] steps.  Proved in FULL GENERALITY: [k*(26/gcd) = (k/gcd)*26] is a multiple
    of 26 (via [Z.gcd_div_swap]), so that many iterations land on [mshift 26 0 = id]. *)
Lemma orbit_return :
  forall k x, in_range m26 x ->
    Nat.iter (Z.to_nat (m26 / Z.gcd k m26)) (mshift m26 k) x = x.
Proof.
  intros k x Hx.
  rewrite iter_shift by exact Hx.
  assert (Hg : Z.gcd k m26 > 0).
  { unfold m26. assert (Z.gcd k 26 <> 0).
    { intro Hc. apply Z.gcd_eq_0_r in Hc. discriminate. }
    pose proof (Z.gcd_nonneg k 26). lia. }
  assert (Hdiv : (k * Z.of_nat (Z.to_nat (m26 / Z.gcd k m26))) mod m26 = 0).
  { rewrite Z2Nat.id by (apply Z.div_pos; [ unfold m26; lia | lia ]).
    rewrite <- Z.gcd_div_swap. apply Z_mod_mult. }
  rewrite Hdiv. rewrite mshift_id by exact Hx. reflexivity.
Qed.

(** Concrete cycle structures read off [orbit_return] (return time = orbit size):
    - k=1  : [26/gcd(1,26)  = 26] -> a single 26-cycle;
    - k=13 : [26/gcd(13,26) = 2]  -> thirteen 2-cycles (order 2, and 1 step already moves 0);
    - k=2  : [26/gcd(2,26)  = 13] -> two 13-cycles (order 13, minimal below 13). *)

Lemma orbit_k1_size : forall x, in_range m26 x -> Nat.iter 26 (mshift m26 1) x = x.
Proof. exact order26_id_all. Qed.

Lemma orbit_k13_size : forall x, in_range m26 x -> Nat.iter 2 (mshift m26 13) x = x.
Proof.
  intros x Hx.
  replace 2%nat with (Z.to_nat (m26 / Z.gcd 13 m26)) by (vm_compute; reflexivity).
  apply orbit_return. exact Hx.
Qed.

Lemma orbit_k13_minimal : Nat.iter 1 (mshift m26 13) 0 <> 0.
Proof. rewrite iter_shift by (unfold in_range, m26; lia). vm_compute. discriminate. Qed.

Lemma orbit_k2_size : forall x, in_range m26 x -> Nat.iter 13 (mshift m26 2) x = x.
Proof.
  intros x Hx.
  replace 13%nat with (Z.to_nat (m26 / Z.gcd 2 m26)) by (vm_compute; reflexivity).
  apply orbit_return. exact Hx.
Qed.

Lemma orbit_k2_minimal :
  forall t, (0 < t < 13)%nat -> Nat.iter t (mshift m26 2) 0 <> 0.
Proof.
  intros t Ht. rewrite iter_shift by (unfold in_range, m26; lia).
  unfold mshift, m26. rewrite Z.add_0_l. rewrite Z.mod_mod by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** ** Stratum 3 — the affine group over Z/26

    [aff a b x = (a*x + b) mod 26] (matching [Affine.affine_enc]).  We prove the group
    composition formula, that the a=1 translations are a subgroup coinciding with the shift
    group, and the order 12*26 = 312 via [|(Z/26)^*| = 12]. *)

Definition aff (a b x : Z) : Z := (a * x + b) mod m26.

(** COMPOSITION CLOSURE: composing two affine maps is affine, with the linear parts multiplied
    and the constant parts combined as [a2*b1 + b2] — all mod 26.  This is the affine group's
    multiplication law (a semidirect product [(Z/26)^*] |x| [Z/26]). *)
Lemma aff_compose :
  forall a1 b1 a2 b2 x,
    aff a2 b2 (aff a1 b1 x) = aff ((a2 * a1) mod m26) ((a2 * b1 + b2) mod m26) x.
Proof.
  intros a1 b1 a2 b2 x. unfold aff.
  rewrite (Zplus_mod (a2 * ((a1*x+b1) mod m26)) b2).
  rewrite Zmult_mod_idemp_r.
  rewrite <- Zplus_mod.
  rewrite (Zplus_mod ((a2*a1) mod m26 * x) ((a2*b1+b2) mod m26)).
  rewrite Zmult_mod_idemp_l.
  rewrite (Zmod_mod (a2*b1+b2)).
  rewrite <- Zplus_mod.
  f_equal. ring.
Qed.

(** The shift group is INSIDE the affine group: an [a=1] affine map is exactly a shift.
    So every Caesar/Vigenere-keystream element is an affine element. *)
Lemma aff_is_shift : forall b x, aff 1 b x = mshift m26 b x.
Proof. intros b x. unfold aff, mshift. f_equal. ring. Qed.

(** The translations (a=1) are a SUBGROUP: closed under composition, with the same additive law
    as the shift group. *)
Lemma aff_translation_closed :
  forall b1 b2 x, aff 1 b2 (aff 1 b1 x) = aff 1 ((b1 + b2) mod m26) x.
Proof.
  intros b1 b2 x. rewrite aff_compose.
  replace ((1*1) mod m26) with 1 by (vm_compute; reflexivity).
  rewrite !aff_is_shift. unfold mshift. f_equal.
  replace (1 * b1 + b2) with (b1 + b2) by ring. reflexivity.
Qed.

(** The units of Z/26 — the admissible affine multipliers — tabulated and counted. *)
Definition units26 : list Z :=
  filter (fun a => Z.eqb (Z.gcd a m26) 1) (map Z.of_nat (seq 0 26)).

Lemma units26_value : units26 = [1;3;5;7;9;11;15;17;19;21;23;25].
Proof. vm_compute. reflexivity. Qed.

(** [|(Z/26)^*| = phi(26) = 12]. *)
Lemma units26_count : length units26 = 12%nat.
Proof. vm_compute. reflexivity. Qed.

(** THE AFFINE GROUP ORDER: [|units| * 26 = 12 * 26 = 312] admissible (a,b) keys. *)
Lemma affine_group_order : (length units26 * 26 = 312)%nat.
Proof. rewrite units26_count. reflexivity. Qed.

(** ** Stratum 4 — the frequency-preservation weakness

    Preliminaries: the inverse alphabet [inv_index sigma 26] is itself a permutation, and the
    forward composition [sigma o sigma^{-1} = id] on the alphabet (the mate of
    [Substitution.subst_symbol_inverse], which is [sigma^{-1} o sigma = id]). *)

(** [inv_index sigma 26] is an element of [Sym(26)] whenever [sigma] is: the inverse of a
    permutation is a permutation.  NoDup comes from injectivity of the inverse map (two indices
    with the same inverse value would map back through [sigma] to the same index), and full
    coverage from [nodup_full_covers]. *)
Lemma inv_index_is_perm :
  forall sigma, is_perm sigma 26 -> is_perm (inv_index sigma 26) 26.
Proof.
  intros sigma Hperm.
  destruct (inv_index_is_perm_inverse sigma 26 Hperm) as [[Hlen Hbound] Hinv].
  unfold is_perm. split; [ exact Hlen | split ].
  - apply (NoDup_nth (inv_index sigma 26) 0%nat). intros i j Hi Hj Heq.
    rewrite Hlen in Hi, Hj.
    assert (Hri : nth (nth i (inv_index sigma 26) 0%nat) sigma 0%nat = i) by (apply Hinv; exact Hi).
    assert (Hrj : nth (nth j (inv_index sigma 26) 0%nat) sigma 0%nat = j) by (apply Hinv; exact Hj).
    rewrite Heq in Hri. rewrite Hri in Hrj. exact Hrj.
  - intros k Hk.
    apply nodup_full_covers with (n := 26%nat).
    + apply (NoDup_nth (inv_index sigma 26) 0%nat). intros i j Hi Hj Heq.
      rewrite Hlen in Hi, Hj.
      assert (Hri : nth (nth i (inv_index sigma 26) 0%nat) sigma 0%nat = i) by (apply Hinv; exact Hi).
      assert (Hrj : nth (nth j (inv_index sigma 26) 0%nat) sigma 0%nat = j) by (apply Hinv; exact Hj).
      rewrite Heq in Hri. rewrite Hri in Hrj. exact Hrj.
    + exact Hlen.
    + intros x Hx. apply In_nth with (d := 0%nat) in Hx. destruct Hx as [m [Hm Hnth]].
      rewrite Hlen in Hm. specialize (Hbound m Hm). rewrite Hnth in Hbound. exact Hbound.
    + exact Hk.
Qed.

(** The forward-inverse composition [sigma (sigma^{-1} c) = c] on the alphabet — the mate of
    [subst_symbol_inverse].  Read directly off [is_inverse_index sigma (inv_index sigma 26) 26]. *)
Lemma subst_symbol_inverse' :
  forall sigma c,
    is_perm sigma 26 -> letter c ->
    subst_symbol sigma (subst_symbol (inv_index sigma 26) c) = c.
Proof.
  intros sigma c Hperm Hc.
  destruct (inv_index_is_perm_inverse sigma 26 Hperm) as [[Hinvlen Hinvbound] Hinv].
  unfold subst_symbol.
  assert (Hcn : (Z.to_nat c < 26)%nat).
  { unfold letter, in_range, Substitution.m26 in Hc. lia. }
  set (w := nth (Z.to_nat c) (inv_index sigma 26) 0%nat) in *.
  assert (Hw : (w < 26)%nat) by (unfold w; apply Hinvbound; exact Hcn).
  rewrite Nat2Z.id.
  assert (Hstep : nth w sigma 0%nat = Z.to_nat c) by (unfold w; apply Hinv; exact Hcn).
  rewrite Hstep. rewrite Z2Nat.id by (unfold letter, in_range, Substitution.m26 in Hc; lia).
  reflexivity.
Qed.

(** *** THE RELABELING IDENTITY (the crux)

    The count of ciphertext letter [c] equals the count of plaintext letter [sigma^{-1} c].
    Proved by induction on the message: at each symbol [x], the test [subst_symbol sigma x = c]
    holds iff [x = subst_symbol sigma^{-1} c] — the two [count_occ] decisions agree because
    [sigma] is a bijection on the alphabet.  This is the whole cryptanalytic content in one line:
    a substitution does not change WHICH counts occur, only which LETTER carries each count. *)
Lemma subst_count_relabel :
  forall sigma c msg,
    is_perm sigma 26 -> letter c -> text msg ->
    count_occ Z.eq_dec (map (subst_symbol sigma) msg) c
    = count_occ Z.eq_dec msg (subst_symbol (inv_index sigma 26) c).
Proof.
  intros sigma c msg Hperm Hc Hmsg.
  induction msg as [| x xs IH]; [ reflexivity | ].
  inversion Hmsg as [| ? ? Hx Hxs]; subst.
  simpl map. simpl count_occ.
  destruct (Z.eq_dec (subst_symbol sigma x) c) as [Heq | Hneq];
  destruct (Z.eq_dec x (subst_symbol (inv_index sigma 26) c)) as [Heq2 | Hneq2].
  - rewrite IH by exact Hxs. reflexivity.
  - exfalso. apply Hneq2.
    rewrite <- Heq. rewrite subst_symbol_inverse by (exact Hperm || exact Hx). reflexivity.
  - exfalso. apply Hneq.
    rewrite Heq2. rewrite subst_symbol_inverse' by (exact Hperm || exact Hc). reflexivity.
  - rewrite IH by exact Hxs. reflexivity.
Qed.

(** The 26-letter frequency histogram: the count of each alphabet letter in a message. *)
Definition alphabet : list Z := map Z.of_nat (seq 0 26).
Definition histogram (msg : list Z) : list nat :=
  map (fun c => count_occ Z.eq_dec msg c) alphabet.

Lemma alphabet_letters : Forall letter alphabet.
Proof.
  unfold alphabet. apply Forall_forall. intros c Hc.
  apply in_map_iff in Hc. destruct Hc as [n [Hn Hin]].
  apply in_seq in Hin. unfold letter, in_range, Substitution.m26. lia.
Qed.

(** The ciphertext histogram is the plaintext histogram read through [sigma^{-1}] on the
    alphabet — a pointwise lift of [subst_count_relabel] over the 26 letters. *)
Lemma ct_histogram_relabel :
  forall sigma msg,
    is_perm sigma 26 -> text msg ->
    histogram (map (subst_symbol sigma) msg)
    = map (fun c => count_occ Z.eq_dec msg (subst_symbol (inv_index sigma 26) c)) alphabet.
Proof.
  intros sigma msg Hperm Hmsg. unfold histogram.
  apply map_ext_in. intros c Hc.
  apply subst_count_relabel; [ exact Hperm | | exact Hmsg ].
  pose proof alphabet_letters as Hall. rewrite Forall_forall in Hall. apply Hall. exact Hc.
Qed.

(** Mapping the whole alphabet through a permutation's [subst_symbol] is a [Permutation] of the
    alphabet — the tabulated cipher alphabet is a reordering of [0..25]. *)
Lemma tau_as_map_seq :
  forall (tau : list nat), length tau = 26%nat ->
    tau = map (fun n => nth n tau 0%nat) (seq 0 26).
Proof.
  intros tau Hlen.
  apply nth_ext with (d := 0%nat) (d' := 0%nat).
  - rewrite length_map, length_seq. exact Hlen.
  - intros i Hi. rewrite Hlen in Hi.
    rewrite (nth_indep (map (fun n => nth n tau 0%nat) (seq 0 26)) 0%nat ((fun n => nth n tau 0%nat) 0%nat))
      by (rewrite length_map, length_seq; exact Hi).
    rewrite (map_nth (fun n => nth n tau 0%nat) (seq 0 26) 0%nat i).
    rewrite seq_nth by exact Hi. reflexivity.
Qed.

Lemma map_subst_alphabet_perm :
  forall tau, is_perm tau 26 ->
    Permutation (map (subst_symbol tau) alphabet) alphabet.
Proof.
  intros tau Hperm.
  assert (Hmapeq : map (subst_symbol tau) alphabet = map Z.of_nat tau).
  { unfold alphabet, subst_symbol. rewrite map_map.
    destruct Hperm as (Hlen & Hrest).
    transitivity (map (fun n => Z.of_nat (nth n tau 0%nat)) (seq 0 26)).
    - apply map_ext_in. intros n Hn. rewrite Nat2Z.id. reflexivity.
    - rewrite (tau_as_map_seq tau Hlen). rewrite map_map. reflexivity. }
  rewrite Hmapeq.
  pose proof (subst_alphabet_is_permutation tau Hperm) as Hp.
  apply (Permutation_map Z.of_nat) in Hp.
  unfold alphabet. exact Hp.
Qed.

(** *** THE HEADLINE THEOREM — frequency analysis breaks every substitution.

    The ciphertext frequency histogram is the SAME MULTISET as the plaintext one (a
    [Permutation]): the substitution shuffles which letter carries each count but never changes
    the multiset of counts.  Sorting both histograms therefore yields *identical* lists — which
    is exactly the attacker's move: sort the ciphertext letter frequencies, align them against
    the known sorted frequencies of the plaintext language, and read off the key.  No
    monoalphabetic substitution (26! keys and all) can defeat this; a polyalphabetic cipher only
    delays it to a per-key-position analysis after the period is found.  This is the intrinsic
    weakness the entire confusion-by-fixed-permutation class shares. *)
Theorem subst_histogram_multiset_preserved :
  forall sigma msg,
    is_perm sigma 26 -> text msg ->
    Permutation (histogram (map (subst_symbol sigma) msg)) (histogram msg).
Proof.
  intros sigma msg Hperm Hmsg.
  rewrite (ct_histogram_relabel sigma msg Hperm Hmsg).
  unfold histogram.
  replace (map (fun c => count_occ Z.eq_dec msg (subst_symbol (inv_index sigma 26) c)) alphabet)
    with (map (fun c => count_occ Z.eq_dec msg c) (map (subst_symbol (inv_index sigma 26)) alphabet))
    by (rewrite map_map; reflexivity).
  apply Permutation_map.
  apply map_subst_alphabet_perm.
  apply inv_index_is_perm. exact Hperm.
Qed.
