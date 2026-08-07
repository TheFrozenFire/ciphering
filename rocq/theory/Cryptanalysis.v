From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Permutation.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.ModularArithmetic.
Require Import RocqProofs.PermutationCipher.
Require Import Ciphering.theory.Confusion.
Require Import Ciphering.Columnar.
Require Import Ciphering.Nicodemus.

Open Scope Z_scope.

(** * Cryptanalysis: the classical breaks as NEGATIVE theorems

    This file DEEPENS the composition / cryptanalysis axis of the theory (THEORY.md §6-7).  Every
    other file states what a cipher DOES; this one states what the classical ciphers FAIL to hide —
    the properties a novel scheme must LACK.  Three intrinsic weaknesses, each a theorem about the
    structure that leaks it:

    1. LINEARITY (Hill / Affine) -> KNOWN-PLAINTEXT.  A purely *linear* cipher [c = a*p + b] is
       recovered from known plaintext: TWO plaintext-ciphertext pairs whose plaintext difference is
       invertible mod 26 DETERMINE the key [(a,b)] uniquely.  We prove the headline uniqueness
       ([affine_key_determined]) parametrically over any modulus, and the attacker's explicit
       recovery formula ([affine_recover_a]).  This is the weakness Glacis's deliberately-nonlinear
       S-box avoids: a nonlinear confusion layer breaks the linear-algebra that solves for the key.

    2. FREQUENCY (Substitution).  A fixed alphabet permutation merely RELABELS the frequency
       histogram — the ciphertext and plaintext histograms are the same MULTISET (proved in
       [theory/Confusion.subst_histogram_multiset_preserved], cited here).  So frequency analysis
       breaks every monoalphabetic substitution.

    3. ANAGRAMMING (Transposition).  A pure position permutation preserves the LETTER multiset
       ([transposition_multiset_preserved], one line off [apply_perm_is_permutation]); the
       ciphertext is a permutation of the plaintext, so EVERY letter's frequency count is unchanged
       ([transposition_frequency_leaked]).  The full letter distribution leaks, so anagramming
       recovers the transposition.

    THE SP-NETWORK NECESSITY ([spn_necessity]).  Each half alone is transparent to exactly one of
    these two multiset-preservation attacks: substitution preserves the frequency histogram (broken
    by frequency analysis), transposition preserves the letter multiset (broken by anagramming).
    Neither alone hides both.  Only the COMPOSITION (substitution THEN transposition — Nicodemus, the
    one-round SPN) disturbs BOTH invariants at once: it is provably NOT a permutation of the plaintext
    ([nicodemus_not_permutation]) AND its frequency profile spreads ([nicodemus_frequency_disturbed]).
    This is why confusion . mixing . diffusion must be composed — the design target for a novel scheme.

    Cross-confirmed numerically by ciphering/cas/30_cryptanalysis.gp (affine known-plaintext
    recovery, index-of-coincidence period detection, and the transposition histogram invariant).
    Every headline result is audited 0-axiom (Print Assumptions). *)

(** ** 1. Linearity is known-plaintext-breakable — the AFFINE headline

    An affine map is [x |-> (a*x + b) mod m].  Suppose two affine keys [(a1,b1)] and [(a2,b2)]
    AGREE (mod m) on two plaintexts [p1] and [p2] whose difference [p1 - p2] is a unit (has a modular
    inverse [dinv]).  Then the two keys are EQUAL mod m: [a1 = a2] and [b1 = b2] (mod m).  In
    particular the TRUE key is the ONLY key consistent with the two observed pairs, so two known
    pairs pin the affine key — the cipher is broken from known plaintext.

    Proof idea (pure modular linear algebra — exactly the attack).  Subtracting the two agreement
    equations kills [b], leaving [(a1 - a2)*(p1 - p2) = 0 (mod m)].  Multiplying by [dinv] cancels
    [(p1 - p2)] (its inverse), forcing [a1 = a2 (mod m)].  Back-substituting into the first equation
    recovers [b1 = b2 (mod m)].  The [dinv] hypothesis is the linear cipher's fatal gift: its own
    invertibility is what lets the attacker solve for the key. *)
Lemma affine_key_determined :
  forall (m p1 p2 a1 b1 a2 b2 dinv : Z),
    m > 0 ->
    ((p1 - p2) * dinv) mod m = 1 ->
    (a1 * p1 + b1) mod m = (a2 * p1 + b2) mod m ->
    (a1 * p2 + b1) mod m = (a2 * p2 + b2) mod m ->
    a1 mod m = a2 mod m /\ b1 mod m = b2 mod m.
Proof.
  intros m p1 p2 a1 b1 a2 b2 dinv Hm Hinv Heq1 Heq2.
  (* Difference of the two agreement equations at each point kills b. *)
  assert (Hd1 : ((a1 * p1 + b1) - (a2 * p1 + b2)) mod m = 0).
  { rewrite Zminus_mod, Heq1, Z.sub_diag. reflexivity. }
  assert (Hd2 : ((a1 * p2 + b1) - (a2 * p2 + b2)) mod m = 0).
  { rewrite Zminus_mod, Heq2, Z.sub_diag. reflexivity. }
  (* Their difference isolates (a1-a2)*(p1-p2) = 0 (mod m). *)
  assert (Hprod : ((a1 - a2) * (p1 - p2)) mod m = 0).
  { replace ((a1 - a2) * (p1 - p2))
      with (((a1 * p1 + b1) - (a2 * p1 + b2)) - ((a1 * p2 + b1) - (a2 * p2 + b2))) by ring.
    rewrite Zminus_mod, Hd1, Hd2. reflexivity. }
  (* Multiply by dinv to cancel (p1-p2): a1 = a2 (mod m). *)
  assert (Ha : a1 mod m = a2 mod m).
  { apply Z.cong_iff_0.
    transitivity (((a1 - a2) * ((p1 - p2) * dinv)) mod m).
    - rewrite Zmult_mod, Hinv, Z.mul_1_r, Zmod_mod. reflexivity.
    - replace ((a1 - a2) * ((p1 - p2) * dinv)) with (((a1 - a2) * (p1 - p2)) * dinv) by ring.
      rewrite Zmult_mod, Hprod, Z.mul_0_l, Zmod_0_l. reflexivity. }
  split; [ exact Ha |].
  (* Back-substitute a1 = a2 into the first equation: b1 = b2 (mod m). *)
  apply Z.cong_iff_0.
  replace (b1 - b2) with (((a1 * p1 + b1) - (a2 * p1 + b2)) - (a1 - a2) * p1) by ring.
  rewrite Zminus_mod, Hd1.
  assert (Ha0 : (a1 - a2) mod m = 0) by (apply Z.cong_iff_0; exact Ha).
  rewrite Zmult_mod, Ha0, Z.mul_0_l, Zmod_0_l; simpl; reflexivity.
Qed.

(** THE ATTACKER'S FORMULA.  Given the ciphertexts [c1 = (a*p1+b) mod m] and [c2 = (a*p2+b) mod m]
    of the true key [(a,b)] on two plaintexts, and the inverse [dinv] of [p1-p2], the quantity
    [((c1 - c2) * dinv) mod m] EQUALS [a mod m] — the attacker computes the multiplier directly.
    (The additive part is then [b = c1 - a*p1].)  This is [affine_key_determined] made
    constructive: not merely "the key is unique" but "here is the key". *)
Lemma affine_recover_a :
  forall (m a b p1 p2 dinv : Z),
    m > 0 ->
    ((p1 - p2) * dinv) mod m = 1 ->
    ((( (a * p1 + b) mod m) - ((a * p2 + b) mod m)) * dinv) mod m = a mod m.
Proof.
  intros m a b p1 p2 dinv Hm Hinv.
  rewrite Zmult_mod.
  rewrite <- Zminus_mod.
  rewrite <- Zmult_mod.
  replace ((a * p1 + b) - (a * p2 + b)) with (a * (p1 - p2)) by ring.
  replace (a * (p1 - p2) * dinv) with (a * ((p1 - p2) * dinv)) by ring.
  rewrite Zmult_mod, Hinv, Z.mul_1_r, Zmod_mod. reflexivity.
Qed.

(** A concrete mod-26 instance, pinned by computation (the same case CAS reproduces).
    True key [a=5, b=8]; known pairs [(H=7, .), (E=4, .)]; [p1 - p2 = 3], [3^{-1} = 9 (mod 26)].
    The recovery formula returns [a = 5] and [b = 8]. *)
Definition m26c : Z := 26.

Example inv3_mod26 : ((7 - 4) * 9) mod m26c = 1.
Proof. vm_compute. reflexivity. Qed.

Example affine_kpa_instance :
  let c1 := (5 * 7 + 8) mod m26c in
  let c2 := (5 * 4 + 8) mod m26c in
  ((c1 - c2) * 9) mod m26c = 5 mod m26c
  /\ (c1 - 5 * 7) mod m26c = 8 mod m26c.
Proof. vm_compute. split; reflexivity. Qed.

(** ** 3. Transposition = anagramming — the ANAGRAMMING negative theorem

    A pure transposition [apply_perm 0 idx] moves letters between positions without touching their
    VALUES.  For any position permutation [idx] of the [n] positions, the ciphertext is a
    [Permutation] of the plaintext (the letter multiset is invariant) — a one-line instance of the
    reusable [apply_perm_is_permutation] (the same fact [columnar_is_permutation] instantiates for
    columnar). *)
Theorem transposition_multiset_preserved :
  forall (idx : list nat) (msg : list Z) (n : nat),
    length msg = n -> is_perm idx n ->
    Permutation (apply_perm 0%Z idx msg) msg.
Proof.
  intros idx msg n Hlen Hperm.
  exact (apply_perm_is_permutation 0%Z idx msg n Hlen Hperm).
Qed.

(** Consequently EVERY letter's frequency count is unchanged by a transposition: the full letter
    distribution leaks intact.  A frequency count is blind to a transposition — which is exactly why
    anagramming (rearranging the known letters back into language) breaks it, and why a transposition
    can never provide the confusion a cipher needs. *)
Theorem transposition_frequency_leaked :
  forall (idx : list nat) (msg : list Z) (n : nat),
    length msg = n -> is_perm idx n ->
    forall c : Z, count_occ Z.eq_dec (apply_perm 0%Z idx msg) c
                = count_occ Z.eq_dec msg c.
Proof.
  intros idx msg n Hlen Hperm c.
  apply (proj1 (Permutation_count_occ Z.eq_dec _ _)).
  exact (transposition_multiset_preserved idx msg n Hlen Hperm).
Qed.

(** ** 2. The SP-network necessity — synthesis

    Each half of an SP-network is transparent to exactly one of the two multiset-preservation
    attacks, so NEITHER alone hides both; only the COMPOSITION does.  We assemble the four cleanly
    provable facts into one conjunction:

    (a) SUBSTITUTION preserves the frequency HISTOGRAM (same multiset) — cited from
        [theory/Confusion.subst_histogram_multiset_preserved].  A substitution shuffles WHICH letter
        carries each count but never the multiset of counts, so frequency analysis recovers the key.

    (b) TRANSPOSITION preserves the LETTER multiset — [transposition_multiset_preserved] above (the
        general form of [columnar_is_permutation]).  Anagramming recovers the permutation.

    (c) Only the COMPOSITION disturbs BOTH.  Witnessed concretely by Nicodemus
        ([columnar_enc . vig_enc], substitution then transposition) on an all-'A' plaintext:
        [nicodemus_not_permutation] — the ciphertext is NOT the plaintext multiset (defeats
        anagramming) — AND [nicodemus_frequency_disturbed] — two distinct ciphertext letters appear
        where the plaintext had one (defeats frequency analysis).

    HONEST CLOSURE.  (a) and (b) are proven for ALL keys and messages (universal multiset
    invariants — the weakness is intrinsic to each class).  (c) is a CONCRETE non-example: it
    exhibits ONE composite instance that escapes BOTH invariants, establishing that the composition
    is not forced to preserve either — it does not claim the composite is secure, only that it is not
    transparent to either single-invariant attack.  That gap between "escapes the classical breaks"
    and "is secure" is precisely the design space a novel scheme must fill with a nonlinear S-box
    (against linearity, part 1) and a branch-number >= 2 diffusion layer
    (theory/Fractionation.diffusion_branch_two, against the transposition's branch number 1). *)
Theorem spn_necessity :
  (* (a) SUBSTITUTION alone is transparent to frequency analysis. *)
  (forall (sigma : list nat) (msg : list Z),
      is_perm sigma 26 -> Substitution.text msg ->
      Permutation (histogram (map (Substitution.subst_symbol sigma) msg)) (histogram msg))
  /\
  (* (b) TRANSPOSITION alone is transparent to anagramming. *)
  (forall (idx : list nat) (msg : list Z) (n : nat),
      length msg = n -> is_perm idx n ->
      Permutation (apply_perm 0%Z idx msg) msg)
  /\
  (* (c) Only the COMPOSITION (Nicodemus = transposition . substitution) disturbs BOTH. *)
  ( ~ Permutation nico_ct msg_allA
    /\ (exists a b : Z, a <> b /\ In a nico_ct /\ In b nico_ct) ).
Proof.
  split; [| split].
  - exact subst_histogram_multiset_preserved.
  - intros idx msg n Hlen Hperm.
    exact (transposition_multiset_preserved idx msg n Hlen Hperm).
  - split.
    + exact nicodemus_not_permutation.
    + exact nicodemus_frequency_disturbed.
Qed.
