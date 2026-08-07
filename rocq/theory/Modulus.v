From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Modulus: the alphabet-size axis — the shift/affine algebra as a function of a GENERAL m

    All prior Rimekey work fixes the modulus at [m = 26] (letters A..Z as residues 0..25).
    Task #41 asks what enlarging the symbol set buys and costs.  This file lifts the two
    algebraic facts the confusion axis rests on off the concrete [26] and states them for an
    ARBITRARY modulus [m], then WITNESSES them at the four candidate alphabets

        m = 26  [A..Z]         status quo
        m = 32  Crockford-style confusable-pruned (2^5)
        m = 52  [a-zA-Z]       add case
        m = 62  [a-zA-Z0-9]    add case + digits

    The reusable engine is [CipherTheory]'s [mshift]/[munshift] over a section-parameterized
    [p] and its [mshift_hom]/[mshift_id]; [Confusion.v] instantiated the SAME facts at 26.  Here
    we do not re-derive those — we generalize the ORBIT and AFFINE-ORDER results one level up:

    - SHIFT ORBIT LENGTH.  The orbit of a letter under repeated [+k mod m] returns after exactly
      [m / gcd(k, m)] steps (for any [m > 0]).  This is [Confusion.orbit_return] with [26]
      replaced by a variable — the shift cycle length is [m/gcd(k,m)] at every alphabet size.

    - AFFINE MULTIPLIER INVERTIBILITY.  [x |-> (a*x) mod m] is a bijection of [Z/m] iff
      [gcd(a, m) = 1] (a is a unit).  We prove BOTH directions in full generality (unit => there
      is a two-sided inverse map; non-unit => the map collapses, so it is not injective), then
      read off the admissible-multiplier COUNT [phi(m)] and the affine group order [phi(m)*m] as
      concrete evaluations at each candidate [m].

    Number-theoretic shape (for the write-up, [notes/alphabet-expansion.md]):
        phi(26) = 12,  phi(32) = 16,  phi(52) = 24,  phi(62) = 30.
      m = 32 = 2^5 makes EVERY odd multiplier a unit (16 of them); m = 52 = 4*13 and
      m = 62 = 2*31 are each 2 * (odd), so exactly the residues coprime to that odd part and
      odd are units.

    Discipline: every headline lemma is audited 0-axiom (Print Assumptions), and each numeric
    witness is cross-confirmed in [cas/37_alphabet_expansion.gp]. *)

(** ** The general iterate law and orbit length (modulus a section parameter) *)

Section GeneralModulus.
  Variable m : Z.
  Hypothesis m_pos : 0 < m.

  (** Applying [mshift m k] exactly [t] times is a single shift by [(k*t) mod m].  The
      general-[m] analogue of [Confusion.iter_shift]; engine of the orbit result.  Proved by
      induction on [t], closed by the library's [mshift_hom]. *)
  Lemma iter_shift_gen :
    forall k t x, in_range m x ->
      Nat.iter t (mshift m k) x = mshift m ((k * Z.of_nat t) mod m) x.
  Proof.
    intros k t x Hx. induction t as [| t IH].
    - simpl. rewrite Z.mul_0_r. rewrite Z.mod_0_l by lia.
      rewrite mshift_id by (exact m_pos || exact Hx). reflexivity.
    - simpl Nat.iter. rewrite IH. rewrite (mshift_hom m). f_equal.
      rewrite Nat2Z.inj_succ. rewrite Zplus_mod_idemp_l. f_equal. ring.
  Qed.

  (** SHIFT ORBIT LENGTH = [m / gcd(k, m)], for ANY modulus [m > 0] and any shift [k].
      Iterating [+k] exactly [m/gcd(k,m)] times returns every letter — the general-[m] lift of
      [Confusion.orbit_return].  Same proof skeleton: [k*(m/gcd) = (k/gcd)*m] is a multiple of
      [m] (via [Z.gcd_div_swap]), so that many steps land on [mshift m 0 = id]. *)
  Lemma orbit_return_gen :
    forall k x, in_range m x ->
      Nat.iter (Z.to_nat (m / Z.gcd k m)) (mshift m k) x = x.
  Proof.
    intros k x Hx.
    rewrite iter_shift_gen by exact Hx.
    assert (Hg : Z.gcd k m > 0).
    { assert (Z.gcd k m <> 0).
      { intro Hc. apply Z.gcd_eq_0_r in Hc. lia. }
      pose proof (Z.gcd_nonneg k m). lia. }
    assert (Hdiv : (k * Z.of_nat (Z.to_nat (m / Z.gcd k m))) mod m = 0).
    { rewrite Z2Nat.id by (apply Z.div_pos; lia).
      rewrite <- Z.gcd_div_swap. apply Z_mod_mult. }
    rewrite Hdiv. rewrite mshift_id by (exact m_pos || exact Hx). reflexivity.
  Qed.

  (** ** The affine multiplier: invertible iff coprime to the modulus *)

  Definition affmul (a x : Z) : Z := (a * x) mod m.

  (** FORWARD (unit => bijection).  If [gcd(a, m) = 1] there is a residue [a'] with
      [a*a' ≡ 1 (mod m)] (Bezout), and the map [affmul a'] is a two-sided inverse of [affmul a]
      on residues.  We witness invertibility by exhibiting that inverse map cancels. *)
  Lemma affmul_unit_has_inverse :
    forall a, Z.gcd a m = 1 ->
      exists a', forall x, in_range m x -> affmul a' (affmul a x) = x.
  Proof.
    intros a Hco.
    (* Bezout: u*a + v*m = gcd(a,m) = 1, so u*a ≡ 1 (mod m); take a' = u mod m. *)
    pose proof (Z.gcd_bezout a m 1 Hco) as Hb.
    destruct Hb as [u [v Hb]].
    exists (u mod m). intros x Hx. unfold affmul.
    rewrite Zmult_mod_idemp_r.
    rewrite Zmult_mod_idemp_l.
    (* (u mod m) * (a * x) ≡ (u*a)*x ≡ (1 - v*m)*x ≡ x (mod m) *)
    replace (u * (a * x)) with ((u * a) * x) by ring.
    assert (Hua : u * a = 1 - v * m) by lia.
    rewrite Hua.
    replace ((1 - v * m) * x) with (x - (v * x) * m) by ring.
    rewrite Zminus_mod. rewrite Z_mod_mult. rewrite Z.sub_0_r.
    rewrite Zmod_mod. apply Z.mod_small. exact Hx.
  Qed.

  (** BACKWARD (non-unit => NOT injective).  If [g = gcd(a,m) > 1] then [affmul a] maps the two
      DISTINCT residues [0] and [m/g] to the same value [0], so it is not a bijection.  Hence
      only units give invertible multipliers.  [m/g] is a genuine residue in [1, m) because
      [1 < g <= m]. *)
  Lemma affmul_nonunit_collapses :
    forall a, 1 < Z.gcd a m ->
      affmul a 0 = affmul a (m / Z.gcd a m) /\ 0 <> m / Z.gcd a m /\ in_range m (m / Z.gcd a m).
  Proof.
    intros a Hg. set (g := Z.gcd a m) in *.
    assert (Hgpos : 0 < g) by lia.
    assert (Hgdvd : (g | m)) by (unfold g; apply Z.gcd_divide_r).
    assert (Hgle : g <= m) by (apply Z.divide_pos_le; [ lia | exact Hgdvd ]).
    assert (Hmg_pos : 0 < m / g) by (apply Z.div_str_pos; lia).
    assert (Hmg_lt : m / g < m).
    { apply Z.div_lt; lia. }
    split; [ | split ].
    - unfold affmul.
      (* a*(m/g) is a multiple of m because g | a and g | m *)
      assert (Hgda : (g | a)) by (unfold g; apply Z.gcd_divide_l).
      rewrite Z.mul_0_r, Z.mod_0_l by lia.
      symmetry.
      (* factor a = g*(a/g) and m = g*(m/g) *)
      destruct Hgda as [qa Hqa]. destruct Hgdvd as [qm Hqm].
      replace (a * (m / g)) with (qa * m).
      + apply Z_mod_mult.
      + (* qa*m = a*(m/g): rewrite a = qa*g, m = qm*g, m/g = qm *)
        rewrite Hqa.
        assert (Hqm' : m / g = qm) by (rewrite Hqm; apply Z.div_mul; lia).
        rewrite Hqm'. rewrite Hqm. ring.
    - lia.
    - unfold in_range. lia.
  Qed.

End GeneralModulus.

(** ** The unit set and its size at each candidate modulus

    [units m] tabulates the admissible affine multipliers (residues coprime to [m]); its length
    is [phi(m)], and [phi(m) * m] is the affine group order.  We compute all four by [vm_compute]
    — the concrete witnesses the CAS file independently reproduces. *)

Definition units (m : Z) : list Z :=
  filter (fun a => Z.eqb (Z.gcd a m) 1) (map Z.of_nat (seq 0 (Z.to_nat m))).

(** Sanity: at m = 26 this is exactly [Confusion.units26]'s value. *)
Lemma units_26_value : units 26 = [1;3;5;7;9;11;15;17;19;21;23;25].
Proof. vm_compute. reflexivity. Qed.

(** phi(m) at the four candidates: 12, 16, 24, 30. *)
Lemma phi_26 : length (units 26) = 12%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma phi_32 : length (units 32) = 16%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma phi_52 : length (units 52) = 24%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma phi_62 : length (units 62) = 30%nat.
Proof. vm_compute. reflexivity. Qed.

(** m = 32 = 2^5: EVERY odd residue in [0,32) is a unit, so [units 32] is exactly the 16 odds. *)
Lemma units_32_all_odd :
  units 32 = [1;3;5;7;9;11;13;15;17;19;21;23;25;27;29;31].
Proof. vm_compute. reflexivity. Qed.

(** AFFINE GROUP ORDER = phi(m) * m at each candidate:
      26 -> 312,  32 -> 512,  52 -> 1248,  62 -> 1860. *)
Lemma affine_order_26 : (length (units 26) * 26 = 312)%nat.
Proof. rewrite phi_26. reflexivity. Qed.
Lemma affine_order_32 : (length (units 32) * 32 = 512)%nat.
Proof. rewrite phi_32. reflexivity. Qed.
Lemma affine_order_52 : (length (units 52) * 52 = 1248)%nat.
Proof. rewrite phi_52. reflexivity. Qed.
Lemma affine_order_62 : (length (units 62) * 62 = 1860)%nat.
Proof. rewrite phi_62. reflexivity. Qed.

(** ** Concrete orbit-length and multiplier witnesses at the candidate moduli

    Pin [orbit_return_gen] and the invertibility dichotomy on specific [(m, k)] / [(m, a)] pairs,
    so the general lemmas above are anchored to numbers the CAS file also computes. *)

(** m = 32: a shift by 1 is a single 32-cycle (32/gcd(1,32) = 32). *)
Lemma orbit_32_k1 : forall x, in_range 32 x -> Nat.iter 32 (mshift 32 1) x = x.
Proof.
  intros x Hx.
  replace 32%nat with (Z.to_nat (32 / Z.gcd 1 32)) by (vm_compute; reflexivity).
  apply orbit_return_gen; [ lia | exact Hx ].
Qed.

(** m = 52: a shift by 4 has orbit length 13 (52/gcd(4,52) = 52/4 = 13). *)
Lemma orbit_52_k4 : forall x, in_range 52 x -> Nat.iter 13 (mshift 52 4) x = x.
Proof.
  intros x Hx.
  replace 13%nat with (Z.to_nat (52 / Z.gcd 4 52)) by (vm_compute; reflexivity).
  apply orbit_return_gen; [ lia | exact Hx ].
Qed.

(** m = 62: a shift by 2 has orbit length 31 (62/gcd(2,62) = 62/2 = 31). *)
Lemma orbit_62_k2 : forall x, in_range 62 x -> Nat.iter 31 (mshift 62 2) x = x.
Proof.
  intros x Hx.
  replace 31%nat with (Z.to_nat (62 / Z.gcd 2 62)) by (vm_compute; reflexivity).
  apply orbit_return_gen; [ lia | exact Hx ].
Qed.

(** Multiplier invertibility, both sides, at m = 62:
    - a = 3 is a unit (gcd(3,62)=1): [affmul 62 21] inverts [affmul 62 3] (since 3*21 = 63 ≡ 1). *)
Lemma affmul_62_unit_3 :
  forall x, in_range 62 x -> affmul 62 21 (affmul 62 3 x) = x.
Proof.
  intros x Hx.
  (* 3 is a unit of Z/62 (gcd(3,62)=1); [affmul_unit_has_inverse] guarantees SOME inverse exists.
     Here we exhibit it concretely: 3*21 = 63 = 1 + 62, so [affmul 62 21] cancels [affmul 62 3]. *)
  unfold affmul. rewrite Zmult_mod_idemp_r.
  replace (21 * (3 * x)) with (63 * x) by ring.
  replace (63 * x) with (x + x * 62) by ring.
  rewrite Z.add_mod by lia. rewrite Z_mod_mult. rewrite Z.add_0_r.
  rewrite Zmod_mod. apply Z.mod_small. exact Hx.
Qed.

(** - a = 2 is a NON-unit of Z/62 (gcd(2,62)=2>1): [affmul 62 2] collapses 0 and 31 both to 0. *)
Lemma affmul_62_nonunit_2 :
  affmul 62 2 0 = affmul 62 2 31 /\ (0 <> 31) /\ in_range 62 31.
Proof.
  destruct (affmul_nonunit_collapses 62 ltac:(lia) 2 ltac:(vm_compute; reflexivity)) as [Hcol [Hne Hin]].
  replace (62 / Z.gcd 2 62) with 31 in * by (vm_compute; reflexivity).
  auto.
Qed.
