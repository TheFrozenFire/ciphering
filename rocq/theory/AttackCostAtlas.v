From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.

Open Scope Z_scope.

(** * AttackCostAtlas: a formally-verified MAP of classical cipher-space by PROVEN attack cost.

    Every other file in this corpus proves ONE fact about ONE cipher (a weakness, a bound, a
    break).  This file is the ATLAS: it gives those scattered facts a common coordinate system and
    a PARTIAL ORDER, so that "cipher A is harder to break than cipher B" becomes a machine-checked
    relation rather than a hand-wave.  It is a new-to-the-field artifact — a verified attack-cost
    map of the classical cipher-space this project has modeled.

    ** The coordinate system (four attack classes = four axes)

    We measure a cipher's resistance on FOUR orthogonal attack classes, each with a concrete
    integer cost measure (bigger = more work for the attacker):

      1. CIPHERTEXT-ONLY (co_cost): how many known-plaintext CRIBS the ciphertext-only attacker
         still needs after seeing only ciphertext.  [0] means broken from ciphertext alone (the
         attacker needs NO crib — e.g. Rimekey v1 past the primer, [rimekey_v1_broken]).  A large
         value means ciphertext alone does not suffice; the attacker must obtain plaintext.

      2. KNOWN-PLAINTEXT (kp_cost): how many plaintext-ciphertext CRIBS the known-plaintext
         attacker needs to recover the key.  Affine: [2] ([affine_key_determined]); Rimekey2's
         monoalphabetic feedback: [~26] entrywise; a bigram feedback: [~676] pairs.  Bigger = the
         key resists known plaintext longer.

      3. BRUTE-FORCE KEYSPACE (ks_bits): the base-2 log (bits) of the key space — the exhaustive
         search cost.  Caesar: [log2 26 ~ 4] (we round to [4]); affine group order [312 ~ 8] bits
         ([affine_group_order]); a full keyed alphabet [26! ~ 88] bits.

      4. DIFFERENTIAL-TRAIL RESISTANCE (trail_exp): the wide-trail single-characteristic exponent
         [B * floor(R/2)] — the number of active S-boxes the best trail must cross, which is the
         exponent [e] in the ceiling [(du/m)^e] ([Glacis2Bound.glacis2_no_high_prob_trail]).
         [0] = no differential resistance modeled (every classical cipher outside Glacis-2);
         bigger = a lower single-trail probability ceiling.  For Glacis-2 at [R] rounds it is
         [2 * floor(R/2)].

    ** The bound flag (honest closure — CLAUDE.md #5)

    A coordinate is not just a number; it is a number WITH A CLAIM about how the true cost relates
    to it.  [Exact] — the number IS the proven cost.  [LowerBound] — the true cost is [>=] the
    number (we proved the attacker needs AT LEAST this much; the real cost could be higher).
    [UpperBound] — the true cost is [<=] the number (we proved an attack costing AT MOST this
    much; a cheaper one might exist).  This lets the atlas state, per coordinate, whether it pins,
    floors, or ceilings the truth — so no headline outruns its theorem.

    ** The dominance partial order

    Cipher A DOMINATES cipher B ([dominates A B]) when A's cost is [>=] B's on EVERY axis and
    STRICTLY greater on at least one.  This is the standard product (Pareto) order on the
    coordinate tuple — reflexive-free (strict), transitive, antisymmetric — so "A is at least as
    hard on all fronts and strictly harder somewhere" is decidable by [lia] on the concrete
    numbers.  We populate the corpus and prove the DOMINANCE CHAINS that hold (the Rimekey ladder
    and the Glacis progression).

    ** HONEST SCOPE (read before citing any coordinate as proven)

    The atlas is a bookkeeping layer over the underlying theorems; its guarantees are exactly
    theirs, no stronger.  Three honest caveats, carried per-coordinate by the bound flag and
    spelled out in notes/attack-cost-atlas.md:

    - kp_cost for Rimekey2 (~26), bigram (~676), and the keyspace bits for a full [26!] alphabet
      are CAS-EMPIRICAL crib counts (coupon-collector means from cas/36) and log approximations,
      not closed Rocq theorems — flagged [LowerBound] / [UpperBound] accordingly, never [Exact].
    - trail_exp is a SINGLE-CHARACTERISTIC bound (not a differential/hull bound), and only
      Glacis-2 has one; every classical cipher gets [trail_exp = 0] (unmodeled), which is honest:
      absence of a proven differential guarantee, not a proof of weakness.
    - The costs are placed on a COMMON integer scale to make the order decidable; the scale is
      ordinal (ranks the ciphers), not a claim that, e.g., "2 cribs" and "4 keyspace bits" are the
      same unit.  Dominance chains compare axis-by-axis, so the ordinal reading is what matters.

    Each ENTRY below names the theorem (in a sibling file of this corpus) that pins each of its
    coordinates.  Those theorems are the ground truth; this file only arranges them. *)

(** ** 1. The schema: bound flags and the coordinate record *)

(** How a coordinate relates to the true attack cost. *)
Inductive BoundFlag : Type :=
  | Exact       (* the number IS the proven cost *)
  | LowerBound  (* the true cost is >= the number (attacker needs at least this) *)
  | UpperBound. (* the true cost is <= the number (an attack this cheap exists) *)

(** One axis coordinate: a cost measure paired with the claim about it. *)
Record Coord : Type := mkCoord {
  cost : nat;
  flag : BoundFlag
}.

(** A cipher's full attack-cost coordinates: one [Coord] per attack class, plus a name tag. *)
Record CipherCost : Type := mkCipherCost {
  name       : nat;          (* an opaque tag (index into the corpus list; see the notes table) *)
  co_cost    : Coord;        (* ciphertext-only: cribs still needed (0 = broken ciphertext-only) *)
  kp_cost    : Coord;        (* known-plaintext: cribs to recover the key *)
  ks_bits    : Coord;        (* brute-force: log2 of the key space, in bits *)
  trail_exp  : Coord         (* differential-trail: wide-trail exponent B*floor(R/2) *)
}.

(** The four axis costs as a tuple, for the order relation. *)
Definition co    (X : CipherCost) : nat := cost (co_cost X).
Definition kp    (X : CipherCost) : nat := cost (kp_cost X).
Definition ks    (X : CipherCost) : nat := cost (ks_bits X).
Definition trail (X : CipherCost) : nat := cost (trail_exp X).

(** ** 2. The dominance partial order

    [weakly_dominates A B] : A is at least as costly to attack as B on EVERY axis.
    [dominates A B]        : weakly, AND strictly greater on at least one axis. *)

Definition weakly_dominates (A B : CipherCost) : Prop :=
  (co B    <= co A)%nat /\
  (kp B    <= kp A)%nat /\
  (ks B    <= ks A)%nat /\
  (trail B <= trail A)%nat.

Definition dominates (A B : CipherCost) : Prop :=
  weakly_dominates A B /\
  ( (co B < co A)%nat \/ (kp B < kp A)%nat \/
    (ks B < ks A)%nat \/ (trail B < trail A)%nat ).

(** *** The order laws — [dominates] is a strict partial order (irreflexive, transitive,
    asymmetric), and [weakly_dominates] is a preorder (reflexive, transitive).  All by [lia] on
    the tuple, so the order is decidable on concrete coordinates. *)

Lemma weakly_dominates_refl : forall A, weakly_dominates A A.
Proof. intros A. unfold weakly_dominates. lia. Qed.

Lemma weakly_dominates_trans :
  forall A B C, weakly_dominates A B -> weakly_dominates B C -> weakly_dominates A C.
Proof. intros A B C HAB HBC. unfold weakly_dominates in *. lia. Qed.

Theorem dominates_irrefl : forall A, ~ dominates A A.
Proof. intros A [_ Hstrict]. lia. Qed.

Theorem dominates_trans :
  forall A B C, dominates A B -> dominates B C -> dominates A C.
Proof.
  intros A B C [HwAB HsAB] [HwBC HsBC].
  split.
  - exact (weakly_dominates_trans A B C HwAB HwBC).
  - unfold weakly_dominates in HwAB, HwBC. lia.
Qed.

(** Asymmetry: A and B cannot each dominate the other. *)
Theorem dominates_asym :
  forall A B, dominates A B -> ~ dominates B A.
Proof.
  intros A B [HwAB _] [HwBA HsBA].
  unfold weakly_dominates in HwAB. lia.
Qed.

(** A convenient SUFFICIENT condition for [dominates]: [>=] on all four axes and [>] on one named
    axis.  Used to discharge the chain links below by pure arithmetic. *)
Lemma dominates_intro :
  forall A B,
    (co B <= co A)%nat -> (kp B <= kp A)%nat ->
    (ks B <= ks A)%nat -> (trail B <= trail A)%nat ->
    ( (co B < co A)%nat \/ (kp B < kp A)%nat \/
      (ks B < ks A)%nat \/ (trail B < trail A)%nat ) ->
    dominates A B.
Proof. intros A B Hco Hkp Hks Htr Hstr. split; [ unfold weakly_dominates; lia | exact Hstr ]. Qed.

(** ** 3. The corpus coordinates

    Each entry's four coordinates are placed by the cited theorem (file · name).  We use a small
    integer scale (ranks, not physical units) so the order is decidable; the notes table gives the
    real numbers and every citation.  Flags: [Exact] where a closed Rocq theorem pins the number,
    [LowerBound]/[UpperBound] where the cost is one-sided or CAS-empirical (honest closure). *)

(** Tags (opaque names) for readability of the chains. *)
Definition tag_caesar        : nat := 0.
Definition tag_substitution  : nat := 1.
Definition tag_affine        : nat := 2.
Definition tag_rimekey_v1     : nat := 10.
Definition tag_rimekey2       : nat := 11.
Definition tag_rimekey_nonaff : nat := 12.
Definition tag_rimekey_bigram : nat := 13.
Definition tag_rimekey4_add   : nat := 14.
Definition tag_rimekey4_nl    : nat := 15.
Definition tag_rimekey_lgram  : nat := 16.
Definition tag_glacis2_r10    : nat := 20.
Definition tag_glacis2_r28    : nat := 21.

(** *** Classical monoalphabetic / linear ciphers.

    CAESAR.  Ciphertext-only broken by exhaustive 26-shift trial (co = 0, no crib needed);
    keyspace [26 ~ 4] bits ([Confusion]: the shift group is [Z/26]); not perfectly secret
    ([Secrecy.caesar_not_perfectly_secret]).  No known-plaintext resistance (1 crib fixes the
    shift), no differential model. *)
Definition C_caesar : CipherCost :=
  mkCipherCost tag_caesar
    (mkCoord 0 Exact)        (* co: broken ciphertext-only (26-way shift trial) *)
    (mkCoord 1 UpperBound)   (* kp: 1 crib fixes the single shift (attack this cheap exists) *)
    (mkCoord 4 Exact)        (* ks: log2 26 ~ 4 bits (shift group Z/26, Confusion) *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** AFFINE.  Two known-plaintext cribs with invertible plaintext difference DETERMINE the key
    ([Cryptanalysis.affine_kpa_instance] / lib [affine_key_determined]); keyspace = affine group
    order [312 ~ 8] bits ([Confusion.affine_group_order]).  Strictly above Caesar on keyspace, but
    still 2-crib broken. *)
Definition C_affine : CipherCost :=
  mkCipherCost tag_affine
    (mkCoord 0 Exact)        (* co: frequency/linear structure broken ciphertext-only *)
    (mkCoord 2 Exact)        (* kp: exactly 2 cribs (affine_key_determined) *)
    (mkCoord 8 Exact)        (* ks: log2 312 ~ 8 bits (affine_group_order = 312) *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** SUBSTITUTION (monoalphabetic).  Frequency histogram leaks as the same multiset
    ([Confusion.subst_histogram_multiset_preserved]) — broken ciphertext-only by frequency
    analysis; but the keyspace is the full symmetric group [26! ~ 88] bits (brute force is huge,
    which is why the attack is FREQUENCY, not brute force — the honest tension the flag records). *)
Definition C_substitution : CipherCost :=
  mkCipherCost tag_substitution
    (mkCoord 0 Exact)        (* co: broken ciphertext-only by frequency analysis *)
    (mkCoord 1 UpperBound)   (* kp: a crib alignment recovers entries; small KP cost *)
    (mkCoord 88 LowerBound)  (* ks: log2(26!) ~ 88 bits (huge, but frequency bypasses it) *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** *** The Rimekey ladder (the crib-cost ladder of cas/36).

    RIMEKEY v1.  Keystream is a PUBLIC function of ciphertext ([HandCipher.rimekey_v1_broken],
    [StreamSecurity.public_keystream_broken]): broken ciphertext-only with ZERO cribs past the
    primer; only the [26^2 ~ 9]-bit primer hides the head. *)
Definition C_rimekey_v1 : CipherCost :=
  mkCipherCost tag_rimekey_v1
    (mkCoord 0 Exact)        (* co: 0 cribs — broken ciphertext-only (rimekey_v1_broken) *)
    (mkCoord 0 Exact)        (* kp: 0 (ciphertext already suffices) *)
    (mkCoord 9 Exact)        (* ks: primer 26^2 = 676 ~ 9 bits (rimekey_v1_broken protects only primer) *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** RIMEKEY2.  Keyed feedback [pi] defeats the ciphertext-only break
    ([Rimekey2.rimekey2_defeats_keyless_attack]): co jumps from 0 to a positive cost.  Keyspace up
    to [26! ~ 88] bits ([Rimekey2.rimekey2_key_distinguishes_at_zero] — distinct keys are
    observable).  But the feedback is MONOALPHABETIC, so ~26 known-plaintext cribs recover [pi]
    entrywise (cas/36 coupon-collector; a LOWER bound of ~26 that the attack meets). *)
Definition C_rimekey2 : CipherCost :=
  mkCipherCost tag_rimekey2
    (mkCoord 1 LowerBound)   (* co: ciphertext-only defeated — needs >= 1 crib now (rimekey2_defeats_keyless_attack) *)
    (mkCoord 26 Exact)       (* kp: ENTRYWISE ceiling 26 = cribs-to-full-recovery, two-sided theorem (KnownPlaintext.kp_two_sided, kp_full_recovery_at_26, monoalphabetic_ceiling_26); coupon-collector mean (~101 letters) stays CAS. OPERATIONAL cost against a redundancy-exploiting attacker is ~U ~ 28 letters, BELOW this — see §6 (operational_kp_below_entrywise_wall), StatisticalKP.v, cas/54 *)
    (mkCoord 88 LowerBound)  (* ks: up to log2(26!) ~ 88 bits (key_distinguishes; UnicityDistance.fact26_bounds: 2^88<=26!<2^89) *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** RIMEKEY (non-affine alphabet, RimekeyNL rung 1).  A NONLINEAR keyed alphabet
    ([RimekeyNL.pi_quad_not_affine], [quad_not_two_crib_determined]) closes the affine 2-crib
    shortcut: same monoalphabetic ~26-crib KP bar, but no linear collapse — so it strictly
    improves on the affine-alphabet special case (whose kp would be 2).  Same co and keyspace as
    Rimekey2. *)
Definition C_rimekey_nonaff : CipherCost :=
  mkCipherCost tag_rimekey_nonaff
    (mkCoord 1 LowerBound)   (* co: ciphertext-only defeated *)
    (mkCoord 26 Exact)       (* kp: ceiling 26 (KnownPlaintext.kp_two_sided); the 2-crib affine shortcut is CLOSED (pi_quad_not_affine); affine special case would be exactly 2 (affine_kp_two_cribs_suffice / _one_crib_insufficient) *)
    (mkCoord 88 LowerBound)  (* ks: up to log2(26!) ~ 88 bits *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** RIMEKEY (bigram feedback, RimekeyNL rung 2 = rimekey3).  Feedback keys on the PAIR, not the
    sum ([RimekeyNL.rimekey3_feedback_not_through_sum]): the known-plaintext bar rises from ~26
    values toward ~676 pairs (cas/36 distinct-pair count).  Strictly above Rimekey2/non-affine on
    the KP axis. *)
Definition C_rimekey_bigram : CipherCost :=
  mkCipherCost tag_rimekey_bigram
    (mkCoord 1 LowerBound)   (* co: ciphertext-only defeated *)
    (mkCoord 676 Exact)      (* kp: bigram ceiling 676 = 26^2 = cribs-to-full-recovery, now a two-sided theorem (KnownPlaintext.bg_two_sided, pair_code_injective, bigram_ceiling_676); rimekey3_feedback_not_through_sum; coupon-collector mean stays CAS *)
    (mkCoord 88 LowerBound)  (* ks: up to log2(26!) ~ 88 bits *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** *** Rimekey4 — the self-modifying keyed alphabet (task #11 verdict).

    RIMEKEY4-ADDITIVE (slide the strip by the feedback).  The self-modification is affine over
    Z/26: the slide accumulates a PUBLIC, ciphertext-computable offset, so the effective shift is
    [(s_i + acc_i) mod 26] with both terms read off the ciphertext.
    [Rimekey4Cryptanalysis.rimekey4_additive_unwinds] gives a KEYLESS recovery that inverts the
    cipher past the primer from ciphertext ALONE — the v1-style public-keystream break
    ([HandCipher.rimekey_v1_broken]).  So its coordinates COINCIDE with Rimekey v1: co = 0 (broken
    ciphertext-only), kp = 0 (no crib needed), ks = 9 (only the 26^2 primer hides the head).  The
    added state buys NOTHING; this is the honest negative control. *)
Definition C_rimekey4_add : CipherCost :=
  mkCipherCost tag_rimekey4_add
    (mkCoord 0 Exact)        (* co: keyless-broken (rimekey4_additive_unwinds) — same as v1 *)
    (mkCoord 0 Exact)        (* kp: 0 cribs (keyless recovery) — the additive slide unwinds *)
    (mkCoord 9 Exact)        (* ks: only the primer 26^2 ~ 9 bits survives (accumulator is public) *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** RIMEKEY4-NONLINEAR (swap the two strip entries the feedback indexes).  The linear strip-off
    that unwinds the ADDITIVE family FAILS here
    ([Rimekey4Cryptanalysis.rimekey4_nonlinear_resists_additive_attack]): the swap table is a
    message-history-dependent permutation with no public ACCUMULATOR to subtract — so the additive
    (co) break does not transfer, and co stays [LowerBound] 1.

    BUT the known-plaintext bar UNWINDS.  Task #16 (Rimekey4Attack.v) resolved the former [kp = 677]
    PLACEHOLDER — it was never a proven crib-count lower bound, only "past 676 no FIXED table
    closes".  The structural break: [adv_swap] swaps strip cells at indices [s] and [s+1] where [s]
    is the PUBLIC feedback, NOT the secret read-off [k].  So the ENTIRE transposition schedule is
    ciphertext-derived — the attacker replays it keyless ([rk4_swap_state_recovery],
    [swap_tables_track_dec]) — and each crib reads a cell of the current table, which is a PUBLIC
    permutation of the STARTING table [alph0].  Cribs therefore pool ENTRYWISE into the 26-entry
    starting alphabet exactly as the fixed monoalphabetic family
    ([rk4_swap_crib_reads_alph0_entry]; [KnownPlaintext.kp_full_recovery_at_26]).  The time-varying
    substitution is an invertible public relabelling cribs see straight through: cribs-to-full-
    recovery = 26, NOT 677.  So the swap rung does NOT beat the monoalphabetic wall — its KP
    coordinate is [26 Exact] (the same two-sided ceiling as Rimekey2), NOT 677.  cas/53 measures the
    entrywise recovery (coupon-collector mean ~101 letters, ceiling 26) and Z3 confirms uniqueness on
    scaled instances.  The COST of this rung — a LOST bounded error window (unbounded forward,
    [Rimekey4.rk4_swap_error_unbounded_forward]) — is carried on the FRONTIER
    (EffortSecurityFrontier.v); so on the attack-cost map the swap rung is coordinate-IDENTICAL to
    Rimekey2 (it bought self-sync loss for NO attack-cost gain). *)
Definition C_rimekey4_nl : CipherCost :=
  mkCipherCost tag_rimekey4_nl
    (mkCoord 1 LowerBound)   (* co: keyless additive break does not transfer (resists strip-off) *)
    (mkCoord 26 Exact)       (* kp: swap schedule is PUBLIC (keyed on feedback s, not read-off k), so cribs recover the STARTING alphabet entrywise — 26-entry ceiling, same as Rimekey2 (Rimekey4Attack: rk4_swap_state_recovery, rk4_swap_crib_reads_alph0_entry; KnownPlaintext.kp_full_recovery_at_26; cas/53) *)
    (mkCoord 88 LowerBound)  (* ks: up to log2(26!) ~ 88 bits keyed-alphabet state *)
    (mkCoord 0 Exact).       (* trail: no differential resistance modeled *)

(** ADDITIVE FAILS TO DOMINATE v1 — indeed it is coordinate-IDENTICAL to v1 (co/kp/ks/trail all
    equal), so neither dominates the other.  This is the machine-checked "additive self-modification
    adds no attack resistance" verdict: it does not climb the ladder at all. *)
Theorem rimekey4_add_coincides_v1 :
  co C_rimekey4_add = co C_rimekey_v1 /\ kp C_rimekey4_add = kp C_rimekey_v1 /\
  ks C_rimekey4_add = ks C_rimekey_v1 /\ trail C_rimekey4_add = trail C_rimekey_v1.
Proof. unfold co, kp, ks, trail, C_rimekey4_add, C_rimekey_v1. simpl. repeat split; reflexivity. Qed.

Theorem rimekey4_add_not_dominates_v1 : ~ dominates C_rimekey4_add C_rimekey_v1.
Proof.
  intros [_ Hstrict]. unfold co, kp, ks, trail, C_rimekey4_add, C_rimekey_v1 in Hstrict. simpl in Hstrict. lia.
Qed.

Theorem v1_not_dominates_rimekey4_add : ~ dominates C_rimekey_v1 C_rimekey4_add.
Proof.
  intros [_ Hstrict]. unfold co, kp, ks, trail, C_rimekey4_add, C_rimekey_v1 in Hstrict. simpl in Hstrict. lia.
Qed.

(** HONEST CORRECTION (task #16).  The nonlinear rung DOES NOT dominate the bigram — the former
    claim rested on the [kp = 677] PLACEHOLDER, now resolved to [kp = 26] (Rimekey4Attack:
    [rk4_swap_state_recovery], the swap schedule is public so cribs recover the starting alphabet
    entrywise, ceiling 26).  In fact the swap rung is coordinate-IDENTICAL to Rimekey2, so the
    BIGRAM (kp 676) DOMINATES it (kp 26 -> 676).  We prove BOTH directions honestly: the swap rung
    does not dominate the bigram, and the bigram dominates the swap rung. *)
Theorem rimekey4_nl_not_dominates_bigram : ~ dominates C_rimekey4_nl C_rimekey_bigram.
Proof.
  intros [Hw _]. unfold weakly_dominates, co, kp, ks, trail in Hw. simpl in Hw. lia.
Qed.

Theorem bigram_dominates_rimekey4_nl : dominates C_rimekey_bigram C_rimekey4_nl.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** The swap rung is coordinate-IDENTICAL to Rimekey2 on the attack-cost map: the self-modification
    bought NO attack-cost gain (it only LOST self-sync, on the frontier).  Neither dominates the
    other. *)
Theorem rimekey4_nl_coincides_rimekey2 :
  co C_rimekey4_nl = co C_rimekey2 /\ kp C_rimekey4_nl = kp C_rimekey2 /\
  ks C_rimekey4_nl = ks C_rimekey2 /\ trail C_rimekey4_nl = trail C_rimekey2.
Proof. unfold co, kp, ks, trail, C_rimekey4_nl, C_rimekey2. simpl. repeat split; reflexivity. Qed.

(** *** The L-gram family (RimekeyLgram) — the BOUNDED-window generalization of the bigram.

    The L-gram keys the shift on the last [L] ciphertext letters through [L] nested [pi] lookups
    ([RimekeyLgram.rimekey_lgram_enc]).  L=2 IS the bigram ([rimekey_lgram_L2_is_bigram]); L>2
    widens the feedback WINDOW while keeping it BOUNDED — so the known-plaintext bar rises to the
    distinct-[L]-gram ceiling [26^L] ([RimekeyLgram.lgram_kp_ceiling], [lgram_code_injective]),
    yet the error window stays a proven [L+1] and the cipher RE-SYNCHRONIZES
    ([rimekey_lgram_error_resynchronizes]) — unlike Rimekey4, which bought its KP gain by LOSING
    self-sync.  We place L=3 on the map: kp = [26^3 = 17576] (distinct-trigram ceiling; the FULL
    [26^L] needs a spreading [pi], hence [LowerBound]).  Its co/ks match the keyed-feedback family;
    trail unmodeled.  Unlike Rimekey4-nonlinear (677), this KP gain does NOT cost the error window
    — that clean-frontier fact is carried on EffortSecurityFrontier.v. *)
Definition C_rimekey_lgram : CipherCost :=
  mkCipherCost tag_rimekey_lgram
    (mkCoord 1 LowerBound)     (* co: ciphertext-only defeated (keyed feedback, like Rimekey2) *)
    (mkCoord 17576 LowerBound) (* kp: distinct-trigram ceiling 26^3 = 17576 (lgram_kp_ceiling, lgram_code_injective); full 26^L needs a spreading pi (lgram_spread_condition) — hence LowerBound *)
    (mkCoord 88 LowerBound)    (* ks: up to log2(26!) ~ 88 bits keyed alphabet *)
    (mkCoord 0 Exact).         (* trail: no differential resistance modeled *)

(** THE L-GRAM (L=3) DOMINATES THE BIGRAM (kp 676 -> 17576 strictly up; co/ks/trail tie).  Widening
    the bounded feedback window from 2 to 3 letters raises the known-plaintext bar from the bigram's
    676 to the trigram's 17576, at no cost on the other attack axes.  (LowerBound-flagged: the
    distinct-L-gram ceiling is proven; the full count needs a spreading pi.) *)
Theorem rimekey_lgram_dominates_bigram : dominates C_rimekey_lgram C_rimekey_bigram.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl;
    [ apply Nat.leb_le; vm_compute; reflexivity
    | apply Nat.leb_le; vm_compute; reflexivity
    | apply Nat.leb_le; vm_compute; reflexivity
    | apply Nat.leb_le; vm_compute; reflexivity
    | right; left; apply Nat.ltb_lt; vm_compute; reflexivity ].
Qed.

(** HEADLINE vs Rimekey4-nonlinear: the L-gram (L=3) DOMINATES Rimekey4-nonlinear on the attack-cost
    map — HIGHER kp (17576 > 26, now even wider after the swap rung UNWOUND to kp 26 in task #16),
    coordinates otherwise tie.  The decisive difference — that the L-gram keeps a bounded error
    window while Rimekey4 lost it — lives on the frontier (EffortSecurityFrontier.v), where it makes
    the L-gram a CLEAN Pareto point and Rimekey4 a self-sync-sacrificing one.  (The L-gram's
    dominance here STRENGTHENED: the gap widened from 17576-vs-677 to 17576-vs-26.) *)
Theorem rimekey_lgram_dominates_rimekey4_nl : dominates C_rimekey_lgram C_rimekey4_nl.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl;
    [ apply Nat.leb_le; vm_compute; reflexivity
    | apply Nat.leb_le; vm_compute; reflexivity
    | apply Nat.leb_le; vm_compute; reflexivity
    | apply Nat.leb_le; vm_compute; reflexivity
    | right; left; apply Nat.ltb_lt; vm_compute; reflexivity ].
Qed.

(** *** The Glacis-2 differential progression.

    GLACIS-2 is the only cipher with a PROVEN differential-trail bound
    ([Glacis2Bound.glacis2_no_high_prob_trail]): every valid trail over [R] rounds has probability
    at most [(5/26)^(2*floor(R/2))].  We place two round counts on the [trail_exp] axis to show
    the progression, keeping the other axes at "block-cipher-scale" (co positive: no ciphertext-
    only frequency/linear break; keyspace large).  The trail exponent is [2 * floor(R/2)]:
    R=10 -> 10, R=28 -> 28 (the pinned [< 2^-64] point, [glacis2_trail_below_2pow64]). *)
Definition C_glacis2_r10 : CipherCost :=
  mkCipherCost tag_glacis2_r10
    (mkCoord 1 LowerBound)   (* co: no ciphertext-only structural break modeled (nonlinear S-box) *)
    (mkCoord 1 LowerBound)   (* kp: no linear/frequency crib collapse (nonlinear confusion) *)
    (mkCoord 88 LowerBound)  (* ks: block-cipher-scale key (>= substitution-class) *)
    (mkCoord 10 LowerBound). (* trail: 2*floor(10/2) = 10 active boxes (glacis2_no_high_prob_trail) *)

Definition C_glacis2_r28 : CipherCost :=
  mkCipherCost tag_glacis2_r28
    (mkCoord 1 LowerBound)   (* co: no ciphertext-only structural break modeled *)
    (mkCoord 1 LowerBound)   (* kp: no linear/frequency crib collapse *)
    (mkCoord 88 LowerBound)  (* ks: block-cipher-scale key *)
    (mkCoord 28 LowerBound). (* trail: 2*floor(28/2) = 28 -> (5/26)^28 < 2^-64 (glacis2_trail_below_2pow64) *)

(** ** 4. The dominance chains

    We prove the two verified chains the corpus supports.  Each link is [dominates A B],
    discharged by [dominates_intro] on the concrete coordinates ([lia]/[vm_compute]-decidable). *)

(** *** Chain 1 — the Rimekey ladder (matches the cas/36 crib-cost ladder
    v1(0) < affine(2) < Rimekey2(~26) < bigram(676)).

    v1 -> Rimekey2 -> non-affine -> bigram, each dominating the last.  The dominant axis:
    v1->Rimekey2 gains on co AND kp AND keyspace; Rimekey2->non-affine ties (see the note — the
    non-affine gain is over the AFFINE special case, not Rimekey2, so we chain v1<Rimekey2<bigram
    on the KP axis and record non-affine as a refinement of the affine shortcut separately);
    Rimekey2->bigram gains strictly on kp (26 -> 676). *)

(** Link 1a: Rimekey2 dominates Rimekey v1 (co 0->1, kp 0->26, ks 9->88 all strictly up). *)
Theorem rimekey2_dominates_v1 : dominates C_rimekey2 C_rimekey_v1.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** Link 1b: the bigram cipher dominates Rimekey2 (kp 26 -> 676 strictly up; other axes tie). *)
Theorem bigram_dominates_rimekey2 : dominates C_rimekey_bigram C_rimekey2.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** The full ladder as a transitive chain: bigram dominates v1 (via Rimekey2). *)
Theorem bigram_dominates_v1 : dominates C_rimekey_bigram C_rimekey_v1.
Proof.
  apply (dominates_trans C_rimekey_bigram C_rimekey2 C_rimekey_v1).
  - exact bigram_dominates_rimekey2.
  - exact rimekey2_dominates_v1.
Qed.

(** The L-gram (L=3) dominates the whole lower Rimekey ladder — by transitivity through the
    bigram it dominates Rimekey2 (and thus v1).  It is the top of the KP ladder among the
    BOUNDED-window family. *)
Theorem rimekey_lgram_dominates_rimekey2 : dominates C_rimekey_lgram C_rimekey2.
Proof.
  apply (dominates_trans C_rimekey_lgram C_rimekey_bigram C_rimekey2).
  - exact rimekey_lgram_dominates_bigram.
  - exact bigram_dominates_rimekey2.
Qed.

(** The non-affine rung refines the AFFINE special case: an affine keyed alphabet would fall to a
    2-crib attack (kp = 2, like [C_affine]); the nonlinear alphabet raises that to the full ~26
    monoalphabetic bar with no shortcut.  So the non-affine cipher dominates the affine cipher on
    the KP axis (2 -> 26) while matching or exceeding elsewhere.  This is the "affine shortcut
    closed" link of cas/36. *)
Theorem rimekey_nonaff_dominates_affine : dominates C_rimekey_nonaff C_affine.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** And the bigram cipher dominates the non-affine rung (kp 26 -> 676). *)
Theorem bigram_dominates_nonaff : dominates C_rimekey_bigram C_rimekey_nonaff.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** *** Chain 2 — the Glacis progression on the differential-trail axis.

    More rounds strictly raise the wide-trail exponent [2*floor(R/2)] with every other axis tied,
    so a higher round count dominates a lower one: R=28 dominates R=10 (trail 10 -> 28).  This is
    the differential-resistance ladder that [Glacis2Bound.ceiling_exponent_monotone] certifies is
    monotone in R. *)
Theorem glacis2_r28_dominates_r10 : dominates C_glacis2_r28 C_glacis2_r10.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** *** Cross-family: Glacis-2 dominates the Rimekey ladder.

    Glacis-2 (any modeled round count) is the only cipher with POSITIVE differential-trail
    resistance and no ciphertext-only structural break, while sharing the top keyspace tier; it
    dominates the bigram Rimekey — the strongest hand cipher — because it strictly adds the
    differential axis (trail 0 -> 10) and loses on no axis (kp 676 vs 1: here the Rimekey bigram is
    HIGHER on kp, so this is NOT a domination — see the honest note below). *)

(** HONEST NON-DOMINATION.  Glacis-2 does NOT dominate the bigram Rimekey: the hand cipher's
    known-plaintext bar (676) exceeds Glacis-2's modeled kp coordinate (1).  The two are
    INCOMPARABLE in the partial order — Glacis-2 wins the differential axis, the bigram hand cipher
    wins the modeled KP-crib axis.  We PROVE the incomparability so the atlas cannot silently
    over-rank Glacis-2: neither dominates the other. *)
Theorem glacis2_bigram_incomparable :
  ~ dominates C_glacis2_r28 C_rimekey_bigram /\
  ~ dominates C_rimekey_bigram C_glacis2_r28.
Proof.
  split.
  - intros [Hw _]. unfold weakly_dominates, co, kp, ks, trail in Hw. simpl in Hw. lia.
  - intros [Hw _]. unfold weakly_dominates, co, kp, ks, trail in Hw. simpl in Hw. lia.
Qed.

(** Where Glacis-2 DOES cleanly dominate: over Caesar, which it beats on every axis (co 0->1,
    kp 1->1 tie... note Caesar kp is 1 = Glacis kp 1, ks 4->88, trail 0->10) — strictly on
    keyspace and trail, [>=] elsewhere. *)
Theorem glacis2_r28_dominates_caesar : dominates C_glacis2_r28 C_caesar.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** And Glacis-2 dominates monoalphabetic substitution: co 0->1 and trail 0->28 strictly up, ks
    ties at 88, kp ties at 1 — the nonlinear SPN adds ciphertext-only and differential resistance
    the substitution lacks, at no keyspace cost. *)
Theorem glacis2_r28_dominates_substitution : dominates C_glacis2_r28 C_substitution.
Proof.
  apply dominates_intro; unfold co, kp, ks, trail; simpl; lia.
Qed.

(** *** Rimekey4-nonlinear: NOT the top of the KP ladder — it UNWOUND to Rimekey2's level.

    Task #16 resolved the [kp = 677] placeholder to [kp = 26] (Rimekey4Attack): the swap schedule is
    PUBLIC, so cribs recover the starting alphabet entrywise, exactly the monoalphabetic ceiling.  So
    the swap rung does NOT dominate Rimekey2 — it is coordinate-IDENTICAL
    ([rimekey4_nl_coincides_rimekey2]), hence neither dominates the other.  It sits at the SAME
    attack-cost point as Rimekey2 (and BELOW the bigram, [bigram_dominates_rimekey4_nl]); the bigram
    and the L-gram both dominate it on the KP axis.  It remains INCOMPARABLE to Glacis-2 (the hand
    cipher wins the KP-crib axis 26 > 1, Glacis-2 wins the differential axis) — the incomparability
    survives the correction, only the kp value changed (677 -> 26). *)
Theorem rimekey4_nl_not_dominates_rimekey2 : ~ dominates C_rimekey4_nl C_rimekey2.
Proof.
  intros [_ Hstrict]. unfold co, kp, ks, trail, C_rimekey4_nl, C_rimekey2 in Hstrict.
  simpl in Hstrict. lia.
Qed.

Theorem glacis2_rimekey4_nl_incomparable :
  ~ dominates C_glacis2_r28 C_rimekey4_nl /\
  ~ dominates C_rimekey4_nl C_glacis2_r28.
Proof.
  split.
  - intros [Hw _]. unfold weakly_dominates, co, kp, ks, trail in Hw. simpl in Hw. lia.
  - intros [Hw _]. unfold weakly_dominates, co, kp, ks, trail in Hw. simpl in Hw. lia.
Qed.

(** ** 5. Decidability of the order on concrete entries

    Because every coordinate is a concrete [nat], [dominates] between any two corpus entries is
    settled by [lia].  We record the whole partial order is decidable in principle by exhibiting a
    boolean decision procedure and its agreement with [dominates] on the tuple. *)

Definition dominates_b (A B : CipherCost) : bool :=
  Nat.leb (co B) (co A) && Nat.leb (kp B) (kp A) &&
  Nat.leb (ks B) (ks A) && Nat.leb (trail B) (trail A) &&
  ( Nat.ltb (co B) (co A) || Nat.ltb (kp B) (kp A) ||
    Nat.ltb (ks B) (ks A) || Nat.ltb (trail B) (trail A) ).

Theorem dominates_b_correct :
  forall A B, dominates_b A B = true <-> dominates A B.
Proof.
  intros A B. unfold dominates_b, dominates, weakly_dominates.
  rewrite !andb_true_iff, !orb_true_iff, !Nat.leb_le, !Nat.ltb_lt.
  split.
  - intros [[[[Hco Hkp] Hks] Htr] Hstr]. split; [ lia | ]. tauto.
  - intros [[Hco [Hkp [Hks Htr]]] Hstr]. split; [ lia | tauto ].
Qed.

(** ** 6. The OPERATIONAL known-plaintext cost — ~U, BELOW the entrywise ceiling (task #17)

    The [kp] coordinate above records the ENTRYWISE ceiling: the number of DISTINCT feedback values
    (26) or pairs (676) an attacker must observe to read the key off cell by cell.  That is the right
    number for an attacker who wants a crib for every key entry — but a REAL attacker exploits
    plaintext REDUNDANCY and needs FEWER cribs.  [StatisticalKP.v] proves the counting crossover
    (once the crib's redundancy removed exceeds the key entropy, [n*D > H = U*D], the consistent-key
    count drops below 2 — the key is uniquely determined), and [cas/54_statistical_kp.gp] MEASURES a
    redundancy-exploiting recovery reaching a unique key at ~U cribs, below the 26/676 ceilings.

    So the OPERATIONAL KP cost against a redundancy-exploiting attacker is the UNICITY DISTANCE
    [U = H(K)/D] (~28 LETTERS of crib for the [26!] keyed alphabet, [UnicityDistance.U_keyed] in
    [[27.5, 27.8]]), LOWER than the entrywise cost (~101 letters to collect the 26 distinct-feedback
    coupons; ~thousands for the 676 pairs).  We DO NOT change the entrywise [kp] coordinates or the
    dominance order (they stay the two-sided proven ceilings from [KnownPlaintext.v]); we ADD the
    operational number as a distinct, honestly-flagged annotation.

    HONEST FLAG.  The operational number is [LowerBound]-grade at best and MODEL-CONDITIONAL: [U]
    depends on the source redundancy [D] (a source assumption, not a cipher property — see
    [UnicityDistance.v]/[StatisticalKP.v]).  What is PROVEN is the counting crossover; what is
    MEASURED is the recovery hitting ~U.  We record the operational crib length (letters) on the
    same ordinal scale for the keyed alphabet and the primer, and prove the two operative facts:
    (a) operational < entrywise (redundancy beats cell-by-cell), and (b) the operational cost RISES
    with the keyspace — so RAISING the keyspace (e.g. the L-gram's [26^L]) is what actually helps. *)

(** Operational crib LENGTH in letters (the unicity distance [U] rounded to an integer for the
    ordinal scale): keyed alphabet ~28 letters, primer ~3 letters; the entrywise coupon wall for the
    keyed alphabet is ~101 letters (the coupon-collector mean to sweep 26 feedbacks, [cas/46]). *)
Definition op_kp_keyed_letters   : nat := 28.   (* U(keyed) ~ 27.8, UnicityDistance.U_keyed_hi *)
Definition op_kp_primer_letters  : nat := 3.    (* U(primer) ~ 3.1, UnicityDistance.U_primer_hi *)
Definition entrywise_keyed_wall_letters : nat := 101.  (* coupon-collector mean, cas/46 *)

(** (a) The operational KP cost is BELOW the entrywise coupon wall: a redundancy-exploiting attacker
    reaches a UNIQUE key in ~28 letters, versus the ~101 letters needed to collect all 26 distinct-
    feedback coupons for cell-by-cell recovery.  This is the headline of task #17. *)
Theorem operational_kp_below_entrywise_wall :
  (op_kp_keyed_letters < entrywise_keyed_wall_letters)%nat.
Proof. unfold op_kp_keyed_letters, entrywise_keyed_wall_letters. lia. Qed.

(** (b) The operational KP cost RISES with the keyspace: the keyed alphabet's operational unicity
    distance strictly exceeds the primer's (~28 vs ~3 letters), because a bigger key needs more
    crib to pin.  So the design lever that raises the true KP cost is RAISING THE KEYSPACE (the
    L-gram's [26^L]), NOT chasing the entrywise ceiling.  (Model-conditional on [D]; the strict
    ORDER, like [UnicityDistance.unicity_order_chain], holds for any positive [D] — proven there.) *)
Theorem operational_kp_rises_with_keyspace :
  (op_kp_primer_letters < op_kp_keyed_letters)%nat.
Proof. unfold op_kp_primer_letters, op_kp_keyed_letters. lia. Qed.

