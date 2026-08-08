From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import QArith Qminmax.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.UnicityDistance.

Open Scope Z_scope.

(** * StatisticalKP: the OPERATIONAL known-plaintext cost — a redundancy-exploiting attacker
      reaches a UNIQUE key at ~U cribs, BELOW the entrywise 26/676 ceiling.

    [KnownPlaintext.v] measures the ENTRYWISE crib cost: an attacker who wants a crib for EVERY key
    entry needs to observe every distinct feedback value (the 26 monoalphabetic ceiling) or every
    distinct pair (the 676 bigram ceiling).  That is a coupon-collector wall — it counts how many
    DISTINCT probes are needed to read the key off cell by cell, ignoring the plaintext's structure.

    A REAL attacker does better.  Natural-language plaintext is REDUNDANT: only a vanishing fraction
    of the [26^n] length-[n] strings are valid English.  So a candidate key is not merely "does it
    reproduce the observed key cells" but "does it decrypt the WHOLE ciphertext to VALID plaintext".
    That is a far stronger filter, and it kills spurious keys long before every cell is individually
    cribbed.  [UnicityDistance.v] PREDICTS the crossover: the key becomes information-theoretically
    unique once the crib length exceeds the unicity distance [U = H(K)/D].  This file CONNECTS that
    prediction to a recovery — it turns the Shannon unicity heuristic into a COUNTING theorem and
    (in [cas/54_statistical_kp.gp]) MEASURES a redundancy-exploiting recovery hitting ~U.

    ** WHAT IS PROVEN vs WHAT IS MODELED (honest closure, CLAUDE.md #5)

    - PROVEN (this file, 0-axiom): the SPURIOUS-KEY COUNTING BOUND and its pigeonhole corollary.
      Under a STATED source-redundancy bound (the number of source-valid length-[n] plaintexts is
      [<= 2^(n*(A - D))], with [A = log2 26] the absolute per-symbol entropy and [D] the redundancy),
      the expected number of SPURIOUS keys consistent with a length-[n] ciphertext is
      [<= 2^(H - n*D)].  Once [n*D > H] — i.e. [n > U = H/D] — this is [< 1], so at most the ONE true
      key survives: the key is UNIQUELY DETERMINED.  This is Shannon's unicity argument, made a
      closed integer/exponent theorem: [spurious_bound], [unique_beyond_unicity].

    - MODELED, NOT a cipher theorem: the redundancy [D] itself.  As in [UnicityDistance.v], [D] is a
      property of the message SOURCE (English), not of the cipher — no cipher theorem can pin it.  We
      carry it as an explicit parameter and every conclusion is conditioned on the source bound
      [Hsrc : #(source-valid length-n plaintexts) <= 2^(n*(A-D))].  The theorem is EXACTLY as strong
      as that assumption; we do NOT claim the language-model recovery as a Rocq theorem.

    - MEASURED (cas/54, NOT proven here): that an actual redundancy-exploiting / frequency-matching
      recovery against Rimekey2 (keyed alphabet) and the bigram reaches a UNIQUE key at ~U cribs,
      well below the 26 / 676 entrywise ceilings.  The Rocq layer proves the COUNTING crossover; the
      CAS layer confirms a concrete attack realizes it.

    So the operational KP cost against a redundancy-exploiting attacker is ~U, LOWER than the
    entrywise ceiling — and since [U = H(K)/D] rises with the keyspace, RAISING the keyspace (the
    L-gram's [26^L]) is what actually helps.  The atlas records both (see the operational annotation
    in [AttackCostAtlas.v]). *)

(** ** 1. The counting model: keys, ciphertexts, source-valid plaintexts

    We reason at the level of COUNTS (cardinalities), the right granularity for Shannon's argument;
    the counts are grounded in the same proven keyspaces and the same [A = log2 26] absolute entropy
    used in [UnicityDistance.v], both bracketed by integer powers of two.  Nothing here takes a real
    logarithm — every quantity is an integer bit-count [H] (proven bracket) or [n], and the
    inequalities are between integer powers of two.

    The abstract setup for a length-[n] known-plaintext attack on a deterministic cipher with a
    UNIFORM key space of [2^H] keys over the alphabet [Z/26]:

    - [Kbits H]      : the key space has [2^H] keys (H = key entropy in bits, an integer bracket).
    - [Cspace n]     : the ciphertext space over length-[n] strings has [2^(n*A)] points, [A = log2 26]
                       (we use the absolute per-symbol entropy [A]; [26 <= 2^A], and we bracket [A=5]
                       so [26 < 2^5], honest for the counting inequality).
    - [Ssrc D n]     : the source emits at most [2^(n*(A - D))] valid length-[n] plaintexts — the
                       STATED redundancy bound ([D] bits/symbol of redundancy remove [n*D] bits from
                       the [n*A] absolute).  This is the modeling input.

    A key [k] is CONSISTENT with an observed ciphertext [c] when decrypting [c] under [k] yields a
    SOURCE-VALID plaintext.  The true key is always consistent.  A SPURIOUS key is any OTHER
    consistent key.  Shannon: expected #spurious [<= |K| * P(random decryption is source-valid)]
    [= 2^H * (2^(n(A-D)) / 2^(nA)) = 2^(H - nD)]. *)

(** The absolute per-symbol entropy exponent: an integer [A] with [26 <= 2^A].  For [A = 5],
    [2^5 = 32 >= 26], so a length-[n] ciphertext lands in a space of at most [2^(n*A)] points that we
    can compare against powers of two.  (We only need [26 <= 2^A] for the counting inequality; the
    canonical [log2 26 ~ 4.7] sits just below [A = 5], the honest integer ceiling.) *)
Definition A_bits : Z := 5.

Theorem alphabet_fits_A : 26 <= 2 ^ A_bits.
Proof. unfold A_bits. vm_compute. discriminate. Qed.

(** ** 2. The spurious-key counting bound (PROVEN)

    Cardinalities as concrete integers.  [Hkey] = key entropy bits, [n] = crib length, [D] =
    redundancy bits/symbol (all [Z]; [D] may be fractional in reality, we take the integer count
    [n*D] as the number of redundancy bits removed over the whole crib, so the modeling input is the
    integer [red := n*D] — the total redundant bits in a length-[n] source string). *)

Section SpuriousCount.
  (** The proven core is an inequality between integer powers of two.  We parameterize by:
      [Hkey] key-entropy bits, [red] total redundant bits in the crib ([= n*D]), and take the
      spurious-key count to be bounded by the ratio (keys) * (valid decryptions) / (ciphertexts). *)
  Variables Hkey n red : Z.

  (** The STATED source-redundancy bound as a hypothesis on the counts (the modeling input):
      the number of source-valid length-[n] plaintexts, [Ssrc], is at most [2^(n*A - red)].  Here
      [n*A] is the absolute bits and [red = n*D] the redundant bits removed. *)
  Variable Ssrc Nkeys Ncipher : Z.
  Hypothesis Hkeys   : Nkeys = 2 ^ Hkey.          (* uniform key space of 2^Hkey keys *)
  Hypothesis Hcipher : Ncipher = 2 ^ (n * A_bits). (* ciphertext space over length-n strings *)
  Hypothesis Hsrc    : 0 <= Ssrc <= 2 ^ (n * A_bits - red).  (* STATED redundancy: <= 2^(nA - red) *)
  Hypothesis Hn      : 0 <= n.
  Hypothesis Hred    : 0 <= red <= n * A_bits.
  Hypothesis HHkey   : 0 <= Hkey.

  (** The SPURIOUS-KEY expected count bound.  Each of the [Nkeys] keys decrypts [c] to some string;
      the chance a uniformly-random string is source-valid is [Ssrc / Ncipher].  So the expected
      number of keys whose decryption is source-valid is [<= Nkeys * Ssrc / Ncipher].  Multiplying
      through (all positive), the spurious count [S_exp] with [S_exp * Ncipher <= Nkeys * Ssrc]
      obeys [S_exp * 2^(n*A) <= 2^(Hkey + n*A - red)].  This is the load-bearing counting step. *)
  Theorem spurious_bound :
    forall Sexp, 0 <= Sexp -> Sexp * Ncipher <= Nkeys * Ssrc ->
      Sexp * 2 ^ (n * A_bits) <= 2 ^ (Hkey + (n * A_bits - red)).
  Proof.
    intros Sexp HSexp Hle.
    rewrite Hcipher in Hle.
    (* Nkeys * Ssrc <= 2^Hkey * 2^(nA - red) = 2^(Hkey + nA - red) *)
    assert (Hprod : Nkeys * Ssrc <= 2 ^ (Hkey + (n * A_bits - red))).
    { rewrite Z.pow_add_r by lia. rewrite Hkeys.
      apply Z.mul_le_mono_nonneg.
      - apply Z.pow_nonneg; lia.
      - lia.
      - lia.
      - lia. }
    lia.
  Qed.

  (** THE UNICITY CROSSOVER (pigeonhole).  When the redundancy removed exceeds the key entropy —
      [red > Hkey], i.e. [n * D > H], i.e. [n > U = H/D] — the spurious-count bound drops STRICTLY
      BELOW 1: [Sexp < 1], hence [Sexp = 0] for an integer count.  So NO spurious key survives; the
      true key is the UNIQUE consistent key.  This is Shannon's unicity distance turned into a
      counting theorem: beyond [U] cribs the key is uniquely determined. *)
  Theorem spurious_below_one :
    forall Sexp, 0 <= Sexp -> Sexp * Ncipher <= Nkeys * Ssrc ->
      Hkey < red ->
      Sexp < 1.
  Proof.
    intros Sexp HSexp Hle Hgt.
    (* From spurious_bound: Sexp * 2^(nA) <= 2^(Hkey + nA - red). *)
    pose proof (spurious_bound Sexp HSexp Hle) as Hb.
    (* Hkey + nA - red < nA since Hkey < red, so 2^(Hkey+nA-red) < 2^(nA). *)
    assert (Hexp_lt : Hkey + (n * A_bits - red) < n * A_bits) by lia.
    assert (Hpow_lt : 2 ^ (Hkey + (n * A_bits - red)) < 2 ^ (n * A_bits)).
    { apply Z.pow_lt_mono_r; lia. }
    assert (Hpos : 0 < 2 ^ (n * A_bits)) by (apply Z.pow_pos_nonneg; lia).
    (* Sexp * 2^(nA) < 2^(nA), and 2^(nA) > 0, so Sexp < 1. *)
    nia.
  Qed.

  (** The integer count is therefore ZERO: an integer [Sexp] with [0 <= Sexp < 1] is [0]. *)
  Theorem spurious_count_zero :
    forall Sexp, 0 <= Sexp -> Sexp * Ncipher <= Nkeys * Ssrc ->
      Hkey < red ->
      Sexp = 0.
  Proof.
    intros Sexp HSexp Hle Hgt.
    pose proof (spurious_below_one Sexp HSexp Hle Hgt). lia.
  Qed.

End SpuriousCount.

(** ** 3. Unique determination: consistent keys = { true key } beyond U (PROVEN)

    Package the crossover as a UNIQUE-DETERMINATION statement about the number of CONSISTENT keys.
    Let [Nconsistent] be the number of keys consistent with the crib (decrypting it to source-valid
    plaintext); it is [1] (the true key) plus the spurious count [Sexp].  Beyond U, [Sexp = 0], so
    [Nconsistent = 1]: the key is uniquely determined. *)

(** The redundancy-per-symbol times crib length, as the integer "redundant bits removed" [red].
    We connect it to [UnicityDistance]'s rational [U = H/D]: [red = n*D > H] iff [n > H/D = U]. *)

(** THE HEADLINE (unique determination beyond the unicity distance).  Given the counting setup,
    once the total redundancy removed [red = n*D] exceeds the key entropy [Hkey] (equivalently the
    crib length [n] exceeds [U = Hkey/D]), the number of consistent keys is EXACTLY 1 — the true key
    is uniquely determined.  Proven from [spurious_count_zero]: the spurious part is 0. *)
Theorem unique_beyond_unicity :
  forall Hkey n red Nkeys Ncipher Ssrc Sexp,
    Nkeys = 2 ^ Hkey ->
    Ncipher = 2 ^ (n * A_bits) ->
    0 <= Ssrc <= 2 ^ (n * A_bits - red) ->
    0 <= n -> 0 <= red <= n * A_bits -> 0 <= Hkey ->
    0 <= Sexp -> Sexp * Ncipher <= Nkeys * Ssrc ->
    Hkey < red ->
    (* number of consistent keys = 1 (true) + Sexp (spurious) = 1 : UNIQUELY DETERMINED *)
    1 + Sexp = 1.
Proof.
  intros Hkey n red Nkeys Ncipher Ssrc Sexp Hk Hc Hs Hn Hr HH HSexp Hle Hgt.
  assert (Sexp = 0).
  { apply (spurious_count_zero Hkey n red Ssrc Nkeys Ncipher Hk Hc Hs Hr HH Sexp HSexp Hle Hgt). }
  lia.
Qed.

(** ** 4. The crossover in terms of the RATIONAL unicity distance U = H/D (PROVEN)

    The integer form uses [red = n*D > Hkey].  We tie that to [UnicityDistance]'s rational
    [U = H/D]: [n * D > H] iff [n > H/D], so "[red > Hkey]" IS "[n > U]".  We prove the equivalence
    over the rationals (with [D > 0]), pinning the operational statement: the crib length [n]
    exceeds the unicity distance [U] exactly when the redundancy removed exceeds the key entropy. *)

Local Open Scope Q_scope.

(** [n > U = H/D] (rationals) iff [n*D > H], the integer crossover condition [red > Hkey]. *)
Theorem crib_exceeds_unicity_iff :
  forall (Hkey n : Z) (D : Q),
    0 < D ->
    (inject_Z Hkey) / D < inject_Z n  <->  inject_Z Hkey < inject_Z n * D.
Proof.
  intros Hkey n D HD.
  assert (HDne : ~ D == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HD).
  (* Key identity: (Hkey / D) * D == Hkey. *)
  assert (Hid : (inject_Z Hkey / D) * D == inject_Z Hkey).
  { unfold Qdiv. rewrite <- Qmult_assoc.
    rewrite (Qmult_comm (/ D) D). rewrite Qmult_inv_r by exact HDne.
    apply Qmult_1_r. }
  split.
  - intros Hlt.
    apply (Qmult_lt_r _ _ D HD) in Hlt.
    rewrite Hid in Hlt. exact Hlt.
  - intros Hlt.
    apply (Qmult_lt_r _ _ D HD).
    rewrite Hid. exact Hlt.
Qed.

Local Close Scope Q_scope.

(** ** 5. Concrete: the keyed alphabet's operational crib count is ~U = 28, BELOW the entrywise 26

    Wait — [U(keyed) ~ 28] and the entrywise ceiling is [26]?  The two count DIFFERENT things and the
    comparison is honest: the entrywise "26" is the number of DISTINCT FEEDBACK VALUES to observe
    (which, by the coupon-collector, takes a crib of MEAN ~101 letters to accumulate — see cas/46);
    the operational "~28" is the crib LENGTH in letters at which the key is information-theoretically
    unique.  So against a redundancy-exploiting attacker the key falls at ~28 LETTERS OF CRIB, versus
    the ~101 letters (26 distinct-feedback coupons) the entrywise cell-by-cell recovery needs.  The
    operational cost (~28 letters) is BELOW the entrywise cost (~101 letters to collect 26 coupons).
    We pin the comparison numerically: U(keyed) in [[27.5, 27.8]] letters (from [UnicityDistance]),
    the coupon-collector mean ~101 letters (cas), so operational < entrywise. *)

(** The operational crib length (letters) is the unicity distance U(keyed) ~ 28; the entrywise
    recovery needs the coupon-collector mean to sweep 26 distinct feedbacks (~101 letters, cas/46).
    We record the proven half — U(keyed) < 28 letters — reusing [UnicityDistance.U_keyed_hi]. *)
Theorem operational_keyed_below_28 :
  (U_hi H_keyed D_english < inject_Z 28)%Q.
Proof.
  rewrite U_keyed_hi.
  (* 445/16 = 27.8125 < 28 *)
  unfold Qlt. simpl. lia.
Qed.

(** And U(keyed) exceeds U(primer): the operational cost RISES with the keyspace — the design
    implication.  A bigger key space needs MORE crib letters to reach uniqueness, so raising the
    keyspace (e.g. the L-gram's [26^L]) is exactly what raises the operational KP cost.  (This is
    [UnicityDistance.U_keyed_exceeds_primer], re-exposed here as the operational statement.) *)
Theorem operational_cost_rises_with_keyspace :
  forall D, (0 < D)%Q -> (U_lo H_primer D < U_lo H_keyed D)%Q.
Proof. intros D HD. apply U_keyed_exceeds_primer. exact HD. Qed.

(** ** 6. Honest summary (what this file establishes)

    PROVEN (0-axiom): the spurious-key counting bound [spurious_bound] and the pigeonhole crossover
    [spurious_count_zero] / [unique_beyond_unicity] — once the crib's redundancy removed exceeds the
    key entropy ([n*D > H], i.e. [n > U]), NO spurious key survives and the key is uniquely
    determined; plus the rational equivalence [crib_exceeds_unicity_iff] tying [red > Hkey] to
    [n > U = H/D], and the concrete [operational_keyed_below_28].

    MODELED (the hypothesis [Hsrc], NOT a cipher theorem): the source-redundancy bound
    [#(valid length-n plaintexts) <= 2^(nA - red)].  Every conclusion is conditioned on it; [D] is a
    source property, exactly as flagged in [UnicityDistance.v].

    MEASURED (cas/54, not here): a concrete redundancy-exploiting recovery against Rimekey2 / the
    bigram hitting a unique key at ~U cribs, below the 26/676 entrywise ceilings. *)
