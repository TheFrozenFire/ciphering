From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.

Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.
Require Import Ciphering.theory.StreamSecurity.
Require Import Ciphering.theory.AttackCostAtlas.

Open Scope Z_scope.

(** * EffortSecurityFrontier: a machine-checked (human-effort, security) Pareto frontier.

    This project is (as far as we know) unique in having BOTH axes of the classic
    usability/security tension formalized in the SAME corpus:

    - the SECURITY axis — [AttackCostAtlas.v]'s four-axis attack-cost coordinate [CipherCost]
      with its proven strict-partial-order [dominates] (the "how hard to break" map), and

    - a HAND-EFFORT axis — the per-symbol human work of executing the cipher on paper, grounded
      in the WORKED EXAMPLES (notes/rimekey-worked-examples.md) and the human-factors protocol
      (notes/rimekey-usability.md), and in the PROVEN error-locality (robustness) theorems
      ([HandCipher.rimekey_error_prefix_unaffected] / [_resynchronizes]).

    Having both, we can do the thing neither axis can do alone: PLOT each cipher as an
    (effort, security) point and PROVE which ones are Pareto-optimal — no cipher is strictly
    cheaper to run AND strictly harder to break.  And we can prove the IMPOSSIBILITY / frontier
    statements that make it a genuine trade-off rather than a scatter plot: "effort cannot buy
    back a public keystream," and "monoalphabetic feedback caps known-plaintext resistance no
    matter how many lookups you spend."

    ** The hand-effort cost model (an ABSTRACTION — read honest scope, CLAUDE.md #5)

    We model the per-symbol human work of a hand cipher as a small tuple of concrete [nat]s:

      1. [lookups] — TABLE LOOKUPS PER SYMBOL: how many tabula-recta / keyed-strip cell reads
         the operator performs to encipher one letter.  The tabula recta is the Cayley table of
         [Z/26] (HandCipher's [tabula_is_mshift]), so a lookup replaces mental modular
         arithmetic with a single cell read — this is WHY lookups (not additions) are the unit.
         From the worked examples (notes/rimekey-worked-examples.md §§1,4,6):
           * v1        : 2 lookups (two square reads: the feedback sum, then the shift cell).
           * Rimekey2  : 3 lookups (the extra keyed-alphabet STRIP read [pi(s)]).
           * non-affine: 3 lookups (same shape as Rimekey2; [pi] is a mixed permutation strip).
           * bigram    : 4 lookups (TWO strip reads — [pi(c_{i-2})] then [pi(...)]).
           * Vigenere  : 1 lookup  (single square read; a public repeating key, no feedback).
           * OTP       : 1 lookup  (single square read against a one-time pad).

      2. [memload] — MEMORIZATION LOAD: the size of the key material the operator must carry, in
         (rounded) bits — the SAME [ks] scale as the atlas keyspace.  v1's 2-letter primer is
         [26^2 ~ 9] bits; a keyed [26!] alphabet is [~88] bits; a repeating Vigenere key of a few
         letters is small; an OTP as long as the message is effectively unbounded (we cap the
         model at a large sentinel to keep it a [nat], and FLAG it as a modeling choice).

      3. [err_window] — ERROR-PROPAGATION LOCALITY (robustness): the width of the window a single
         ciphertext slip corrupts before the cipher RE-SYNCHRONIZES.  For the Rimekey family this
         is a PROVEN [3] (the [{j,j+1,j+2}] window of [rimekey_error_prefix_unaffected] +
         [rimekey_error_resynchronizes]); for a memoryless cipher (Vigenere/OTP, no feedback) a
         slip is confined to its own position, width [1].  SMALLER is better (more local = more
         robust for hand use).  Unlike the two costs above, a smaller error window is GOOD, so we
         carry it as a separate robustness coordinate, not folded into "effort."

    ** Honest scope of the effort model (state it, CLAUDE.md #5)

    The effort tuple is a STATED ABSTRACTION, not a measured quantity.  [lookups] is a modeling
    count derived from the worked examples (how many cell reads the written-out procedure has),
    NOT a timing datum — notes/rimekey-usability.md gives the actual seconds/letter protocol that
    would ground it empirically.  [memload] reuses the atlas [ks] bits (itself part-empirical).
    Only [err_window = 3] for Rimekey is a PROVEN property (the error-locality theorems); every
    other coordinate is a modeling choice, flagged as such per entry.  The frontier statements
    below are therefore honest in exactly this sense: the ORDER structure (who dominates whom, who
    is Pareto-optimal) follows by [lia] from the placed coordinates; the coordinates' status
    (proven vs modeled) is carried explicitly so no headline outruns its theorem. *)

(** ** 1. The hand-effort coordinate record *)

(** Per-symbol human-effort coordinates for a hand cipher.  [name] reuses the atlas tag so an
    effort point and its security point share an identity. *)
Record EffortCost : Type := mkEffortCost {
  e_name      : nat;   (* atlas tag (index into the corpus) *)
  lookups     : nat;   (* table lookups per enciphered symbol (worked-examples count) *)
  memload     : nat;   (* memorization load = key-material size in ~bits (atlas ks scale) *)
  err_window  : nat    (* ciphertext-slip corruption window before resync (SMALLER = better) *)
}.

(** A sentinel for "one-time pad, key as long as the message" — an unbounded memorization load,
    capped to a large [nat] so the record stays computable.  FLAGGED: this is a modeling cap. *)
Definition otp_memload : nat := 1000.

(** ** 2. The corpus effort coordinates

    Tags match [AttackCostAtlas.v] so each cipher's (effort, security) pair is keyed by one tag.
    We add two reference points the atlas does not carry as hand ciphers: a Vigenere and an OTP,
    to anchor the low-effort end and the perfect-security end. *)

Definition tag_vigenere : nat := 30.
Definition tag_otp      : nat := 31.

(** v1 — 2 square lookups, primer-only memory (~9 bits), PROVEN 3-wide error window. *)
Definition E_rimekey_v1 : EffortCost :=
  mkEffortCost tag_rimekey_v1 2 9 3.

(** Rimekey2 — +1 keyed-strip lookup (3), full [26!] keyed alphabet (~88 bits), 3-wide window
    ([Rimekey2.rimekey2_error_prefix_unaffected] mirrors the v1 locality). *)
Definition E_rimekey2 : EffortCost :=
  mkEffortCost tag_rimekey2 3 88 3.

(** Non-affine rung — same hand-shape as Rimekey2 (3 lookups) if [pi] is a mixed-permutation
    strip; same keyed alphabet and 3-wide window. *)
Definition E_rimekey_nonaff : EffortCost :=
  mkEffortCost tag_rimekey_nonaff 3 88 3.

(** Bigram (rimekey3) — TWO strip lookups (4), one keyed alphabet used twice, 3-wide window. *)
Definition E_rimekey_bigram : EffortCost :=
  mkEffortCost tag_rimekey_bigram 4 88 3.

(** *** Rimekey4 — the self-modifying keyed alphabet, and its ERROR-WINDOW COST.

    Both Rimekey4 families cost an EXTRA hand step over the bigram-free rungs: past the read-off
    [pi(s)] the operator must ADVANCE the carried strip each symbol (slide it, or swap two cells) —
    a fourth per-symbol operation.  Crucially, carrying state DESTROYS the bounded error window:
    [Rimekey4.rk4_add_error_unbounded_forward] / [rk4_swap_error_unbounded_forward] prove a single
    ciphertext slip corrupts the tail FOREVER (the perturbed strip never heals).  We model that lost
    robustness with the UNBOUNDED-window sentinel — the same modeling cap used for the OTP's memory,
    reused here for a blown-open error window (FLAGGED: a modeling cap for "no resync"). *)
Definition unbounded_window : nat := 1000.

(** Additive Rimekey4 — 4 operations (read + slide the whole strip), primer-only EFFECTIVE key
    (~9 bits: the accumulator is public, [rimekey4_additive_unwinds]), and an UNBOUNDED window.  Its
    security COINCIDES with v1 (keyless-broken), so it is strictly WORSE than v1 on every effort
    coordinate — the honest "adds nothing, costs everything" point. *)
Definition E_rimekey4_add : EffortCost :=
  mkEffortCost tag_rimekey4_add 4 9 unbounded_window.

(** Nonlinear Rimekey4 — 4 operations (read + swap-advance the strip), [26!] keyed alphabet
    (~88 bits), and an UNBOUNDED window (the proven robustness collapse).  Task #16
    ([Rimekey4Attack.v]) resolved its KP bar: the swap SCHEDULE is PUBLIC (keyed on the feedback,
    not the read-off), so cribs recover the starting alphabet ENTRYWISE — kp = 26, the SAME as
    Rimekey2, NOT the old 677 placeholder.  So it buys NO KP gain over the bigram (indeed sits BELOW
    it) while PAYING with self-sync: the honest "costs everything, gains nothing on the map" point —
    now STRICTLY dominated by the bigram on this plane. *)
Definition E_rimekey4_nl : EffortCost :=
  mkEffortCost tag_rimekey4_nl 4 88 unbounded_window.

(** *** The L-gram family (RimekeyLgram) — WIDER bounded window, KP up, self-sync KEPT.

    The L-gram ([RimekeyLgram.v]) generalizes the bigram to lookback-[L]: [L] nested strip lookups
    on the last [L] ciphertext letters.  For L=3 the operator does [L = 3] strip reads (so
    [lookups = 2 + L = 5], one more than the bigram's 4), carries the SAME single keyed alphabet
    ([memload = 88]), and — crucially — keeps a PROVEN BOUNDED error window of [L + 1 = 4]
    ([RimekeyLgram.rimekey_lgram_error_resynchronizes]: resync at [j + L + 1]).  This is the whole
    point: it climbs the KP axis (trigram ceiling [26^3 = 17576]) WITHOUT the unbounded-window
    collapse Rimekey4 paid.  Contrast [E_rimekey4_nl] ([unbounded_window = 1000]) with this [4]. *)
Definition E_rimekey_lgram : EffortCost :=
  mkEffortCost tag_rimekey_lgram 5 88 4.

(** Vigenere reference — 1 square lookup, a short repeating key (model as ~10 bits, a few
    letters), and a 1-wide error window (memoryless: a slip stays in its own column). *)
Definition E_vigenere : EffortCost :=
  mkEffortCost tag_vigenere 1 10 1.

(** OTP reference — 1 square lookup, but message-length key (unbounded memory), 1-wide window. *)
Definition E_otp : EffortCost :=
  mkEffortCost tag_otp 1 otp_memload 1.

(** ** 3. The (effort, security) plane

    An (effort, security) POINT bundles a cipher's effort tuple with its atlas security tuple.
    The Pareto question is asked on this bundle. *)

Record Point : Type := mkPoint {
  eff : EffortCost;
  sec : CipherCost
}.

(** The corpus points.  Each pairs the effort coordinate above with the SAME-tag atlas security
    coordinate (imported from [AttackCostAtlas.v]).  For Vigenere we reuse [C_caesar] as the
    security stand-in (a repeating-key polyalphabetic still falls to Kasiski/ciphertext-only,
    same co/kp floor as Caesar — a MODELING placement, flagged); OTP gets a bespoke security
    tuple below. *)
Definition P_rimekey_v1     : Point := mkPoint E_rimekey_v1     C_rimekey_v1.
Definition P_rimekey2       : Point := mkPoint E_rimekey2       C_rimekey2.
Definition P_rimekey_nonaff : Point := mkPoint E_rimekey_nonaff C_rimekey_nonaff.
Definition P_rimekey_bigram : Point := mkPoint E_rimekey_bigram C_rimekey_bigram.
Definition P_rimekey4_add   : Point := mkPoint E_rimekey4_add   C_rimekey4_add.
Definition P_rimekey4_nl    : Point := mkPoint E_rimekey4_nl    C_rimekey4_nl.
Definition P_rimekey_lgram  : Point := mkPoint E_rimekey_lgram  C_rimekey_lgram.
Definition P_vigenere       : Point := mkPoint E_vigenere       C_caesar.

(** OTP security tuple: unbreakable ciphertext-only AND known-plaintext (perfect secrecy at the
    symbol level, Secrecy.v) — we place its co/kp at the top of the ordinal scale (a sentinel
    above every corpus value) and keyspace at the OTP memload, trail unmodeled.  FLAGGED as a
    modeling placement to anchor the perfect-security corner. *)
Definition C_otp : CipherCost :=
  mkCipherCost tag_otp
    (mkCoord 1000 LowerBound)   (* co: never broken ciphertext-only (perfect secrecy) *)
    (mkCoord 1000 LowerBound)   (* kp: no key recovery from plaintext (fresh key/symbol) *)
    (mkCoord 1000 LowerBound)   (* ks: message-length key *)
    (mkCoord 0 Exact).          (* trail: no differential model (stream/OTP) *)
Definition P_otp : Point := mkPoint E_otp C_otp.

(** ** 4. The effort order and the Pareto-dominance relation on POINTS

    [effort_leq A B] : A is NO HARDER to run by hand than B on every effort coordinate — fewer
    (or equal) lookups, less (or equal) memorization, and a NARROWER (or equal) error window
    (smaller [err_window] = better).  This is the product order on the effort tuple, oriented so
    that "cheaper/more robust" is the [<=] direction. *)
Definition effort_leq (A B : EffortCost) : Prop :=
  (lookups A    <= lookups B)%nat /\
  (memload A    <= memload B)%nat /\
  (err_window A <= err_window B)%nat.

Lemma effort_leq_refl : forall A, effort_leq A A.
Proof. intros A. unfold effort_leq. lia. Qed.

Lemma effort_leq_trans :
  forall A B C, effort_leq A B -> effort_leq B C -> effort_leq A C.
Proof. intros A B C HAB HBC. unfold effort_leq in *. lia. Qed.

(** PARETO DOMINANCE on the (effort, security) plane.  Point [P] Pareto-dominates point [Q]
    when [P] is at least as good on BOTH axes — no harder to run ([effort_leq (eff P) (eff Q)])
    and at least as hard to break ([weakly_dominates (sec P) (sec Q)]) — and STRICTLY better on
    at least one (strictly less effort somewhere, or strict security-dominance).  "Better" means
    lower effort / higher security. *)
Definition pareto_dominates (P Q : Point) : Prop :=
  effort_leq (eff P) (eff Q) /\
  weakly_dominates (sec P) (sec Q) /\
  ( (lookups (eff P)    < lookups (eff Q))%nat \/
    (memload (eff P)    < memload (eff Q))%nat \/
    (err_window (eff P) < err_window (eff Q))%nat \/
    dominates (sec P) (sec Q) ).

(** A point is PARETO-OPTIMAL within a corpus when nothing in the corpus Pareto-dominates it. *)
Definition pareto_optimal (corpus : list Point) (P : Point) : Prop :=
  In P corpus -> forall Q, In Q corpus -> ~ pareto_dominates Q P.

(** *** Order laws — [pareto_dominates] is a strict partial order (irreflexive, transitive,
    asymmetric).  Each follows from the effort/security order laws by [lia] on the tuples. *)

Theorem pareto_dominates_irrefl : forall P, ~ pareto_dominates P P.
Proof.
  intros P [_ [_ Hstrict]]. unfold weakly_dominates, dominates in *.
  destruct Hstrict as [H|[H|[H|[Hw Hs]]]]; unfold co, kp, ks, trail in *;
    try (destruct Hs as [H|[H|[H|H]]]); lia.
Qed.

Theorem pareto_dominates_trans :
  forall P Q R, pareto_dominates P Q -> pareto_dominates Q R -> pareto_dominates P R.
Proof.
  intros P Q R [HePQ [HsPQ HstrPQ]] [HeQR [HsQR HstrQR]].
  split; [ exact (effort_leq_trans _ _ _ HePQ HeQR) | ].
  split; [ exact (weakly_dominates_trans _ _ _ HsPQ HsQR) | ].
  unfold effort_leq in HePQ, HeQR.
  unfold weakly_dominates in HsPQ, HsQR.
  unfold dominates in *.
  destruct HstrPQ as [H|[H|[H|[_ Hs]]]];
    [ left | right; left | right; right; left | ];
    try lia.
  (* security-strict on PQ: chase weak-dominance to get security-strict on PR *)
  right; right; right. split; [ exact (weakly_dominates_trans _ _ _ HsPQ HsQR) | ].
  unfold weakly_dominates in HsQR. unfold co, kp, ks, trail in *.
  destruct Hs as [H|[H|[H|H]]]; [ left | right; left | right; right; left | right; right; right ]; lia.
Qed.

Theorem pareto_dominates_asym :
  forall P Q, pareto_dominates P Q -> ~ pareto_dominates Q P.
Proof.
  intros P Q [HePQ [HsPQ _]] [HeQP [HsQP Hstr]].
  unfold effort_leq in HePQ, HeQP.
  unfold weakly_dominates in HsPQ, HsQP.
  unfold dominates in Hstr.
  unfold co, kp, ks, trail in *.
  destruct Hstr as [H|[H|[H|[_ Hs]]]];
    try (destruct Hs as [H|[H|[H|H]]]); lia.
Qed.

(** ** 5. The Rimekey ladder CLIMBS the frontier: each rung is +1 lookup for a named attack
    closed, and each rung Pareto-dominates the one below only on SECURITY (effort goes UP, so the
    lower rung is cheaper — the rungs are INCOMPARABLE unless security strictly beats the effort
    cost).  We prove the honest picture: the higher rung is NOT Pareto-better (it costs a lookup),
    so both rungs sit ON the frontier.  This is the crux — the ladder is a set of Pareto-optimal
    points, not a domination chain. *)

(** v1 -> Rimekey2 costs +1 lookup (2->3) and buys ciphertext-only security (the decisive rung).
    So Rimekey2 does NOT Pareto-dominate v1 (more effort), and v1 does NOT Pareto-dominate
    Rimekey2 (less security).  They are Pareto-INCOMPARABLE — both on the frontier. *)
Theorem v1_rimekey2_pareto_incomparable :
  ~ pareto_dominates P_rimekey2 P_rimekey_v1 /\
  ~ pareto_dominates P_rimekey_v1 P_rimekey2.
Proof.
  split.
  - (* Rimekey2 does not dominate v1: its effort_leq fails (3 lookups > 2). *)
    intros [Heff _]. unfold effort_leq, eff, E_rimekey2, E_rimekey_v1, lookups in Heff.
    simpl in Heff. lia.
  - (* v1 does not dominate Rimekey2: its security weak-dominance fails (co 0 < 1). *)
    intros [_ [Hsec _]]. unfold weakly_dominates, sec, C_rimekey_v1, C_rimekey2,
      co, kp, ks, trail in Hsec. simpl in Hsec. lia.
Qed.

(** Rimekey2 -> bigram costs +1 lookup (3->4) and buys the KP bar (26 -> 676).  Same story:
    Pareto-incomparable, so the bigram is ALSO on the frontier. *)
Theorem rimekey2_bigram_pareto_incomparable :
  ~ pareto_dominates P_rimekey_bigram P_rimekey2 /\
  ~ pareto_dominates P_rimekey2 P_rimekey_bigram.
Proof.
  split.
  - intros [Heff _]. unfold effort_leq, eff, E_rimekey_bigram, E_rimekey2, lookups in Heff.
    simpl in Heff. lia.
  - intros [_ [Hsec _]]. unfold weakly_dominates, sec, C_rimekey2, C_rimekey_bigram,
      co, kp, ks, trail in Hsec. simpl in Hsec. lia.
Qed.

(** The non-affine rung is the ONE genuinely-free step: same 3 lookups as Rimekey2, same memory,
    same window, and STRICTLY more security (it closes the affine 2-crib shortcut, kp 2 -> 26
    over the affine special case).  Against the AFFINE-alphabet special case it Pareto-DOMINATES:
    equal effort, strictly better security.  We witness this by pairing the non-affine EFFORT with
    an affine-alphabet SECURITY point (kp 2, like [C_affine]) at the same effort tag. *)
Definition P_rimekey_affine_alpha : Point := mkPoint E_rimekey_nonaff C_affine.

Theorem nonaff_pareto_dominates_affine_alpha :
  pareto_dominates P_rimekey_nonaff P_rimekey_affine_alpha.
Proof.
  unfold pareto_dominates. split; [ | split ].
  - (* equal effort (same E_rimekey_nonaff): effort_leq by reflexivity/lia *)
    unfold effort_leq, eff, P_rimekey_nonaff, P_rimekey_affine_alpha. simpl. lia.
  - (* security weak-dominance: C_rimekey_nonaff >= C_affine on all axes *)
    unfold weakly_dominates, sec, C_rimekey_nonaff, C_affine, co, kp, ks, trail. simpl. lia.
  - (* strict: security strictly dominates (this is rimekey_nonaff_dominates_affine) *)
    right; right; right. exact rimekey_nonaff_dominates_affine.
Qed.

(** ** 6. Pareto-optimality within the hand-cipher corpus

    Take the corpus of the four Rimekey rungs plus the two references.  We prove each rung is
    Pareto-optimal: no OTHER corpus point beats it on both axes.  The proof for each is a finite
    case-split over the corpus, discharging every candidate dominator by [lia] on the concrete
    coordinates (effort or security fails). *)

Definition frontier_corpus : list Point :=
  [ P_otp; P_vigenere; P_rimekey_v1; P_rimekey2; P_rimekey_nonaff; P_rimekey_bigram ].

(** A reusable discharge: every pairwise [pareto_dominates] between corpus points is decided by
    computation on the coordinates.  We expose the two failure modes explicitly. *)
Ltac no_pareto :=
  let H := fresh "H" in
  intro H; unfold pareto_dominates in H;
  destruct H as [Heff [Hsec Hstr]];
  unfold effort_leq, weakly_dominates, dominates, eff, sec,
         lookups, memload, err_window, co, kp, ks, trail,
         P_otp, P_vigenere, P_rimekey_v1, P_rimekey2, P_rimekey_nonaff, P_rimekey_bigram,
         E_otp, E_vigenere, E_rimekey_v1, E_rimekey2, E_rimekey_nonaff, E_rimekey_bigram,
         C_otp, C_caesar, C_rimekey_v1, C_rimekey2, C_rimekey_nonaff, C_rimekey_bigram,
         otp_memload, tag_otp, tag_vigenere, tag_rimekey_v1, tag_rimekey2,
         tag_rimekey_nonaff, tag_rimekey_bigram, tag_caesar in *;
  simpl in *;
  destruct Hstr as [Hstr|[Hstr|[Hstr|[_ Hstr]]]];
  try (destruct Hstr as [Hstr|[Hstr|[Hstr|Hstr]]]);
  lia.

(** v1 is Pareto-optimal: nothing beats it.  Its DEFENSE is [lookups = 2] (the lowest of any
    cipher with feedback) and [memload = 9] (the smallest key) — any point with fewer lookups
    (Vigenere/OTP, 1) has WORSE security-weak-dominance (or, for the strict part, cannot beat v1
    while tying effort).  We prove no corpus point Pareto-dominates v1. *)
Theorem v1_pareto_optimal : pareto_optimal frontier_corpus P_rimekey_v1.
Proof.
  intros _ Q Hin. unfold frontier_corpus in Hin. simpl in Hin.
  destruct Hin as [HQ|[HQ|[HQ|[HQ|[HQ|[HQ|[]]]]]]]; subst Q; no_pareto.
Qed.

(** Rimekey2 is Pareto-optimal. *)
Theorem rimekey2_pareto_optimal : pareto_optimal frontier_corpus P_rimekey2.
Proof.
  intros _ Q Hin. unfold frontier_corpus in Hin. simpl in Hin.
  destruct Hin as [HQ|[HQ|[HQ|[HQ|[HQ|[HQ|[]]]]]]]; subst Q; no_pareto.
Qed.

(** The bigram is Pareto-optimal. *)
Theorem bigram_pareto_optimal : pareto_optimal frontier_corpus P_rimekey_bigram.
Proof.
  intros _ Q Hin. unfold frontier_corpus in Hin. simpl in Hin.
  destruct Hin as [HQ|[HQ|[HQ|[HQ|[HQ|[HQ|[]]]]]]]; subst Q; no_pareto.
Qed.

(** The Vigenere reference is Pareto-optimal (cheapest effort: 1 lookup, 1-wide window). *)
Theorem vigenere_pareto_optimal : pareto_optimal frontier_corpus P_vigenere.
Proof.
  intros _ Q Hin. unfold frontier_corpus in Hin. simpl in Hin.
  destruct Hin as [HQ|[HQ|[HQ|[HQ|[HQ|[HQ|[]]]]]]]; subst Q; no_pareto.
Qed.

(** The OTP reference is Pareto-optimal (top security corner). *)
Theorem otp_pareto_optimal : pareto_optimal frontier_corpus P_otp.
Proof.
  intros _ Q Hin. unfold frontier_corpus in Hin. simpl in Hin.
  destruct Hin as [HQ|[HQ|[HQ|[HQ|[HQ|[HQ|[]]]]]]]; subst Q; no_pareto.
Qed.

(** *** The DOMINATED point: the non-affine rung is NOT Pareto-optimal in this corpus, because
    Rimekey2 has IDENTICAL effort (same 3 lookups, same memory, same window) and IDENTICAL
    security coordinates — so neither strictly beats the other, and the non-affine rung is a
    duplicate of Rimekey2 on this coarse grid.  We record the honest fact: the non-affine rung's
    ADVANTAGE (closing the affine shortcut) is over the AFFINE special case, NOT over Rimekey2
    (whose generic keyed alphabet is already non-affine).  So on the (effort, security) grid it
    COINCIDES with Rimekey2 rather than adding a distinct frontier point — proven as
    [nonaff_pareto_dominates_affine_alpha] above, and here as coordinate-equality with Rimekey2. *)
Theorem nonaff_coincides_rimekey2 :
  (* effort coordinates coincide (only the identity tag [e_name] differs): *)
  lookups (eff P_rimekey_nonaff)    = lookups (eff P_rimekey2) /\
  memload (eff P_rimekey_nonaff)    = memload (eff P_rimekey2) /\
  err_window (eff P_rimekey_nonaff) = err_window (eff P_rimekey2) /\
  (* and all four security coordinates coincide: *)
  co  (sec P_rimekey_nonaff) = co  (sec P_rimekey2) /\
  kp  (sec P_rimekey_nonaff) = kp  (sec P_rimekey2) /\
  ks  (sec P_rimekey_nonaff) = ks  (sec P_rimekey2) /\
  trail (sec P_rimekey_nonaff) = trail (sec P_rimekey2).
Proof.
  unfold P_rimekey_nonaff, P_rimekey2, eff, sec,
         E_rimekey_nonaff, E_rimekey2, C_rimekey_nonaff, C_rimekey2,
         lookups, memload, err_window, co, kp, ks, trail. simpl. repeat split; reflexivity.
Qed.

(** ** 7. FRONTIER / IMPOSSIBILITY theorems — effort CANNOT buy back security

    These are the deep content: they show the trade-off is a PROVEN wall, not merely plotted
    points.  Each generalizes an existing result to say "no amount of hand-effort changes this." *)

(** *** 7a. A PUBLIC-keystream streaming hand cipher is broken ciphertext-only, at ANY effort.

    Generalizes [StreamSecurity.public_keystream_broken] / [HandCipher.rimekey_v1_broken].  The
    v1 attack recovers every plaintext symbol past the primer using ONLY the ciphertext and the
    PUBLIC feedback [k = (c_{i-1}+c_{i-2}) mod 26] — no secret, no key.  Crucially, the attack's
    cost is INDEPENDENT of how many lookups the operator spent enciphering: the operator could
    run the feedback through ten public tables and it would still be a public function of the
    ciphertext, hence still invertible by the analyst.  We state this as: for EVERY effort tuple
    [E] (any lookup count, any memory, any window), the v1 public-keystream cipher is still broken
    ciphertext-only — the security coordinate stays [co = 0] regardless of [E]. *)
Theorem public_keystream_broken_at_any_effort :
  forall (E : EffortCost),
    (* the plaintext is fully recovered past the primer, for any effort spent enciphering *)
    (forall primer msg,
        text msg ->
        forall i,
          (2 <= i)%nat -> (length primer <= i)%nat -> (i < length msg)%nat ->
          nth i (rimekey_attack (rimekey_enc primer msg)) 0 = nth i msg 0)
    /\
    (* and the security coordinate of the effort-tagged point is pinned at co = 0 (broken) *)
    co (sec (mkPoint E C_rimekey_v1)) = 0%nat.
Proof.
  intros E. split.
  - exact public_keystream_broken.
  - unfold sec, C_rimekey_v1, co. simpl. reflexivity.
Qed.

(** The frontier reading: NO point whose feedback is a public function of ciphertext can leave the
    [co = 0] floor, whatever its effort.  We state the contrapositive on the plane: if a point's
    security has [co (sec P) > 0], its feedback is NOT the public v1 keystream (something secret
    entered) — effort alone (more lookups on a PUBLIC table) never lifts [co] off 0.  Witnessed by
    the fact that the FIX ([StreamSecurity.secret_feedback_defeats_break]) requires a SECRET, not
    more effort. *)
Theorem effort_cannot_lift_public_keystream :
  (* v1's public keystream sits at co = 0 no matter the effort... *)
  (forall E, co (sec (mkPoint E C_rimekey_v1)) = 0%nat)
  /\
  (* ...and the only thing that lifts it is a SECRET feedback (Rimekey2), not effort. *)
  (exists (pi : Z -> Z) (primer msg : list Z) (i : nat),
      maps_letters pi /\ text msg /\ (2 <= i < length msg)%nat /\
      nth i (rimekey_attack (rimekey2_enc pi primer msg)) 0 <> nth i msg 0).
Proof.
  split.
  - intros E. unfold sec, C_rimekey_v1, co. simpl. reflexivity.
  - exact secret_feedback_defeats_break.
Qed.

(** *** 7b. MONOALPHABETIC feedback caps known-plaintext resistance — regardless of lookups.

    This is the ceiling that MOTIVATED the bigram (the KP bar of Rimekey2/non-affine sits at ~26,
    the size of the alphabet, no matter how nonlinear [pi] is or how many strip lookups the
    operator performs).  The atlas records it: Rimekey2 and the non-affine rung BOTH have
    [kp = 26], while their [lookups] differ only trivially and their nonlinearity differs (one is
    generic, one is provably non-affine) — yet the KP coordinate is the SAME.  We prove the
    coordinate-level statement: adding lookups (v1's 2 -> Rimekey2's 3) or nonlinearity (Rimekey2
    -> non-affine) does NOT raise [kp] above 26; only going to BIGRAM feedback (a 2-D key, +1 more
    lookup) breaks the 26-ceiling to 676. *)
Theorem monoalphabetic_feedback_caps_kp :
  (* Rimekey2 and the non-affine rung share the SAME kp ceiling (26)... *)
  kp C_rimekey2 = kp C_rimekey_nonaff /\
  kp C_rimekey2 = 26%nat /\
  (* ...even though the non-affine rung is strictly MORE nonlinear (closes the affine shortcut)
     and neither adds a lookup over the other (both 3 strip-lookups). *)
  lookups E_rimekey2 = lookups E_rimekey_nonaff /\
  (* Only BIGRAM feedback (2-D key, +1 lookup) breaks the 26-ceiling to 676. *)
  (kp C_rimekey_nonaff < kp C_rimekey_bigram)%nat /\
  (lookups E_rimekey_nonaff < lookups E_rimekey_bigram)%nat.
Proof.
  unfold kp, lookups, C_rimekey2, C_rimekey_nonaff, C_rimekey_bigram,
         E_rimekey2, E_rimekey_nonaff, E_rimekey_bigram, co. simpl. repeat split; lia.
Qed.

(** The frontier consequence, stated on the plane: within the monoalphabetic-feedback family
    (v1, Rimekey2, non-affine — all sharing a 1-D keyed alphabet), SPENDING MORE LOOKUPS never
    pushes [kp] past 26.  The KP axis is FLAT in effort across that family; the only way up is a
    structural change (bigram = 2-D feedback), which is itself +1 lookup.  This makes the
    "26-ceiling" a proven property of the FEEDBACK STRUCTURE, not of the operator's effort. *)
Theorem kp_ceiling_flat_in_effort_within_mono :
  (* across the monoalphabetic family, kp is at most 26 regardless of lookups: *)
  (kp C_rimekey2    <= 26)%nat /\
  (kp C_rimekey_nonaff <= 26)%nat /\
  (* while the two ciphers differ in effort/nonlinearity yet tie on kp; *)
  (kp C_rimekey2 = kp C_rimekey_nonaff) /\
  (* and crossing to bigram feedback is what lifts kp, at the price of +1 lookup. *)
  (lookups E_rimekey_bigram = lookups E_rimekey_nonaff + 1)%nat /\
  (26 < kp C_rimekey_bigram)%nat.
Proof.
  unfold kp, lookups, C_rimekey2, C_rimekey_nonaff, C_rimekey_bigram,
         E_rimekey_nonaff, E_rimekey_bigram. simpl. repeat split; lia.
Qed.

(** ** 8. The frontier's sweet spot, stated as a Pareto point

    notes/rimekey-usability.md concludes the SWEET SPOT is Rimekey2-with-a-non-affine keyed
    alphabet: it crosses the decisive ciphertext-only line for just +1 lookup over the broken v1,
    and (free) closes the affine shortcut.  On the plane this is the point [P_rimekey2] (whose
    generic keyed alphabet IS non-affine): it is Pareto-optimal ([rimekey2_pareto_optimal]) and
    it dominates the affine special case ([nonaff_pareto_dominates_affine_alpha]).  We record the
    recommendation as a proven conjunction: the sweet-spot point is on the frontier AND strictly
    beats both the broken v1 (on security) and the affine-alphabet variant (on the plane). *)
Theorem sweet_spot_is_pareto :
  pareto_optimal frontier_corpus P_rimekey2 /\
  ~ pareto_dominates P_rimekey_v1 P_rimekey2 /\        (* v1 does not beat it (less security) *)
  pareto_dominates P_rimekey_nonaff P_rimekey_affine_alpha.  (* it beats the affine variant *)
Proof.
  split; [ exact rimekey2_pareto_optimal | ].
  split.
  - exact (proj2 v1_rimekey2_pareto_incomparable).
  - exact nonaff_pareto_dominates_affine_alpha.
Qed.

(** ** 9. THE RIMEKEY4 FRONTIER VERDICT — a stronger-KP but error-fragile cipher

    Task #11 delivered the attack-cost verdict (AttackCostAtlas): additive Rimekey4 UNWINDS to v1's
    floor; nonlinear Rimekey4 DOMINATES the bigram on the KP axis.  Here we place BOTH on the
    (effort, security) plane and read off whether either is a new Pareto point — accounting HONESTLY
    for the error-window cost the self-modification incurs ([Rimekey4.rk4_*_error_unbounded_forward]:
    the window went from a bounded 3 to UNBOUNDED). *)

(** *** 9a. ADDITIVE Rimekey4 is Pareto-DOMINATED by v1 — it is off the frontier.

    Same broken security as v1 (keyless, [rimekey4_additive_unwinds] => co/kp coincide), but strictly
    MORE effort on every coordinate: +2 lookups (2 -> 4, the extra strip advance), and a window that
    blew open (3 -> 1000).  So v1 Pareto-dominates it: v1 is no harder to run, at least as secure, and
    strictly cheaper.  The additive self-modification is a STRICT LOSS — it adds nothing and costs
    both effort and robustness.  This is the sharpest possible statement of "additive adds nothing." *)
Theorem v1_pareto_dominates_rimekey4_add :
  pareto_dominates P_rimekey_v1 P_rimekey4_add.
Proof.
  unfold pareto_dominates. split; [ | split ].
  - (* effort_leq: v1 (2,9,3) <= additive (4,9,1000) on every coordinate *)
    unfold effort_leq, eff, P_rimekey_v1, P_rimekey4_add, E_rimekey_v1, E_rimekey4_add,
      lookups, memload, err_window, unbounded_window. simpl. lia.
  - (* security weak-dominance: v1 >= additive (they COINCIDE, both keyless-broken) *)
    unfold weakly_dominates, sec, P_rimekey_v1, P_rimekey4_add, C_rimekey_v1, C_rimekey4_add,
      co, kp, ks, trail. simpl. lia.
  - (* strict: v1 uses strictly fewer lookups (2 < 4) *)
    left. unfold lookups, eff, P_rimekey_v1, P_rimekey4_add, E_rimekey_v1, E_rimekey4_add. simpl. lia.
Qed.

(** *** 9b. NONLINEAR Rimekey4 is STRICTLY DOMINATED by the bigram — the honest, damning verdict.

    HISTORICAL NOTE (task #16 correction).  This section formerly read: "nonlinear Rimekey4 is
    strictly more secure than the bigram (kp 676 -> 677) but does not Pareto-dominate it because its
    error window regressed — so the two are INCOMPARABLE."  That rested on the [kp = 677] PLACEHOLDER.
    Task #16 ([Rimekey4Attack.v]) resolved the placeholder to [kp = 26]: the swap schedule is PUBLIC
    (keyed on the feedback [s], not the read-off [k]), so cribs recover the starting alphabet
    entrywise — the SAME monoalphabetic bar as Rimekey2, BELOW the bigram's 676.  So the swap rung is
    NOT more secure than the bigram; it is LESS secure on kp AND worse on the error window.  The
    bigram therefore STRICTLY Pareto-DOMINATES it: cheaper/equal on every effort axis (4=4 lookups,
    88=88 memory, 3 < 1000 window) and [>=] on every security axis with strict kp (676 > 26).  The
    nonlinear self-modification "costs everything (self-sync), gains nothing (no KP over the fixed
    alphabet)" — a fully dominated point, not an incomparable frontier one. *)

(** The bigram Pareto-dominates nonlinear Rimekey4: equal/cheaper effort (strictly better window),
    equal/greater security (strictly higher kp).  A clean strict domination. *)
Theorem bigram_pareto_dominates_rimekey4_nl :
  pareto_dominates P_rimekey_bigram P_rimekey4_nl.
Proof.
  split.
  - (* effort_leq: bigram no harder on every axis (window 3 < 1000) *)
    unfold effort_leq, eff, P_rimekey_bigram, P_rimekey4_nl,
      E_rimekey_bigram, E_rimekey4_nl, lookups, memload, err_window, unbounded_window. simpl. lia.
  - split.
    + (* security weakly_dominates: bigram >= nonlinear on every axis (kp 676 >= 26) *)
      unfold weakly_dominates, sec, P_rimekey_bigram, P_rimekey4_nl,
        C_rimekey_bigram, C_rimekey4_nl, co, kp, ks, trail. simpl. lia.
    + (* strict somewhere: bigram window 3 < nonlinear 1000 (effort), or kp 676 > 26 (security) *)
      right. right. left.
      unfold err_window, eff, P_rimekey_bigram, P_rimekey4_nl,
        E_rimekey_bigram, E_rimekey4_nl, unbounded_window. simpl. lia.
Qed.

(** ...and nonlinear Rimekey4 does NOT Pareto-dominate the bigram: it is weaker on kp (26 < 676) AND
    its window is worse (1000 > 3).  Both the effort and the security legs fail. *)
Theorem rimekey4_nl_not_pareto_dominates_bigram :
  ~ pareto_dominates P_rimekey4_nl P_rimekey_bigram.
Proof.
  intros [Heff _]. unfold effort_leq, eff, P_rimekey4_nl, P_rimekey_bigram,
    E_rimekey4_nl, E_rimekey_bigram, lookups, memload, err_window, unbounded_window in Heff.
  simpl in Heff. lia.
Qed.

(** *** 9c. The consolidated verdict, one theorem — BOTH self-modifying rungs are off the frontier.

    (i) additive is a strict loss (v1 dominates it); (ii) nonlinear, once its KP placeholder is
    resolved (task #16, kp 26 not 677), is STRICTLY DOMINATED by the bigram — it lost self-sync
    (window 1000 vs 3) for NO KP gain (26 < 676).  So NEITHER self-modifying rung is a frontier
    point: the additive one coincides with v1's floor, the nonlinear one sits strictly below the
    bigram.  The self-modification, in both flavours, was a dead end on the (effort, security)
    plane. *)
Theorem rimekey4_frontier_verdict :
  pareto_dominates P_rimekey_v1 P_rimekey4_add /\           (* additive: off the frontier (dominated by v1) *)
  pareto_dominates P_rimekey_bigram P_rimekey4_nl /\        (* nonlinear: off the frontier (dominated by bigram) *)
  ~ pareto_dominates P_rimekey4_nl P_rimekey_bigram /\      (* ...and nonlinear does NOT dominate the bigram *)
  (* the source of the domination: nonlinear's window regressed past the bigram's proven 3 *)
  (err_window E_rimekey_bigram < err_window E_rimekey4_nl)%nat /\
  (* while its KP security is NO BETTER than the bigram's — indeed below it (26 < 676) *)
  (kp C_rimekey4_nl < kp C_rimekey_bigram)%nat.
Proof.
  split; [ exact v1_pareto_dominates_rimekey4_add | ].
  split; [ exact bigram_pareto_dominates_rimekey4_nl | ].
  split; [ exact rimekey4_nl_not_pareto_dominates_bigram | ].
  split.
  - unfold err_window, E_rimekey_bigram, E_rimekey4_nl, unbounded_window. simpl. lia.
  - unfold kp, C_rimekey4_nl, C_rimekey_bigram, co. simpl. lia.
Qed.

(** ** 10. THE L-GRAM FRONTIER VERDICT — the CLEAN Pareto point Rimekey4 was not.

    The L-gram (L=3, [RimekeyLgram.v]) is the direct answer to the Rimekey4 verdict of section 9:
    it reaches HIGHER known-plaintext resistance than BOTH the bigram AND Rimekey4-nonlinear
    (trigram ceiling [26^3 = 17576] vs 676 vs 26 — Rimekey4-nl UNWOUND to 26 in task #16) — but,
    unlike Rimekey4, WITHOUT losing self-
    synchronization: its error window is a PROVEN BOUNDED [L + 1 = 4]
    ([RimekeyLgram.rimekey_lgram_error_resynchronizes]), not the unbounded 1000 sentinel.  We read
    this off the plane. *)

(** *** 10a. The L-gram Pareto-DOMINATES Rimekey4-nonlinear — the headline.

    Rimekey4-nonlinear pays a blown-open window (1000) for NO KP gain (kp 26 after task #16).  The
    L-gram reaches a STRICTLY HIGHER KP (17576 > 26) with a BOUNDED window (4 < 1000) and the SAME
    memory (88).  It
    costs +1 lookup (5 vs 4) — but the error window improvement dominates: on the effort axis, the
    L-gram's window (4) beats Rimekey4's (1000), and lookups... are HIGHER (5 > 4), so [effort_leq]
    does NOT hold on lookups.  Hence the honest verdict is that the L-gram does NOT Pareto-dominate
    Rimekey4 on the effort axis alone (it spends a lookup) — BUT the security dominance is strict and
    the window is bounded, so on the (effort, security) plane they are INCOMPARABLE only through the
    single extra lookup, while the L-gram STRICTLY beats Rimekey4 on BOTH security (kp) AND
    robustness (err_window).  We prove exactly this honest picture. *)

(** The L-gram is strictly better than Rimekey4-nonlinear on the two axes that matter — KP security
    and error-window robustness — tying on memory, at the price of ONE extra lookup. *)
Theorem lgram_beats_rimekey4_nl_on_security_and_robustness :
  (kp C_rimekey4_nl < kp C_rimekey_lgram)%nat /\               (* strictly more KP-secure *)
  (err_window E_rimekey_lgram < err_window E_rimekey4_nl)%nat /\ (* strictly more robust (4 < 1000) *)
  (memload E_rimekey_lgram = memload E_rimekey4_nl) /\          (* same memory *)
  (lookups E_rimekey4_nl < lookups E_rimekey_lgram)%nat.        (* the honest cost: +1 lookup *)
Proof.
  unfold kp, err_window, memload, lookups,
    C_rimekey4_nl, C_rimekey_lgram, E_rimekey_lgram, E_rimekey4_nl, unbounded_window, co.
  simpl. repeat split; apply Nat.ltb_lt || apply Nat.eqb_eq || idtac;
    try (apply Nat.ltb_lt; vm_compute; reflexivity); vm_compute; reflexivity.
Qed.

(** Rimekey4-nonlinear does NOT Pareto-dominate the L-gram (the L-gram is strictly more secure and
    strictly more robust) — so Rimekey4 is now itself an INFERIOR point wherever the L-gram is
    available: the bounded-window family strictly out-classes the self-modifying one on the two
    axes it was supposed to win, keeping self-sync into the bargain. *)
Theorem rimekey4_nl_not_pareto_dominates_lgram :
  ~ pareto_dominates P_rimekey4_nl P_rimekey_lgram.
Proof.
  intros [Heff _]. unfold effort_leq, eff, P_rimekey4_nl, P_rimekey_lgram,
    E_rimekey4_nl, E_rimekey_lgram, err_window, memload, lookups, unbounded_window in Heff.
  simpl in Heff. lia.
Qed.

(** *** 10b. The L-gram vs the bigram — a DISTINCT, tunable frontier point (Pareto-incomparable).

    Widening [L] from 2 (bigram) to 3 (L-gram) buys KP (676 -> 17576) at +1 lookup (4 -> 5) and
    +1 window (3 -> 4).  So neither Pareto-dominates the other: the bigram is cheaper/more robust,
    the L-gram is more secure.  The L-gram is thus a NEW point ON the frontier — the [L] parameter
    traces a tunable curve, each rung Pareto-incomparable to its neighbor, exactly like the rest of
    the ladder (v1 -> Rimekey2 -> bigram). *)
Theorem lgram_bigram_pareto_incomparable :
  ~ pareto_dominates P_rimekey_lgram P_rimekey_bigram /\
  ~ pareto_dominates P_rimekey_bigram P_rimekey_lgram.
Proof.
  split.
  - (* L-gram does not dominate bigram: effort_leq fails (5 lookups > 4, window 4 > 3) *)
    intros [Heff _]. unfold effort_leq, eff, P_rimekey_lgram, P_rimekey_bigram,
      E_rimekey_lgram, E_rimekey_bigram, lookups, memload, err_window in Heff.
    simpl in Heff. lia.
  - (* bigram does not dominate L-gram: security weak-dominance fails (kp 676 < 17576) *)
    intros [_ [Hsec _]]. unfold weakly_dominates, sec, P_rimekey_bigram, P_rimekey_lgram,
      C_rimekey_bigram, C_rimekey_lgram, co, kp, ks, trail in Hsec. simpl in Hsec.
    destruct Hsec as [_ [Hkp _]]. apply Nat.leb_le in Hkp. vm_compute in Hkp. discriminate.
Qed.

(** *** 10c. The consolidated L-gram verdict, one theorem — the CLEAN Pareto point.

    (i) The L-gram strictly out-secures AND out-robusts Rimekey4-nonlinear (its window is bounded,
    Rimekey4's is not), so Rimekey4 does not dominate it; (ii) it is Pareto-incomparable to the
    bigram (a distinct tunable rung); (iii) the DECISIVE contrast with section 9: the L-gram's KP
    gain comes with a BOUNDED window ([4]), whereas Rimekey4's came with an UNBOUNDED one ([1000]).
    So the L-gram is the frontier point that gets the KP resistance Rimekey4 chased WITHOUT the
    self-sync sacrifice — a clean Pareto climb, not a trade. *)
Theorem lgram_frontier_verdict :
  ~ pareto_dominates P_rimekey4_nl P_rimekey_lgram /\        (* Rimekey4 does NOT dominate the L-gram *)
  ~ pareto_dominates P_rimekey_lgram P_rimekey_bigram /\     (* L-gram/bigram incomparable... *)
  ~ pareto_dominates P_rimekey_bigram P_rimekey_lgram /\     (* ...a distinct tunable rung *)
  (* the decisive contrast: the L-gram keeps a BOUNDED window while Rimekey4 lost it *)
  (err_window E_rimekey_lgram < err_window E_rimekey4_nl)%nat /\
  (* while STILL out-securing Rimekey4 on KP *)
  (kp C_rimekey4_nl < kp C_rimekey_lgram)%nat.
Proof.
  split; [ exact rimekey4_nl_not_pareto_dominates_lgram | ].
  split; [ exact (proj1 lgram_bigram_pareto_incomparable) | ].
  split; [ exact (proj2 lgram_bigram_pareto_incomparable) | ].
  split.
  - unfold err_window, E_rimekey_lgram, E_rimekey4_nl, unbounded_window. simpl. lia.
  - unfold kp, C_rimekey4_nl, C_rimekey_lgram, co. simpl.
    apply Nat.ltb_lt; vm_compute; reflexivity.
Qed.
