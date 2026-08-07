From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.DifferentialCryptanalysis.
Require Import RocqProofs.PermutationCipher.
Require Import Ciphering.Glacis.
Require Import Ciphering.theory.Glacis2.
Require Import Ciphering.theory.DiffCryptDemo.

Open Scope Z_scope.

(** * DesignConstraints: the THEORY.md sec 8 design checklist as MACHINE-CHECKABLE predicates
      — the prover-in-the-loop backend for GENERATIVE cipher design.

    THEORY.md sec 8 states "a checklist for a new cipher, every item a theorem it must escape":

      (1) CONFUSION must be nonlinear and data-dependent;
      (2) DIFFUSION must mix values, not just move them — branch number >= 2;
      (3) COMPOSE + iterate with an avalanche bound;
      (4) KEYSTREAMS must avoid linear state;
      (5) know your Shannon position.

    Each item is proven, elsewhere in the corpus, as a THEOREM a weak cipher fails to escape
    (affine_du_max, sq_even_du_max, the Glacis branch-1 permutation avalanche=1/8, lfg_raw_linear,
    shannon_short_key_not_secret).  This file turns the *escapability* of each item into a
    DECIDABLE predicate over a candidate cipher's components — a boolean SCORE a search loop can
    evaluate — and PROVES the predicates AGREE with those theorems on the corpus:

      - [sbox_nonlinear 26 sbox8_fn = true]        (DU = 5 < 26, from [sbox8_du])
      - [sbox_nonlinear 26 (sq_sbox 26) = false]   (the even-modulus x^2 collapse, from [sq_du_26])
      - [sbox_nonlinear 26 (affine 5 3) = false]   (affine ceiling, from [affine_du_max])
      - [mixing_spreads] true for the MixColumns layer, false for the branch-1 permutation.

    Every headline fact is [= true]/[= false] by [vm_compute] (a machine-checked score) and 0-axiom.
    The Python generator/search driver (ciphering/scripts/) enumerates a bounded candidate space and
    calls these predicates as the ACCEPT/REFUTE oracle; PARI/GP (cas/45_generative.gp) recomputes the
    same scores independently.  This is "automated cipher design against verified constraints":
    the loop cannot accept a construction the prover refutes.

    HONEST SCOPE.  The predicates are NECESSARY-condition proxies, not a security proof: [sbox_nonlinear]
    is a single-number DU threshold (the first-order differential surface), [mixing_spreads] is a
    one-round single-position avalanche probe (the branch-number surface).  Passing them rediscovers
    exactly the corpus's KNOWN failures and admits Glacis-2's genuinely-nonlinear + branch>=2 design;
    it does NOT certify the cipher secure (see the wide-trail bound's honest scope, THEORY.md sec 18). *)

(** ** 1. Constraint (1): confusion nonlinearity — a decidable DU / linear-proxy threshold

    THEORY sec 8 item 1: "the S-box must be nonlinear (Glacis's sbox8 is provably non-affine)".  The
    differential face of nonlinearity is [du m f < m] — an affine map has [du = m] ([affine_du_max]),
    and (the honest surprise, [sq_even_du_max]) so does [x^2] over an even modulus.  So the checkable
    predicate is exactly "DU strictly below the affine ceiling": *)

Definition sbox_nonlinear (m : Z) (f : Z -> Z) : bool := du m f <? m.

(** The linear-cryptanalysis companion: no single affine approximation predicts every input
    ([lin_best m f < m]; affine maps hit the ceiling, [affine_lin_best_max]). *)
Definition sbox_lin_resistant (m : Z) (f : Z -> Z) : bool := lin_best m f <? m.

(** A candidate S-box passes constraint (1) iff it is BOTH differentially nonlinear AND
    linear-resistant — the full first-order confusion score. *)
Definition confusion_ok (m : Z) (f : Z -> Z) : bool :=
  andb (sbox_nonlinear m f) (sbox_lin_resistant m f).

(** *** The predicate AGREES with the theorems on the corpus (each a [vm_compute] score). *)

(** ACCEPT: Glacis' nonlinear [sbox8] passes (DU = 5 < 26). *)
Theorem sbox8_nonlinear_true : sbox_nonlinear 26 sbox8_fn = true.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE (known failure #1, even-modulus collapse): [x^2 mod 26] FAILS despite being non-affine —
    the [sq_even_du_max] collapse at dx=13 forces DU = 26, so the predicate reads [26 <? 26 = false].
    The loop rediscovers THEORY sec 11's honest surprise. *)
Theorem sq26_nonlinear_false : sbox_nonlinear 26 (sq_sbox 26) = false.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE (known failure #2, affine): an affine S-box FAILS (DU = 26 = the ceiling, [affine_du_max]). *)
Theorem affine_nonlinear_false : sbox_nonlinear 26 (affine_sbox 26 5 3) = false.
Proof. vm_compute. reflexivity. Qed.

(** The keyed-lookup alphabet also passes (DU = 10 < 26) — a second acceptable S-box for the search. *)
Theorem kwperm_nonlinear_true : sbox_nonlinear 26 kwperm_fn = true.
Proof. vm_compute. reflexivity. Qed.

(** Linear-resistance scores, same pattern: nonlinear S-boxes pass, affine fails. *)
Theorem sbox8_lin_resistant_true : sbox_lin_resistant 26 sbox8_fn = true.
Proof. vm_compute. reflexivity. Qed.
Theorem affine_lin_resistant_false : sbox_lin_resistant 26 (affine_sbox 26 5 3) = false.
Proof. vm_compute. reflexivity. Qed.

(** Full confusion score: [sbox8] passes both faces; the affine map and [x^2] fail. *)
Theorem sbox8_confusion_ok : confusion_ok 26 sbox8_fn = true.
Proof. vm_compute. reflexivity. Qed.
Theorem affine_confusion_fail : confusion_ok 26 (affine_sbox 26 5 3) = false.
Proof. vm_compute. reflexivity. Qed.
Theorem sq26_confusion_fail : confusion_ok 26 (sq_sbox 26) = false.
Proof. vm_compute. reflexivity. Qed.

(** The predicate is DERIVED from the theorem, not merely coincident: [sbox_nonlinear m f = true]
    is definitionally [du m f < m], the property [has_du_below] the DDT framework names.  So a
    [= true] score is a genuine [has_du_below] certificate. *)
Theorem sbox_nonlinear_iff_du_below :
  forall m f, sbox_nonlinear m f = true <-> has_du_below m f.
Proof.
  intros m f. unfold sbox_nonlinear, has_du_below. apply Z.ltb_lt.
Qed.

(** ** 2. Constraint (2): diffusion must MIX values (branch >= 2) — a one-round avalanche probe

    THEORY sec 8 item 2: "Pure Sym(n) transposition has branch 1 and gives no avalanche; the mixing
    must be Hill-linear or fractionating so one input reaches many outputs."  The decidable face is a
    SPREAD count: flip input position 0 and count how many OUTPUT positions of the layer change.  A
    branch-1 permutation moves the single active symbol to exactly ONE output ([spread_count = 1]); a
    branch>=2 mixing layer (Glacis-2's [mix]) reaches TWO ([mixcol_spread_pos0]).  So the predicate is
    "[spread_count >= 2]". *)

(** Number of positions at which two equal-length blocks differ. *)
Fixpoint diff_positions (a b : list Z) : nat :=
  match a, b with
  | x :: xs, y :: ys => (if Z.eqb x y then 0 else 1) + diff_positions xs ys
  | _, _ => 0
  end.

(** [spread_count layer base] = how many output positions of [layer] change when input position 0 is
    flipped ([+1 mod 26]) on the block [base].  The one-symbol avalanche of the layer. *)
Definition flip0 (base : list Z) : list Z :=
  match base with
  | x :: xs => ((x + 1) mod 26) :: xs
  | [] => []
  end.
Definition spread_count (layer : list Z -> list Z) (base : list Z) : nat :=
  diff_positions (layer base) (layer (flip0 base)).

(** A mixing layer PASSES constraint (2) on a probe block iff its one-symbol spread is >= 2 (a single
    active input reaches at least two outputs — the value-spreading a permutation lacks). *)
Definition mixing_spreads (layer : list Z -> list Z) (base : list Z) : bool :=
  Nat.leb 2 (spread_count layer base).

(** *** The two candidate mixing layers, as concrete block functions.

    [mix_layer] is Glacis-2's MixColumns [mix] (branch >= 2, [mixcol_branch_two]).  [perm_layer] is a
    pure position permutation [apply_perm 0 diff8] — Glacis's KNOWN-BAD branch-1 diffusion. *)
Definition mix_layer (b : list Z) : list Z := mix b.
Definition perm_layer (b : list Z) : list Z := apply_perm 0%Z diff8 b.

(** A concrete probe block of 8 residues. *)
Definition probe8 : list Z := [3; 7; 2; 5; 11; 0; 17; 9]%Z.

(** ACCEPT: the MixColumns layer spreads a single input flip to 2 outputs (branch >= 2). *)
Theorem mix_layer_spreads_true : mixing_spreads mix_layer probe8 = true.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE (known failure #3, branch-1 permutation): the position permutation moves the single active
    symbol to exactly ONE output — [spread_count = 1], so [mixing_spreads = false].  The loop
    rediscovers Glacis's "no avalanche" diffusion failure (THEORY sec 7 / sec 17). *)
Theorem perm_layer_spreads_false : mixing_spreads perm_layer probe8 = false.
Proof. vm_compute. reflexivity. Qed.

(** The permutation's spread is EXACTLY 1 (one active in -> one active out): the concrete branch-1
    witness the predicate rejects. *)
Theorem perm_layer_spread_is_one : spread_count perm_layer probe8 = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(** The MixColumns layer's spread is 2 (one active in -> two active out): the branch>=2 witness. *)
Theorem mix_layer_spread_is_two : spread_count mix_layer probe8 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(** The one-round spread predicate is BACKED by the general branch theorem: Glacis-2's [mix] realizes
    [mixcol_branch_two] (invertibility => every nonzero input column difference forces an active
    output).  So [mixing_spreads mix_layer _ = true] is not a numerical accident — it is the decidable
    shadow of a proved-for-all-differences branch-number fact.  We re-export the guarantee here to make
    that link explicit at the constraint level. *)
Theorem mixing_branch_ge2_guarantee :
  forall x1 y1 x2 y2,
    in_range 26 x1 -> in_range 26 y1 -> in_range 26 x2 -> in_range 26 y2 ->
    (x1 <> x2 \/ y1 <> y2) ->
    (fst (mixcol (x1, y1)) <> fst (mixcol (x2, y2))
     \/ snd (mixcol (x1, y1)) <> snd (mixcol (x2, y2))).
Proof. exact mixcol_branch_two. Qed.

(** ** 3. Constraint (4): keystream must avoid linear (public/predictable) state

    THEORY sec 8 item 4: "A linear-recurrence generator is solved from its output".  The design-time
    checkable proxy is a KEYED/NON-PUBLIC flag on the keystream generator: a generator whose state
    transition is a fixed public linear map (LFG/LFSR) is refuted; a keyed feedback path is admitted.
    We model this at the checklist granularity as a boolean the candidate declares and the loop
    honours (the deep dynamic test — recovering the seed from output — is [lfg_raw_linear] in
    Keystream.v, out of scope for a single-number score). *)

Inductive keystream_kind := PublicLinear | KeyedFeedback.

Definition keystream_ok (k : keystream_kind) : bool :=
  match k with PublicLinear => false | KeyedFeedback => true end.

Theorem keyed_keystream_ok : keystream_ok KeyedFeedback = true.
Proof. reflexivity. Qed.
Theorem public_linear_keystream_fail : keystream_ok PublicLinear = false.
Proof. reflexivity. Qed.

(** ** 4. Constraint (5): Shannon position — a short key is provably not perfectly secret

    THEORY sec 8 item 5: perfect secrecy needs [|K| >= |M|] ([shannon_short_key_not_secret]).  A
    computer cipher deliberately sits BELOW that line; the checkable score is simply whether the
    design DECLARES its Shannon position honestly (key length vs message length), not a claim to
    perfect secrecy.  We encode the decidable comparison [key_symbols >=? msg_symbols] — [true] only
    for an OTP-scale key. *)

Definition perfectly_secret_possible (key_symbols msg_symbols : Z) : bool :=
  key_symbols >=? msg_symbols.

(** A short-key computer cipher is HONESTLY below Shannon (score [false]); an OTP-scale key can meet
    it (score [true]).  Either is admissible so long as the design DECLARES it — the loop records the
    position rather than requiring secrecy. *)
Theorem short_key_not_perfect : perfectly_secret_possible 8 1000 = false.
Proof. reflexivity. Qed.
Theorem otp_scale_can_be_perfect : perfectly_secret_possible 1000 1000 = true.
Proof. reflexivity. Qed.

(** ** 5. The composite ACCEPT predicate: a candidate cipher passes iff ALL relevant constraints hold

    A candidate is (S-box function + modulus, mixing layer + probe block, keystream kind, Shannon
    declaration).  It is ACCEPTED iff confusion (constraint 1), diffusion (constraint 2), and
    keystream (constraint 4) all pass.  (Constraint 3 — compose + iterate with an avalanche bound —
    is the SPN round structure already discharged by [glacis2_roundtrip] + the wide-trail bound;
    constraint 5 is a recorded position, not a gate.)  This single boolean is the loop's verdict. *)

Definition candidate_accept
    (m : Z) (sbox : Z -> Z)
    (layer : list Z -> list Z) (probe : list Z)
    (ks : keystream_kind) : bool :=
  andb (confusion_ok m sbox)
       (andb (mixing_spreads layer probe)
             (keystream_ok ks)).

(** *** The generative-design verdicts, machine-checked.

    ACCEPT: a non-trivial construction — Glacis-2's nonlinear [sbox8] + the branch>=2 MixColumns
    layer + a keyed feedback keystream — is ACCEPTED, with a real certificate ([sbox8_du] = 5 < 26
    via [confusion_ok], [mixcol_branch_two] via [mixing_spreads], keyed keystream). *)
Theorem glacis2_candidate_accepted :
  candidate_accept 26 sbox8_fn mix_layer probe8 KeyedFeedback = true.
Proof. vm_compute. reflexivity. Qed.

(** A SECOND accepted construction (the keyed-lookup alphabet, DU = 10 < 26, same mixing) — showing
    the loop accepts a family, not a single hard-coded point. *)
Theorem kwperm_candidate_accepted :
  candidate_accept 26 kwperm_fn mix_layer probe8 KeyedFeedback = true.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE: the same nonlinear S-box + mixing, but with the KNOWN-BAD branch-1 PERMUTATION diffusion,
    is REFUTED (no avalanche) — the loop rejects Glacis's permutation-only design. *)
Theorem perm_diffusion_candidate_refuted :
  candidate_accept 26 sbox8_fn perm_layer probe8 KeyedFeedback = false.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE: nonlinear S-box + good mixing, but a PUBLIC-LINEAR keystream, is REFUTED (linear state). *)
Theorem public_keystream_candidate_refuted :
  candidate_accept 26 sbox8_fn mix_layer probe8 PublicLinear = false.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE (even-modulus x^2): the honest surprise, at the full-candidate level — [x^2 mod 26] as the
    S-box is REFUTED even with good mixing and keyed keystream, because [confusion_ok] fails. *)
Theorem sq26_candidate_refuted :
  candidate_accept 26 (sq_sbox 26) mix_layer probe8 KeyedFeedback = false.
Proof. vm_compute. reflexivity. Qed.

(** REFUTE (affine): an affine S-box is REFUTED at the candidate level. *)
Theorem affine_candidate_refuted :
  candidate_accept 26 (affine_sbox 26 5 3) mix_layer probe8 KeyedFeedback = false.
Proof. vm_compute. reflexivity. Qed.
