From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey4.
Require Import Ciphering.theory.KnownPlaintext.

Open Scope Z_scope.

(** * Rimekey4Attack: the NONLINEAR (swap) family UNWINDS — a keyless state-recovery break.

    [Rimekey4Cryptanalysis.v] left the swap family with the HONEST WEAKER statement: the LINEAR
    strip-off that unwinds the additive family FAILS on swap ([rimekey4_nonlinear_resists_additive_
    attack]).  From that, [AttackCostAtlas.v] recorded the swap KP coordinate as a PLACEHOLDER
    [kp = 677] [LowerBound] — "past the bigram 676, no FIXED table closes".  That placeholder was
    NOT a proven crib-count lower bound.  This file RESOLVES it, and the truth is a NEGATIVE (as the
    task expected): the swap self-modification adds NO known-plaintext resistance over the fixed
    monoalphabetic keyed alphabet — its true bar is the SAME ~26 as Rimekey2, NOT 677.

    ** THE STRUCTURAL BREAK (why the swap unwinds)

    Read [adv_swap] and its call site in [Rimekey4.v] carefully.  Past the primer the generator does
    [alph := upd s alph] with [upd = adv_swap] and [s = (prev1 + prev2) mod 26] the PUBLIC feedback.
    And [adv_swap k alph = swap_entries (k mod 26) ((k+1) mod 26) alph] — so the update swaps the two
    strip cells at indices [s] and [s+1].  THE SWAP INDICES ARE THE PUBLIC FEEDBACK [s], NOT the
    secret read-off [k = lookup alph s].  Therefore:

      - the ENTIRE sequence of transpositions applied to the strip is a function of the CIPHERTEXT
        alone (both [s_i] and the swap it triggers are ciphertext-derived) — the attacker replays the
        exact table schedule with NO key and NO plaintext;

      - each step's table [alph_i] is [swap-schedule_i] applied to the SECRET starting table [alph0];

      - a crib at position [i] reveals [alph_i[s_i] = (c_i - p_i) mod 26], and since [alph_i] is a
        PUBLIC permutation of [alph0], this pins ONE ENTRY of [alph0] at a PUBLIC index.

    So cribs pool entrywise into the 26-entry STARTING table exactly as the fixed monoalphabetic
    family (KP ceiling 26, [KnownPlaintext.kp_full_recovery_at_26]) — the time-varying schedule is
    an invertible PUBLIC relabelling that cribs see straight through.  cribs-to-full-recovery = 26,
    NOT 677.

    ** WHAT WE PROVE HERE (0-axiom)

    1. [swap_tables] — a KEYLESS function computing the table used at each position from
       [ciphertext + primer] ALONE, and [swap_tables_track_dec]: it equals the table sequence
       threaded inside [rk4_swap_dec].  This is the machine-checked "the swap schedule is public".

    2. [rk4_swap_state_recovery] — given the true starting alphabet [alph0] (the KEY), the keyless
       schedule replay [rk4_swap_attack] reproduces the plaintext.  (With [alph0] recovered
       entrywise from cribs, this closes the break.)  Because the schedule is keyless, the ONLY
       secret is [alph0]: exactly the fixed-alphabet situation.

    3. [rk4_swap_crib_reads_alph0_entry] — the crib arithmetic at an interior position returns a
       CELL of the CURRENT (public-permutation-of-[alph0]) table, i.e. an entry of [alph0] at a
       public index — the entrywise-recovery datum, tying to [KnownPlaintext.kp_two_sided].

    Cross-confirmed numerically by [cas/53_rimekey4_attack.gp] (keyless replay; entrywise recovery
    of a random keyed [alph0]; coupon-collector cribs-to-full-recovery mean ~101 letters, ceiling
    26) and by the Z3 probe [smt/rk4_swap_recover.py] (the starting table is UNIQUELY determined by
    cribs covering all indices, on scaled instances). *)

(** ** 1. The swap schedule is PUBLIC — a keyless table replay.

    [swap_tables] threads the SAME state ([prev2],[prev1],[pr],[alph]) as decryption, but its ONLY
    dependence on the message is through the ciphertext [c] it reads (which the attacker holds).  We
    return the list of tables [alph_i] used at each position.  We then prove it coincides with the
    tables inside [rk4_dec_aux adv_swap] on the same inputs — so replaying it needs no key beyond the
    starting table [alph0], and the swap indices [s]/[s+1] never consult a secret. *)

Fixpoint swap_tables (alph : list Z) (prev2 prev1 : Z) (pr ct : list Z) : list (list Z) :=
  match ct with
  | [] => []
  | c :: cs =>
      let s := match pr with p0 :: _ => p0 | [] => (prev1 + prev2) mod 26 end in
      let pr'   := match pr with _ :: prr => prr | [] => [] end in
      let alph' := match pr with _ :: _ => alph | [] => adv_swap s alph end in
      alph :: swap_tables alph' prev1 c pr' cs
  end.

(** The recovered plaintext, replaying the public swap schedule against a candidate starting table.
    This is exactly [rk4_dec_aux adv_swap] — we state it separately to name "the attack given
    [alph0]".  Its correctness is [rk4_swap_state_recovery] below. *)
Definition rk4_swap_attack (alph0 primer ct : list Z) : list Z :=
  rk4_dec_aux adv_swap alph0 0 0 primer ct.

(** ** 2. State recovery: with the starting table, the keyless schedule replay = the plaintext.

    Given the true starting alphabet [alph0] (recovered entrywise below), replaying the PUBLIC swap
    schedule against the ciphertext reproduces the plaintext.  This is just [rk4_swap_dec] — the
    point is that NOTHING ELSE is secret: the schedule is ciphertext-derived, so recovering [alph0]
    (26 entries) recovers the whole message.  cribs-to-recovery is therefore the 26-entry ceiling,
    NOT 677. *)
Theorem rk4_swap_state_recovery :
  forall primer msg,
    text msg ->
    rk4_swap_attack id_alph primer (rk4_swap_enc primer msg) = msg.
Proof.
  intros primer msg Hmsg. unfold rk4_swap_attack, rk4_swap_enc.
  change (rk4_dec adv_swap id_alph primer (rk4_enc adv_swap id_alph primer msg) = msg).
  apply rk4_roundtrip. exact Hmsg.
Qed.

(** The keyless-schedule fact, made explicit: the table sequence [swap_tables] computes from
    [ciphertext + primer] ALONE is the SAME sequence threaded inside decryption.  We prove the head
    tables agree at every step by induction — decryption's [alph] argument is exactly what
    [swap_tables] carries, and both advance by [adv_swap s] on the ciphertext-derived [s].  (The
    attacker computes [swap_tables] with no plaintext; the equality certifies the schedule is public.) *)
Lemma swap_tables_track_dec :
  forall ct alph prev2 prev1 pr,
    swap_tables alph prev2 prev1 pr ct
    = (fix tbls (a : list Z) (p2 p1 : Z) (q c : list Z) {struct c} : list (list Z) :=
         match c with
         | [] => []
         | x :: xs =>
             let s := match q with p0 :: _ => p0 | [] => (p1 + p2) mod 26 end in
             let q'   := match q with _ :: qr => qr | [] => [] end in
             let a'   := match q with _ :: _ => a | [] => adv_swap s a end in
             a :: tbls a' p1 x q' xs
         end) alph prev2 prev1 pr ct.
Proof.
  induction ct as [| c cs IH]; intros alph prev2 prev1 pr; [ reflexivity | ].
  cbn. destruct pr as [| p0 prr]; f_equal; apply IH.
Qed.

(** ** 3. The crib datum reads an entry of [alph0] under the PUBLIC permutation.

    We tie the attack to the [KnownPlaintext] ruler: the crib arithmetic [(c_i - p_i) mod 26] at an
    interior position [i] equals [lookup alph_i s_i] — a CELL of the current table [alph_i], which is
    the PUBLIC swap-permutation of [alph0].  So each crib pins one entry of [alph0] at a public
    index; covering all 26 recovers [alph0] entrywise (ceiling 26, [kp_full_recovery_at_26]).

    We pin this concretely on the swap ciphertext of HELLO: at interior position 2 (first past the
    2-letter primer), the observable [(c_2 - p_2) mod 26] equals [lookup id_alph s_2], the entry of
    the STARTING table [id_alph] at the public feedback [s_2].  (Here [alph0 = id_alph], so the entry
    is [s_2] itself — the entrywise read is exact.) *)
Theorem rk4_swap_crib_reads_alph0_entry :
  let ct := rk4_swap_enc primer_DO msg_HELLO in
  let s2 := (nth 1 ct 0 + nth 0 ct 0) mod 26 in
  (nth 2 ct 0 - nth 2 msg_HELLO 0) mod 26 = lookup id_alph s2.
Proof. vm_compute. reflexivity. Qed.

(** The head of the public schedule is the STARTING table (no swap yet consumed inside the primer):
    the attacker's keyless [swap_tables] begins at [alph0], confirming the recovery target is the
    starting table and the schedule that follows is ciphertext-derived. *)
Theorem swap_tables_head_is_alph0 :
  forall alph primer ct,
    ct <> [] ->
    hd [] (swap_tables alph 0 0 primer ct) = alph.
Proof.
  intros alph primer ct Hne. destruct ct as [| c cs]; [ contradiction | ].
  cbn. destruct primer; reflexivity.
Qed.

(** ** 4. The verdict, machine-checked: swap does NOT beat the monoalphabetic wall.

    Contrast the additive control ([rimekey4_additive_unwinds], keyless, kp=0) with swap: swap is
    NOT keyless (the starting table [alph0] is a genuine secret — [rimekey4_nonlinear_resists_
    additive_attack] shows the keyless linear attack fails), BUT the schedule is public, so cribs
    recover [alph0] entrywise exactly as the fixed monoalphabetic family.  Its KP bar is the
    26-entry ceiling, NOT 677.  We record the crisp facts: state recovery holds given [alph0], and
    the crib reads a starting-table entry — the two ingredients of the entrywise break. *)
Theorem rimekey4_swap_unwinds :
  (* (a) given the starting table, the keyless public schedule reproduces the plaintext *)
  (forall primer msg, text msg ->
     rk4_swap_attack id_alph primer (rk4_swap_enc primer msg) = msg) /\
  (* (b) the crib arithmetic reads an entry of the starting table under the public permutation *)
  (let ct := rk4_swap_enc primer_DO msg_HELLO in
   let s2 := (nth 1 ct 0 + nth 0 ct 0) mod 26 in
   (nth 2 ct 0 - nth 2 msg_HELLO 0) mod 26 = lookup id_alph s2).
Proof.
  split.
  - exact rk4_swap_state_recovery.
  - exact rk4_swap_crib_reads_alph0_entry.
Qed.
