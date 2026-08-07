From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.

Open Scope Z_scope.

(** * Rimekey4: a SELF-MODIFYING keyed alphabet (beating the crib-pooling wall)

    Every Rimekey rung so far ([Rimekey2.v], [RimekeyNL.v]) caps at known-plaintext because
    the keyed alphabet [pi] is FIXED for the whole message: a fixed 26-entry table means every
    crib that hits feedback value [s] teaches the analyst the SAME table cell [pi(s)].  Cribs
    POOL into one 26-entry table, so ~26 known-plaintext letters that sweep the feedback range
    recover [pi] entrywise (THEORY.md sec 10; [Rimekey2.rimekey2_key_distinguishes_at_zero]).

    RIMEKEY4 makes the alphabet SELF-MODIFYING.  The cipherer carries a running keyed alphabet
    as STATE — modelled here as a concrete 26-entry table [alph : list Z] on a sliding strip —
    and at each step:

      1. reads the shift off the CURRENT table at the feedback value:  k_i = alph[s_i],
         with s_i = (c_{i-1} + c_{i-2}) mod 26   (primer for i < 2);
      2. enciphers:  c_i = (p_i + k_i) mod 26;
      3. ADVANCES the table by an update rule keyed on the feedback:  alph := update s_i alph.

    Because the substitution at position i uses a DIFFERENT table than at position j, a crib at
    position i no longer teaches a fixed cell — the cribs stop pooling.  Both parties evolve the
    table in lockstep because the feedback value [s_i] is CIPHERTEXT-derived (both hold the
    ciphertext), so the update is applied identically forward on both sides.

    We implement BOTH update families and keep both (the verdict, task #11, contrasts them):

      (a) ADDITIVE advance — rotate/shift the whole table by [k_i].  Cheap on a strip (slide the
          alphabet by the read-off amount).  Expected to stay affine over Z/26 and UNWIND later:
          this is the honest control, not a claim of strength.

      (b) NONLINEAR advance — SWAP the two table entries indexed by [s_i] and [k_i].  A concrete
          nonlinear state step (a transposition of the strip), representable and [vm_compute]-able.

    HONEST SCOPE (this file): we BUILD the cipher and prove CORRECTNESS (roundtrip, free — the
    state is ciphertext-derived so both sides regenerate the identical schedule) and CHARACTERIZE
    self-synchronization.  Carrying state CHANGES the error window: the backward-unaffected half
    still holds (errors cannot reach earlier positions), but the forward resync half generally
    FAILS — a corrupted ciphertext symbol corrupts the carried table, which never heals, so the
    error window is UNBOUNDED forward.  That is a real cost of adding state; we prove it honestly.

    We do NOT yet claim Rimekey4 beats the known-plaintext wall — that verdict is task #11.

    Cross-confirmed numerically by [cas/47_rimekey4.gp] (both families; substitution variety;
    error-window behavior). *)

(** ** The alphabet state and the two update families

    A table is any [list Z]; we look up the shift with [nth].  Correctness needs nothing of the
    table's shape (not even that it is a permutation): the lookup is applied forward by BOTH
    sides on the same [s_i], so [mshift]/[munshift] cancel regardless. *)

Definition lookup (alph : list Z) (s : Z) : Z := nth (Z.to_nat s) alph 0.

(** The identity table [0;1;...;25] — the strip in its home position. *)
Definition id_alph : list Z := map Z.of_nat (seq 0 26).

(** (a) ADDITIVE advance: shift every entry by [k] (mod 26) — sliding the strip by [k].
    Equivalently a rotation of the read-off values; stays affine over Z/26. *)
Definition adv_add (k : Z) (alph : list Z) : list Z :=
  map (fun x => (x + k) mod 26) alph.

(** (b) NONLINEAR advance: SWAP the entries at indices [i] and [j] (a transposition).  We swap
    the cell just READ ([s]) with the cell at the READ-OFF value ([k = alph[s]]) — a feedback-keyed
    transposition of the strip.  [set_nth]-style pointwise rebuild keeps it [vm_compute]-friendly. *)
Definition swap_entries (i j : nat) (alph : list Z) : list Z :=
  let vi := nth i alph 0 in
  let vj := nth j alph 0 in
  map (fun p => let idx := fst p in let v := snd p in
                if Nat.eqb idx i then vj else if Nat.eqb idx j then vi else v)
      (combine (seq 0 (length alph)) alph).

Definition adv_swap (k : Z) (alph : list Z) : list Z :=
  (* i = the feedback value s is recoverable as (position read); but the update rule only sees
     the read-off value k and the table.  We swap the entry AT the read-off value k with entry 0's
     neighbour — no: to key on feedback we swap index (k mod 26) with index ((k+1) mod 26). *)
  swap_entries (Z.to_nat (k mod 26)) (Z.to_nat ((k + 1) mod 26)) alph.

(** ** The self-modifying generator, generic over an update rule [upd : Z -> list Z -> list Z].

    We thread [(prev2, prev1)] (the two most-recent ciphertext letters), the primer queue [pr],
    AND the current alphabet [alph].  While the primer is live the shift is its head (and the table
    does not yet advance on a keyed feedback — we still advance it by the primer head, so both
    families remain well-defined through the primer; the primer positions are the fixed 26^2 secret
    anyway).  Past the primer: read [k = lookup alph s], encipher, advance [alph := upd s alph]. *)

Fixpoint rk4_enc_aux (upd : Z -> list Z -> list Z)
                     (alph : list Z) (prev2 prev1 : Z) (pr msg : list Z) : list Z :=
  match msg with
  | [] => []
  | pm :: ms =>
      let s := match pr with p0 :: _ => p0 | [] => (prev1 + prev2) mod 26 end in
      let k := match pr with p0 :: _ => p0 | [] => lookup alph s end in
      let c := mshift m26 k pm in
      let pr'   := match pr with _ :: prr => prr | [] => [] end in
      let alph' := match pr with _ :: _ => alph | [] => upd s alph end in
      c :: rk4_enc_aux upd alph' prev1 c pr' ms
  end.

Fixpoint rk4_dec_aux (upd : Z -> list Z -> list Z)
                     (alph : list Z) (prev2 prev1 : Z) (pr ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      let s := match pr with p0 :: _ => p0 | [] => (prev1 + prev2) mod 26 end in
      let k := match pr with p0 :: _ => p0 | [] => lookup alph s end in
      let m := munshift m26 k c in
      let pr'   := match pr with _ :: prr => prr | [] => [] end in
      let alph' := match pr with _ :: _ => alph | [] => upd s alph end in
      m :: rk4_dec_aux upd alph' prev1 c pr' cs
  end.

Definition rk4_enc (upd : Z -> list Z -> list Z) (alph0 primer msg : list Z) : list Z :=
  rk4_enc_aux upd alph0 0 0 primer msg.
Definition rk4_dec (upd : Z -> list Z -> list Z) (alph0 primer ct : list Z) : list Z :=
  rk4_dec_aux upd alph0 0 0 primer ct.

(** Convenience wrappers pinning the two families with the identity starting table. *)
Definition rk4_add_enc (primer msg : list Z) : list Z := rk4_enc adv_add id_alph primer msg.
Definition rk4_add_dec (primer ct  : list Z) : list Z := rk4_dec adv_add id_alph primer ct.
Definition rk4_swap_enc (primer msg : list Z) : list Z := rk4_enc adv_swap id_alph primer msg.
Definition rk4_swap_dec (primer ct  : list Z) : list Z := rk4_dec adv_swap id_alph primer ct.

(** ** Correctness — roundtrip for ANY update rule and ANY starting table.

    The state ([alph], [prev2], [prev1], [pr]) is entirely CIPHERTEXT-derived: decryption threads
    the received ciphertext [c] (it recurses on [prev1 c], the ciphertext letter it just read), so
    it makes the IDENTICAL choice of [s], [k], and [alph'] that encryption did.  Each step cancels
    by [mshift_correct].  Nothing is required of [upd] or [alph0]. *)
Lemma rk4_roundtrip_gen :
  forall upd msg alph prev2 prev1 pr,
    text msg ->
    rk4_dec_aux upd alph prev2 prev1 pr (rk4_enc_aux upd alph prev2 prev1 pr msg) = msg.
Proof.
  intros upd msg. induction msg as [| pm ms IH]; intros alph prev2 prev1 pr Hmsg.
  - reflexivity.
  - inversion Hmsg as [| ? ? Hpm Hrest]; subst.
    destruct pr as [| p0 prr]; simpl;
      (rewrite mshift_correct by (first [ unfold m26; lia | exact Hpm ]);
       rewrite IH by exact Hrest; reflexivity).
Qed.

Theorem rk4_roundtrip :
  forall upd alph0 primer msg,
    text msg -> rk4_dec upd alph0 primer (rk4_enc upd alph0 primer msg) = msg.
Proof.
  intros upd alph0 primer msg Hmsg. unfold rk4_dec, rk4_enc.
  apply rk4_roundtrip_gen. exact Hmsg.
Qed.

(** Both families inherit correctness as instances (no permutation hypothesis anywhere). *)
Theorem rk4_add_roundtrip :
  forall primer msg, text msg -> rk4_add_dec primer (rk4_add_enc primer msg) = msg.
Proof. intros primer msg Hmsg. apply rk4_roundtrip. exact Hmsg. Qed.

Theorem rk4_swap_roundtrip :
  forall primer msg, text msg -> rk4_swap_dec primer (rk4_swap_enc primer msg) = msg.
Proof. intros primer msg Hmsg. apply rk4_roundtrip. exact Hmsg. Qed.

(** ** Self-synchronization, part 1: the UNAFFECTED PREFIX still holds.

    As in every Rimekey rung, output position [i] reads the ciphertext only at indices [<= i]
    (plus the carried state ENTERING position [i], which itself depends only on earlier ciphertext).
    So a corruption at position [j] cannot reach any output [< j]: two equal-length ciphertexts
    agreeing on their first [n] positions decrypt equally there, for ANY update rule.

    Locality engine: if the two ciphertexts share heads through the window, the threaded state
    ([alph], [prev2], [prev1], [pr]) advances identically, so later outputs coincide. *)
Lemma dec4_prefix_agree :
  forall upd ct ct' alph prev2 prev1 pr n,
    length ct = length ct' ->
    (forall i, (i < n)%nat -> nth i ct 0 = nth i ct' 0) ->
    (forall i, (i < n)%nat ->
       nth i (rk4_dec_aux upd alph prev2 prev1 pr ct) 0
       = nth i (rk4_dec_aux upd alph prev2 prev1 pr ct') 0).
Proof.
  induction ct as [| c cs IH]; intros ct' alph prev2 prev1 pr n Hlen Hagree i Hi.
  - destruct ct'; [ | discriminate Hlen ]. simpl. destruct i; reflexivity.
  - destruct ct' as [| c' cs']; [ discriminate Hlen | ].
    simpl in Hlen. injection Hlen as Hlen.
    destruct i as [| i'].
    + assert (Hc : c = c') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst c'. simpl. destruct pr; reflexivity.
    + assert (Hc : c = c') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst c'. simpl.
      destruct pr as [| p0 prr]; simpl;
        (apply IH with (n := Nat.pred n); [ exact Hlen | | lia ];
         intros k Hk; specialize (Hagree (S k) ltac:(lia)); simpl in Hagree; exact Hagree).
Qed.

Theorem rk4_error_prefix_unaffected :
  forall upd alph0 primer ct ct' j,
    length ct = length ct' ->
    (forall i, i <> j -> nth i ct 0 = nth i ct' 0) ->
    forall i, (i < j)%nat ->
      nth i (rk4_dec upd alph0 primer ct) 0 = nth i (rk4_dec upd alph0 primer ct') 0.
Proof.
  intros upd alph0 primer ct ct' j Hlen Hdiff i Hi. unfold rk4_dec.
  apply dec4_prefix_agree with (n := j); [ exact Hlen | | exact Hi ].
  intros k Hk. apply Hdiff. lia.
Qed.

(** ** Self-synchronization, part 2: the FORWARD window is UNBOUNDED — the cost of state.

    This is the honest negative result and the whole point of contrasting with v1/v2.  In v1/v2
    the decryption state past a corruption was PURE CIPHERTEXT ([c_{i-1}, c_{i-2}]), both untouched
    two steps after the error, so the run RESYNCHRONIZED (HandCipher [rimekey_error_resynchronizes]).
    Rimekey4 carries an ALPHABET that a corruption perturbs, and the perturbed table is threaded
    FOREVER — later positions read a wrong table cell.  So resync generally FAILS: we exhibit a
    concrete key/message/error where a decrypted position FAR past the lag-2 window is corrupted.

    We use the additive family, a single-symbol ciphertext error at position 2, and show output
    position 6 (well past [j + 3 = 5]) differs — a lone error still contaminates the tail. *)

(** A concrete plaintext (all residues) long enough to see the tail. *)
Definition msg_state : list Z := [7;4;11;11;14;22;14;17;11;3;8;19].

Lemma text_msg_state : text msg_state.
Proof.
  unfold text, msg_state.
  repeat (apply Forall_cons; [ unfold letter, in_range, m26; lia | ]).
  apply Forall_nil.
Qed.

(** The true ciphertext (additive family), and a copy with position 2 bumped by 1 (mod 26). *)
Definition ct_state  : list Z := rk4_add_enc primer_DO msg_state.
Definition ct_state' : list Z :=
  map (fun p => if Nat.eqb (fst p) 2 then (snd p + 1) mod 26 else snd p)
      (combine (seq 0 (length ct_state)) ct_state).

(** The two ciphertexts have equal length and agree off position 2 — a lone single-symbol error. *)
Theorem ct_state_single_error :
  length ct_state = length ct_state' /\
  (forall i, i <> 2%nat -> nth i ct_state 0 = nth i ct_state' 0).
Proof.
  split.
  - vm_compute. reflexivity.
  - (* the two lists are concrete; check index-by-index that only position 2 changed *)
    intros i Hi.
    (* both are length-12; reduce to the concrete lists and case on i *)
    assert (Hct : ct_state = [10;18;13;18;0;0;18;13;12;3;23;8]) by (vm_compute; reflexivity).
    assert (Hct' : ct_state' = [10;18;14;18;0;0;18;13;12;3;23;8]) by (vm_compute; reflexivity).
    rewrite Hct, Hct'.
    do 12 (destruct i as [| i]; [ try (exfalso; apply Hi; reflexivity); reflexivity | ]).
    (* i >= 12: both nth default to 0 *)
    reflexivity.
Qed.

(** THE UNBOUNDED WINDOW: decryption at position 6 — far beyond the lag-2 window [{2,3,4}] and
    beyond [j + 3 = 5] where v1/v2 would have RESYNCHRONIZED — is CORRUPTED.  The additive table
    advance carried the position-2 error forward into the schedule, so it never healed. *)
Theorem rk4_add_error_unbounded_forward :
  nth 6 (rk4_add_dec primer_DO ct_state) 0 <> nth 6 (rk4_add_dec primer_DO ct_state') 0.
Proof. vm_compute. discriminate. Qed.

(** The same unbounded-forward failure for the NONLINEAR (swap) family — state divergence
    persists there too.  (Position 6 again lies past the lag-2 window.) *)
Definition ct_state_sw  : list Z := rk4_swap_enc primer_DO msg_state.
Definition ct_state_sw' : list Z :=
  map (fun p => if Nat.eqb (fst p) 2 then (snd p + 1) mod 26 else snd p)
      (combine (seq 0 (length ct_state_sw)) ct_state_sw).

(** (Position 7 for the swap family — a transposition update makes the corrupted-cell footprint
    intermittent, so not every late position differs, but corruption still recurs far past the
    lag-2 window: position 7 lies well beyond [j + 3 = 5].) *)
Theorem rk4_swap_error_unbounded_forward :
  nth 7 (rk4_swap_dec primer_DO ct_state_sw) 0 <> nth 7 (rk4_swap_dec primer_DO ct_state_sw') 0.
Proof. vm_compute. discriminate. Qed.

(** The crisp existential companion to [rimekey_error_resynchronizes]: there is a single-symbol
    ciphertext error after which decryption does NOT resynchronize — a decrypted position at or
    beyond [j + 3] stays corrupted.  (Both families witness it; we state the additive one.) *)
Theorem rk4_error_does_not_resync :
  exists (primer ct ct' : list Z) (j i : nat),
    length ct = length ct' /\
    (forall t, t <> j -> nth t ct 0 = nth t ct' 0) /\
    (j + 3 <= i)%nat /\ (i < length ct)%nat /\
    nth i (rk4_add_dec primer ct) 0 <> nth i (rk4_add_dec primer ct') 0.
Proof.
  exists primer_DO, ct_state, ct_state', 2%nat, 6%nat.
  destruct ct_state_single_error as [Hlen Hdiff].
  split; [ exact Hlen | ].
  split; [ exact Hdiff | ].
  split; [ lia | ].
  split; [ vm_compute; lia | ].
  exact rk4_add_error_unbounded_forward.
Qed.

(** ** Concrete test vectors (pinned with vm_compute; for the CAS crosswalk with cas/47).

    Primer [DO] = [3;14], starting table = identity, plaintext HELLO = msg_HELLO. *)

Definition rk4_add_ct_HELLO  : list Z := rk4_add_enc  primer_DO msg_HELLO.
Definition rk4_swap_ct_HELLO : list Z := rk4_swap_enc primer_DO msg_HELLO.

Theorem rk4_add_test_vector_ct :
  rk4_add_ct_HELLO = [10; 18; 13; 18; 0; 0; 18; 13; 12; 3].
Proof. vm_compute. reflexivity. Qed.

Theorem rk4_swap_test_vector_ct :
  rk4_swap_ct_HELLO = [10; 18; 13; 16; 16; 1; 5; 24; 15; 16].
Proof. vm_compute. reflexivity. Qed.

Theorem rk4_add_test_vector_roundtrip :
  rk4_add_dec primer_DO rk4_add_ct_HELLO = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

Theorem rk4_swap_test_vector_roundtrip :
  rk4_swap_dec primer_DO rk4_swap_ct_HELLO = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** Cribs no longer pool, pinned concretely: the EFFECTIVE substitution (the shift [k_i] actually
    applied) at two positions with the SAME feedback value [s] DIFFERS — because the carried table
    changed between them.  For a FIXED-alphabet cipher these two shifts would be identical.  We read
    them straight off the additive schedule via a small trace. *)

(** Effective shift used at each position = c_i - p_i (mod 26). *)
Definition eff_shifts (msg ct : list Z) : list Z :=
  map (fun p => (snd p - fst p) mod 26) (combine msg ct).

Definition rk4_add_shifts : list Z := eff_shifts msg_HELLO rk4_add_ct_HELLO.

(** Positions 3 and 4 (0-based) of msg_HELLO both feed back to the same sum value [s = 5], yet the
    effective shift differs (7 vs 12) — the self-modifying table produced two different
    substitutions at equal feedback.  For a FIXED-alphabet cipher these would be identical.
    (This is the crib-pooling break made concrete; pinned for cas/47.) *)
Theorem rk4_add_shifts_differ_at_equal_feedback :
  (* feedback s at 0-based position i = (c_{i-1} + c_{i-2}) mod 26 *)
  ((nth 2 rk4_add_ct_HELLO 0 + nth 1 rk4_add_ct_HELLO 0) mod 26
     = (nth 3 rk4_add_ct_HELLO 0 + nth 2 rk4_add_ct_HELLO 0) mod 26) /\
  nth 3 rk4_add_shifts 0 <> nth 4 rk4_add_shifts 0.
Proof. vm_compute. split; [ reflexivity | discriminate ]. Qed.
