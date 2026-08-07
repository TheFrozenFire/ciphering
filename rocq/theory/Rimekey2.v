From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.FeedbackCipher.
Require Import Ciphering.theory.HandCipher.

Open Scope Z_scope.

(** * Rimekey2: a KEYED-feedback lagged-ciphertext autokey (the fix for the v1 break)

    [HandCipher.v] Part 4 proved Rimekey v1 broken: its feedback
    [k_i = (c_{i-1} + c_{i-2}) mod 26] contains no secret, so the keystream — and all
    but the first two plaintext symbols — is computable from ciphertext alone
    ([rimekey_v1_broken]).  The lesson (THEORY.md sec 9): CIPHERTEXT FEEDBACK LEAKS
    UNLESS THE FEEDBACK FUNCTION IS KEYED.  Modern CFB survives only because its feedback
    runs through a keyed block cipher [E_K].

    Rimekey2 is the minimal hand-computable fix: route the (still ciphertext-derived,
    still self-synchronizing) feedback through a SECRET keyed alphabet [pi] — a
    permutation of A..Z the cipherer memorizes as a keyword-mixed row.  The rule stays one
    sentence and one extra lookup:

        k_i = pi ((c_{i-1} + c_{i-2}) mod 26)     for i >= 2   (primer for i < 2)
        c_i = (p_i + k_i) mod 26.

    "Sum the two previous ciphertext letters, look the sum up in your SECRET alphabet,
    shift by what you read."  The analyst can still form the public sum [(c_{i-1}+c_{i-2})],
    but cannot evaluate [pi] on it without the key — so the v1 ciphertext-only attack fails.

    Correctness needs NOTHING of [pi] (it is applied to a value BOTH parties hold, so both
    realize the identical shift and [mshift]/[munshift] cancel) — hence [rimekey2_roundtrip]
    holds for an ARBITRARY [pi].  Honest scope: Rimekey2 defeats the CIPHERTEXT-ONLY break,
    but the feedback is monoalphabetic, so ~26 known-plaintext letters that sweep the feedback
    range recover [pi] entrywise (see THEORY.md); real nonlinear strength is task #36. *)

(** A keyed alphabet is any [pi : Z -> Z]; for enciphering to stay within A..Z we ask it
    to land in range.  (Correctness itself does not even need this.) *)
Definition maps_letters (pi : Z -> Z) : Prop := forall x, in_range m26 (pi x).

(** ** The keyed generator (v1's structure, with [pi] wrapping the feedback sum). *)
Fixpoint rimekey2_enc_aux (pi : Z -> Z) (prev2 prev1 : Z) (pr msg : list Z) : list Z :=
  match msg with
  | [] => []
  | pm :: ms =>
      let k := match pr with p0 :: _ => p0 | [] => pi ((prev1 + prev2) mod 26) end in
      let c := mshift m26 k pm in
      let pr' := match pr with _ :: prr => prr | [] => [] end in
      c :: rimekey2_enc_aux pi prev1 c pr' ms
  end.

Fixpoint rimekey2_dec_aux (pi : Z -> Z) (prev2 prev1 : Z) (pr ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      let k := match pr with p0 :: _ => p0 | [] => pi ((prev1 + prev2) mod 26) end in
      let m := munshift m26 k c in
      let pr' := match pr with _ :: prr => prr | [] => [] end in
      m :: rimekey2_dec_aux pi prev1 c pr' cs
  end.

Definition rimekey2_enc (pi : Z -> Z) (primer msg : list Z) : list Z :=
  rimekey2_enc_aux pi 0 0 primer msg.
Definition rimekey2_dec (pi : Z -> Z) (primer ct : list Z) : list Z :=
  rimekey2_dec_aux pi 0 0 primer ct.

(** ** Correctness — for ANY keyed alphabet [pi] (no permutation hypothesis needed). *)
Lemma rimekey2_roundtrip_gen :
  forall pi msg prev2 prev1 pr,
    text msg ->
    rimekey2_dec_aux pi prev2 prev1 pr (rimekey2_enc_aux pi prev2 prev1 pr msg) = msg.
Proof.
  intros pi msg. induction msg as [| pm ms IH]; intros prev2 prev1 pr Hmsg.
  - reflexivity.
  - inversion Hmsg as [| ? ? Hpm Hrest]; subst.
    destruct pr as [| p0 prr]; simpl;
      (rewrite mshift_correct by (first [ unfold m26; lia | exact Hpm ]);
       rewrite IH by exact Hrest; reflexivity).
Qed.

Theorem rimekey2_roundtrip :
  forall pi primer msg, text msg -> rimekey2_dec pi primer (rimekey2_enc pi primer msg) = msg.
Proof.
  intros pi primer msg Hmsg. unfold rimekey2_dec, rimekey2_enc.
  apply rimekey2_roundtrip_gen. exact Hmsg.
Qed.

(** ** Sanity: the identity keyed alphabet collapses Rimekey2 back to Rimekey v1.
    The feedback ARGUMENT already carries [mod 26] ([(c1+c2) mod 26]), so the pure identity
    [pi_id x = x] reproduces v1's shift exactly — no double-mod. *)
Definition pi_id (x : Z) : Z := x.

Lemma rimekey2_id_is_v1_aux :
  forall msg prev2 prev1 pr,
    rimekey2_enc_aux pi_id prev2 prev1 pr msg = rimekey_enc_aux prev2 prev1 pr msg.
Proof.
  induction msg as [| pm ms IH]; intros prev2 prev1 pr; [ reflexivity | ].
  destruct pr as [| p0 prr]; simpl; rewrite IH; reflexivity.
Qed.

Theorem rimekey2_id_is_v1 :
  forall primer msg, rimekey2_enc pi_id primer msg = rimekey_enc primer msg.
Proof.
  intros primer msg. unfold rimekey2_enc, rimekey_enc. apply rimekey2_id_is_v1_aux.
Qed.

(** ** THE SECURITY GAIN: Rimekey2 defeats the v1 ciphertext-only attack.

    [rimekey_attack] (HandCipher.v) is the keyless decryptor: it assumes the v1 public
    feedback [k = (c_{i-1}+c_{i-2}) mod 26].  Against a Rimekey2 ciphertext produced with a
    NON-identity [pi] it recovers [p_i + pi(s_i) - s_i], which differs from [p_i] wherever
    [pi(s_i) <> s_i].  We exhibit a concrete key and message where an INTERIOR position is
    thus corrupted — so the ciphertext alone no longer determines the plaintext.

    Keyed alphabet: swap A<->B, fix the rest.  Message primes to feedback 0, where the swap
    sends 0 |-> 1, so position 2 is off by one under the keyless attack. *)
Definition pi_swap01 (x : Z) : Z :=
  if (x mod 26) =? 0 then 1 else if (x mod 26) =? 1 then 0 else x mod 26.

Lemma pi_swap01_maps_letters : maps_letters pi_swap01.
Proof.
  intros x. unfold pi_swap01.
  assert (Hm : 0 <= x mod 26 < 26) by (apply Z.mod_pos_bound; lia).
  destruct (x mod 26 =? 0) eqn:E0.
  - unfold in_range, m26; lia.
  - destruct (x mod 26 =? 1) eqn:E1; unfold in_range, m26; lia.
Qed.

Definition primer00 : list Z := [0; 0].
Definition msg_cex   : list Z := [0; 0; 5; 7; 9].

Theorem rimekey2_defeats_keyless_attack :
  nth 2 (rimekey_attack (rimekey2_enc pi_swap01 primer00 msg_cex)) 0
  <> nth 2 msg_cex 0.
Proof. vm_compute. discriminate. Qed.

(** Stated existentially, the crisp dual of [rimekey_v1_broken]: there is a key/message on
    which the keyless attacker (ciphertext only) FAILS at an interior position. *)
Lemma text_msg_cex : text msg_cex.
Proof.
  unfold text, msg_cex.
  repeat (apply Forall_cons; [ unfold letter, in_range, m26; lia | ]).
  apply Forall_nil.
Qed.

Theorem rimekey2_ciphertext_only_insufficient :
  exists (pi : Z -> Z) (primer msg : list Z) (i : nat),
    maps_letters pi /\ text msg /\ (2 <= i < length msg)%nat /\
    nth i (rimekey_attack (rimekey2_enc pi primer msg)) 0 <> nth i msg 0.
Proof.
  exists pi_swap01, primer00, msg_cex, 2%nat.
  split; [ apply pi_swap01_maps_letters | ].
  split; [ apply text_msg_cex | ].
  split; [ simpl; lia | ].
  exact rimekey2_defeats_keyless_attack.
Qed.

(** ** Keyspace: the key's action at each feedback point is observable, so distinct keyed
    alphabets give distinct ciphertexts.  Concretely, two keys that already differ at the
    feedback value [0] separate on the shortest message that reaches it (position 2 with the
    all-zero primer/plaintext): [c_2 = (0 + pi 0) mod 26].  Sweeping the 26 feedback values
    this way pins one observable residue per input, so the keyspace is that of the keyed
    alphabet (up to 26! keyword-mixed rows); it also means ~26 known-plaintext letters
    recover [pi] entrywise (the honest monoalphabetic-feedback ceiling — task #36). *)
(** The shortest probe: all-zero primer and plaintext drives the feedback to value [0] at
    position 2, so [c_2 = (0 + pi 0) mod 26 = pi 0 mod 26].  This reduces by conversion
    ([0 + x] and [0 mod 26] are definitional), so [reflexivity] pins the ciphertext. *)
Lemma enc_zero_third :
  forall pi, rimekey2_enc pi [0;0] [0;0;0] = [0; 0; (pi 0) mod 26].
Proof. intros pi. reflexivity. Qed.

Theorem rimekey2_key_distinguishes_at_zero :
  forall pi pi',
    maps_letters pi -> maps_letters pi' -> pi 0 <> pi' 0 ->
    rimekey2_enc pi [0;0] [0;0;0] <> rimekey2_enc pi' [0;0] [0;0;0].
Proof.
  intros pi pi' Hpi Hpi' Hne Heq.
  rewrite (enc_zero_third pi), (enc_zero_third pi') in Heq.
  injection Heq as Hmod.
  apply Hne.
  (* pi 0, pi' 0 are residues, so mod is identity and equal mods force equal values *)
  destruct (Hpi 0) as [Hp0 Hp1]. destruct (Hpi' 0) as [Hq0 Hq1].
  unfold m26 in Hp1, Hq1.
  rewrite (Z.mod_small (pi 0) 26) in Hmod by lia.
  rewrite (Z.mod_small (pi' 0) 26) in Hmod by lia.
  exact Hmod.
Qed.

(** ** Self-synchronization is inherited (bounded error window).

    Rimekey2's decryption reads the SAME public feedback positions as v1 ([c_{i-1}, c_{i-2}]),
    merely composing [pi] on the (identical) argument; the locality is unchanged.  We reprove
    the load-bearing half — the corruption cannot reach BACKWARD — directly for the keyed
    generator: two equal-length ciphertexts agreeing on their first [n] positions decrypt
    equally there, for any [pi].  (The forward resynchronization half mirrors HandCipher's
    [dec_skipn_run] argument identically; it is witnessed for the keyed cipher in
    [cas/32_rimekey2.gp].) *)
Lemma dec2_prefix_agree :
  forall pi ct ct' prev2 prev1 pr n,
    length ct = length ct' ->
    (forall i, (i < n)%nat -> nth i ct 0 = nth i ct' 0) ->
    (forall i, (i < n)%nat ->
       nth i (rimekey2_dec_aux pi prev2 prev1 pr ct) 0
       = nth i (rimekey2_dec_aux pi prev2 prev1 pr ct') 0).
Proof.
  induction ct as [| c cs IH]; intros ct' prev2 prev1 pr n Hlen Hagree i Hi.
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

Theorem rimekey2_error_prefix_unaffected :
  forall pi primer ct ct' j,
    length ct = length ct' ->
    (forall i, i <> j -> nth i ct 0 = nth i ct' 0) ->
    forall i, (i < j)%nat ->
      nth i (rimekey2_dec pi primer ct) 0 = nth i (rimekey2_dec pi primer ct') 0.
Proof.
  intros pi primer ct ct' j Hlen Hdiff i Hi. unfold rimekey2_dec.
  apply dec2_prefix_agree with (n := j); [ exact Hlen | | exact Hi ].
  intros k Hk. apply Hdiff. lia.
Qed.

(** ** Consolidation: Rimekey2 is an INSTANCE of the generic feedback core [FeedbackCipher.v].

    [CLAUDE.md] wants Rimekey's round-trip to derive from the ONE reusable library core
    ([RocqProofs.FeedbackCipher]'s [fenc]/[fdec]/[feedback_roundtrip]) rather than a parallel
    per-file induction.  We show it does — cleanly — by choosing the right state.

    The generic core's [next : S -> Z -> S] receives the RECOVERED PLAINTEXT symbol [m] (the value
    both enc and dec hold at that step), whereas Rimekey feeds back on the CIPHERTEXT [c].  The
    [FeedbackCipher] header flagged exactly this as the thing to reconcile.  The reconciliation is
    honest, not a fudge: [c = mshift m26 (eshift s) m], and [eshift s] is a function of the state
    [s] alone, so [next] can recompute [c] from [m].  With that, Rimekey2 uses the SAME shift and
    the SAME next for enc and dec (shared-step case), so [feedback_roundtrip] applies directly.

    State [S := (prev2, prev1, primer-queue)]; the shift is Rimekey2's key choice; [next] advances
    to [(prev1, c, tail pr)] with [c] rebuilt from the recovered symbol. *)

(** The reverse round-trip [CipherTheory] proves only in the forward direction: re-enciphering a
    deciphered residue recovers it.  [mshift m26 k (munshift m26 k c) = c] for any residue [c]. *)
Lemma mshift_munshift : forall k c, in_range m26 c -> mshift m26 k (munshift m26 k c) = c.
Proof.
  intros k c Hc. unfold mshift, munshift, m26.
  rewrite Zplus_mod_idemp_l.
  replace (c - k + k) with c by ring.
  apply Z.mod_small. exact Hc.
Qed.

Definition rk2_state : Type := (Z * Z * list Z)%type.

Definition rk2_shift (pi : Z -> Z) (s : rk2_state) : Z :=
  let '(prev2, prev1, pr) := s in
  match pr with p0 :: _ => p0 | [] => pi ((prev1 + prev2) mod 26) end.

Definition rk2_next (pi : Z -> Z) (s : rk2_state) (m : Z) : rk2_state :=
  let '(prev2, prev1, pr) := s in
  let k := match pr with p0 :: _ => p0 | [] => pi ((prev1 + prev2) mod 26) end in
  let c := mshift m26 k m in
  (prev1, c, match pr with _ :: prr => prr | [] => [] end).

(** Rimekey2's bespoke encryptor IS the generic [fenc] on this instance (definitional unfolding). *)
Lemma rimekey2_enc_is_fenc :
  forall pi prev2 prev1 pr msg,
    fenc m26 (rk2_shift pi) (rk2_next pi) (prev2, prev1, pr) msg
    = rimekey2_enc_aux pi prev2 prev1 pr msg.
Proof.
  intros pi prev2 prev1 pr msg. revert prev2 prev1 pr.
  induction msg as [| pm ms IH]; intros prev2 prev1 pr; [ reflexivity | ].
  cbn [fenc rimekey2_enc_aux].
  destruct pr as [| p0 prr]; cbn [rk2_shift rk2_next]; rewrite IH; reflexivity.
Qed.

(** HONEST FIT NOTE.  The ENC side ([rimekey2_enc_is_fenc]) matches the generic core
    DEFINITIONALLY: enc threads the true ciphertext [c = mshift k m], which is exactly what
    [rk2_next] recomputes from the plaintext [m].  The DEC side does NOT match unconditionally,
    because [fdec]'s [next] recomputes [c' = mshift k (munshift k c)], and [mshift k (munshift k c)
    = c] holds only when [c] is a RESIDUE (the [mshift_correct] round-trip; a non-residue [c] is
    re-normalized by the extra [mshift]).  This is precisely the primer/ciphertext-feedback mismatch
    the [FeedbackCipher] header flagged.  It is not a defect: a real ciphertext letter is always a
    residue, so we prove the dec-instance equality under [Forall (in_range m26) ct] — true of every
    genuine ciphertext (in particular of any [fenc]/[rimekey2_enc] output). *)
Lemma rimekey2_dec_is_fdec :
  forall pi ct prev2 prev1 pr,
    Forall (in_range m26) ct ->
    fdec m26 (rk2_shift pi) (rk2_next pi) (prev2, prev1, pr) ct
    = rimekey2_dec_aux pi prev2 prev1 pr ct.
Proof.
  intros pi ct. induction ct as [| c cs IH]; intros prev2 prev1 pr Hct; [ reflexivity | ].
  inversion Hct as [| ? ? Hc Hrest]; subst.
  cbn [fdec rimekey2_dec_aux].
  destruct pr as [| p0 prr]; cbn [rk2_shift rk2_next];
    (rewrite mshift_munshift by exact Hc; rewrite IH by exact Hrest; reflexivity).
Qed.

(** Every [fenc] output is a valid ciphertext text (each symbol is [mshift m26 _ _], a residue). *)
Lemma fenc_is_text :
  forall pi s msg, Forall (in_range m26) (fenc m26 (rk2_shift pi) (rk2_next pi) s msg).
Proof.
  intros pi s msg. revert s.
  induction msg as [| pm ms IH]; intros s; [ constructor | ].
  cbn [fenc]. constructor.
  - unfold m26. apply mshift_in_range. lia.
  - apply IH.
Qed.

(** Round-trip DERIVED from the library core: no bespoke induction, just [feedback_roundtrip]
    (the shared-step corollary, [R := eq]).  The enc-instance equality is definitional; the
    dec-instance equality is discharged by [fenc_is_text] (the ciphertext is all residues). *)
Theorem rimekey2_roundtrip_via_core :
  forall pi primer msg, text msg -> rimekey2_dec pi primer (rimekey2_enc pi primer msg) = msg.
Proof.
  intros pi primer msg Hmsg.
  unfold rimekey2_dec, rimekey2_enc.
  rewrite <- (rimekey2_enc_is_fenc pi 0 0 primer msg).
  rewrite <- (rimekey2_dec_is_fdec pi _ 0 0 primer (fenc_is_text pi (0,0,primer) msg)).
  apply (feedback_roundtrip m26 (rk2_shift pi) (rk2_next pi) (0, 0, primer) msg).
  exact Hmsg.
Qed.
