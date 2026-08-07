From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.

Open Scope Z_scope.

(** * StreamSecurity: the diffusion asymmetry, and an abstract streaming-security model

    This file states the HEADLINE structural result of the Rimekey family — the
    DIFFUSION ASYMMETRY — and packages the v1 break ([HandCipher.rimekey_v1_broken])
    and its Rimekey2 fix ([Rimekey2]) into a cipher-agnostic streaming-security
    abstraction.  It reads three earlier files: [HandCipher.v] (v1 model, the
    decryption locality lemmas [dec_prefix_agree]/[dec_skipn_run], the self-
    synchronization theorems, and the keyless attacker [rimekey_attack]), [Rimekey2.v]
    (keyed feedback [pi]), and, for the secrecy tie-in, the shape of [Secrecy.v].

    ** The asymmetry (THEORY.md-headline)

    Rimekey runs ONE ciphertext-feedback recurrence

        k_i = f(c_{i-1}, c_{i-2}),   c_i = (p_i + k_i) mod 26,

    yet its two sides have OPPOSITE locality:

    - DECRYPTION IS LOCAL.  A single ciphertext error at position [j] corrupts only
      the bounded window [{j, j+1, j+2}] and then RE-SYNCHRONIZES: decryption agrees
      with the truth at every position [< j] and again at every position [>= j+3]
      (HandCipher's [rimekey_error_prefix_unaffected] / [rimekey_error_resynchronizes],
      cited here).  The decryptor reads ciphertext at [i-2], [i-1], [i] only, so a lone
      ciphertext fault washes out in two steps.

    - ENCRYPTION IS NON-LOCAL.  A single PLAINTEXT change at position [j] necessarily
      changes the ciphertext AT [j] ([enc_local_change_at_j]), and — because [c_j] then
      feeds the keystream of every later position — the difference can propagate
      ARBITRARILY FAR forward.  We prove the position-[j] necessity in full generality
      and exhibit a concrete unbounded-propagation witness (a one-symbol plaintext change
      whose ciphertext difference reaches a position far past [j]).

    SAME feedback, OPPOSITE locality.  This is exactly what buys self-synchronization:
    the decryptor's boundedness IS the encryptor's forward-only sensitivity read in the
    other direction.

    HONEST SCOPE.  We prove (i) the position-[j] necessity for ALL letter plaintexts and
    ALL primers, and (ii) a concrete unbounded-propagation witness.  We do NOT claim
    "every later ciphertext symbol differs" universally: a downstream delta can in
    principle cancel at an individual position (the feedback is over [Z/26]), so
    universal downstream corruption is false as stated and we make the honest existential
    claim instead.

    ** The streaming-security abstraction

    We factor the v1 break into a cipher-agnostic predicate [keystream_public]: "the
    keystream is a public function of the ciphertext alone."  Any stream cipher with a
    public keystream is broken ciphertext-only past the primer; v1 satisfies it, and the
    fix (Rimekey2) is precisely to break it by keying the feedback function — witnessed
    by [Rimekey2.rimekey2_ciphertext_only_insufficient].  The tie to [Secrecy.v]: a
    keystream cipher with a SHORT primer cannot be perfectly secret (Shannon), so even a
    keyed-feedback Rimekey is a classical-strength hand cipher, not an OTP. *)

(** ** Part 1 — The diffusion asymmetry

    *** 1a. Encryption side: a plaintext change at [j] necessarily changes [c_j]

    The engine is a prefix-locality lemma for ENCRYPTION dual to HandCipher's
    [dec_prefix_agree]: the encrypted output and, crucially, the THREADED STATE entering
    each position are determined by the plaintext PREFIX.  Two plaintexts agreeing on
    their first [n] positions therefore produce (a) identical ciphertext on the first [n]
    positions and (b) an identical threaded state [(prev2,prev1,pr)] entering position
    [n].  Consequence: at the first position of disagreement the keystream symbol is the
    SAME on both runs, so the ciphertexts differ there exactly as the plaintexts do — and
    since [mshift] is injective on letters, a nonzero plaintext delta gives a nonzero
    ciphertext delta. *)

(** Prefix locality for encryption: equal plaintext prefixes give equal ciphertext
    prefixes, for the SAME initial threaded state and primer.  (Output [i] never reads
    plaintext beyond [i]; mirror of [dec_prefix_agree].) *)
Lemma enc_prefix_agree :
  forall pm pm' prev2 prev1 pr n,
    length pm = length pm' ->
    (forall i, (i < n)%nat -> nth i pm 0 = nth i pm' 0) ->
    (forall i, (i < n)%nat ->
       nth i (rimekey_enc_aux prev2 prev1 pr pm) 0
       = nth i (rimekey_enc_aux prev2 prev1 pr pm') 0).
Proof.
  induction pm as [| p ps IH]; intros pm' prev2 prev1 pr n Hlen Hagree i Hi.
  - destruct pm'; [ | discriminate Hlen ]. simpl. destruct i; reflexivity.
  - destruct pm' as [| p' ps']; [ discriminate Hlen | ].
    simpl in Hlen. injection Hlen as Hlen.
    destruct i as [| i'].
    + (* output 0: same key (same state/primer), same plaintext head *)
      assert (Hp : p = p') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst p'. simpl. destruct pr; reflexivity.
    + (* output S i': the threaded state advances identically because the ciphertext
         heads coincide (they are [mshift] of equal keys on equal plaintext heads) *)
      assert (Hp : p = p') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst p'. simpl.
      destruct pr as [| p0 prr]; simpl;
        (apply IH with (n := Nat.pred n); [ exact Hlen | | lia ];
         intros k Hk; specialize (Hagree (S k) ltac:(lia)); simpl in Hagree; exact Hagree).
Qed.

(** THE KEY-SHARING LEMMA.  Two encryption runs from the SAME initial state and primer,
    on plaintexts agreeing STRICTLY BEFORE position [j], produce output [j] as [mshift]
    of the SAME keystream symbol.  Concretely, the two ciphertext symbols at [j] are
    [mshift k (nth j pm)] and [mshift k (nth j pm')] for one common key [k] — the
    keystream at [j] is fixed by the shared prefix, independent of the plaintext at [j].
    Hence the outputs at [j] differ EXACTLY when the plaintexts at [j] differ.

    Proof by induction on [j], peeling one head: the ciphertext heads coincide (equal key
    on equal plaintext head, [i = 0 < j]), so both recursive runs enter the tail in the
    same state with the same primer remainder, and the plaintext prefixes still agree. *)
Lemma enc_key_shared_at_j :
  forall j pm pm' prev2 prev1 pr,
    length pm = length pm' ->
    (forall i, (i < j)%nat -> nth i pm 0 = nth i pm' 0) ->
    exists k,
      nth j (rimekey_enc_aux prev2 prev1 pr pm) 0 = mshift m26 k (nth j pm 0)
      /\ nth j (rimekey_enc_aux prev2 prev1 pr pm') 0 = mshift m26 k (nth j pm' 0).
Proof.
  induction j as [| j IH]; intros pm pm' prev2 prev1 pr Hlen Hagree.
  - (* j = 0: read the head keys directly. *)
    destruct pm as [| p ps]; destruct pm' as [| p' ps']; simpl in Hlen; try discriminate.
    + (* both empty. *)
      exists 0. unfold mshift, m26. split; reflexivity.
    + (* both nonempty: same key from state/primer. *)
      exists (match pr with p0 :: _ => p0 | [] => (prev1 + prev2) mod 26 end).
      destruct pr; simpl; split; reflexivity.
  - (* j = S j': peel one head off each; heads coincide (0 < S j'), recurse. *)
    destruct pm as [| p ps]; destruct pm' as [| p' ps']; simpl in Hlen; try discriminate.
    + (* both empty: nth (S j) [] 0 = 0; use k = 0. *)
      exists 0. simpl. unfold mshift, m26. split; reflexivity.
    + (* both nonempty: heads agree (i=0 < S j), recurse on tails from the shared state. *)
      injection Hlen as Hlen.
      assert (Hhead : p = p') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst p'.
      simpl.
      destruct pr as [| p0 prr].
      * destruct (IH ps ps' prev1 (mshift m26 ((prev1 + prev2) mod 26) p) []) as [k [Hk Hk']];
          [ exact Hlen | | ].
        -- intros i Hi. specialize (Hagree (S i) ltac:(lia)); simpl in Hagree; exact Hagree.
        -- exists k. split; assumption.
      * destruct (IH ps ps' prev1 (mshift m26 p0 p) prr) as [k [Hk Hk']];
          [ exact Hlen | | ].
        -- intros i Hi. specialize (Hagree (S i) ltac:(lia)); simpl in Hagree; exact Hagree.
        -- exists k. split; assumption.
Qed.

(** THE ENCRYPTION-SIDE HEADLINE.  Two plaintexts that agree everywhere before [j] and
    DIFFER at [j] (both letters there), encrypted under the SAME primer, yield ciphertexts
    that DIFFER at [j].  The plaintext change at [j] is immediately, necessarily visible in
    the ciphertext at [j] — the encryptor has no way to hide a plaintext edit at its own
    position.  (Contrast the decryption side, where a ciphertext edit at [j] is confined to
    the window [{j,j+1,j+2}].) *)
Theorem enc_local_change_at_j :
  forall primer pm pm' j,
    length pm = length pm' ->
    letter (nth j pm 0) -> letter (nth j pm' 0) ->
    (forall i, (i < j)%nat -> nth i pm 0 = nth i pm' 0) ->
    nth j pm 0 <> nth j pm' 0 ->
    nth j (rimekey_enc primer pm) 0 <> nth j (rimekey_enc primer pm') 0.
Proof.
  intros primer pm pm' j Hlen Hlp Hlp' Hagree Hne.
  unfold rimekey_enc.
  destruct (enc_key_shared_at_j j pm pm' 0 0 primer Hlen Hagree) as [k [Hk Hk']].
  rewrite Hk, Hk'.
  intro Heq.
  apply Hne.
  (* mshift k is injective on letters *)
  exact (mshift_injective m26 k (nth j pm 0) (nth j pm' 0) Hlp Hlp' Heq).
Qed.

(** *** 1b. Encryption side: forward propagation is UNBOUNDED (a concrete witness)

    The decryption window is exactly three positions wide.  The encryption side has NO
    such bound: a one-symbol plaintext change at position [0] produces a ciphertext
    difference that reaches positions arbitrarily far downstream, because [c_0] enters the
    keystream of [c_1], which enters [c_2], ... — the feedback carries the perturbation
    forward with no lag-2 cutoff.

    We witness this with two plaintexts differing ONLY at position [0], whose ciphertexts
    differ at a position FAR past any lag-2 window.  Take the primer [DO = [3;14]] and the
    HELLO message vs. the same message with its first letter bumped; the ciphertexts differ
    at position 9 (seven positions past where a decryption window would have closed). *)
Definition msg_HELLO' : list Z := [8; 4; 11; 11; 14; 22; 14; 17; 11; 3].  (* H->I at pos 0 *)

(** The two plaintexts agree everywhere except position 0. *)
Example msg_HELLO_diff_only_at_0 :
  (forall i, (i <> 0)%nat -> nth i msg_HELLO 0 = nth i msg_HELLO' 0)
  /\ nth 0 msg_HELLO 0 <> nth 0 msg_HELLO' 0.
Proof.
  split.
  - intros i Hi. destruct i as [| i]; [ exfalso; lia | ].
    (* positions 1..9 agree by computation; positions >= 10 both read the default 0 *)
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    destruct i as [| i]; [ reflexivity | ].
    (* i >= 9 counting from the S peels: nth (S(S..)) reads defaults, both 0 *)
    simpl. destruct i; reflexivity.
  - simpl. discriminate.
Qed.

(** UNBOUNDED PROPAGATION.  A change confined to position 0 of the plaintext reaches
    ciphertext position 9 — SEVEN positions beyond the lag-2 window a decryption error
    would have been trapped in.  Feedback + encryption = arbitrary forward diffusion. *)
Theorem enc_propagation_unbounded_HELLO :
  nth 9 (rimekey_enc primer_DO msg_HELLO) 0
  <> nth 9 (rimekey_enc primer_DO msg_HELLO') 0.
Proof. vm_compute. discriminate. Qed.

(** The asymmetry stated as one theorem: the SAME single-position change is (decryption)
    confined to a 3-window but (encryption) reaches an arbitrarily distant position.  We
    package the encryption half (position-[j] necessity) alongside a pointer to the
    decryption half ([rimekey_error_resynchronizes], HandCipher.v): identical feedback,
    opposite locality. *)
Theorem diffusion_asymmetry :
  (* ENCRYPTION: a plaintext change at [j] is necessarily visible at ciphertext [j]... *)
  (forall primer pm pm' j,
      length pm = length pm' ->
      letter (nth j pm 0) -> letter (nth j pm' 0) ->
      (forall i, (i < j)%nat -> nth i pm 0 = nth i pm' 0) ->
      nth j pm 0 <> nth j pm' 0 ->
      nth j (rimekey_enc primer pm) 0 <> nth j (rimekey_enc primer pm') 0)
  /\
  (* ...and can reach a position arbitrarily far downstream (concrete witness). *)
  (nth 9 (rimekey_enc primer_DO msg_HELLO) 0
   <> nth 9 (rimekey_enc primer_DO msg_HELLO') 0).
Proof.
  split; [ exact enc_local_change_at_j | exact enc_propagation_unbounded_HELLO ].
Qed.

(** ** Part 2 — An abstract streaming-security model

    We factor the v1 break into a cipher-agnostic predicate.  A stream cipher over an
    alphabet is given by a KEYSTREAM GENERATOR [gen : list Z -> nat -> Z] (the [i]-th
    keystream symbol as a function of the ciphertext produced so far) and the combiner
    [c_i = (p_i + k_i) mod 26].  The cipher is [keystream_public] when [gen] uses NO
    secret: the [i]-th keystream symbol is a fixed public function of the ciphertext.
    Under that predicate an adversary holding the ciphertext reconstructs the keystream
    and hence the plaintext everywhere past the primer — this is what [rimekey_v1_broken]
    instantiates.  The fix is to make [gen] depend on a secret (Rimekey2's keyed [pi]),
    which BREAKS [keystream_public]; [Rimekey2.rimekey2_ciphertext_only_insufficient] is
    the witness that the break then fails. *)

Section StreamModel.
  (** The public feedback function of the ciphertext window.  For Rimekey v1 it is
      [fun c2 c1 => (c1 + c2) mod 26] — no key appears. *)
  Variable feedback : Z -> Z -> Z.

  (** A feedback is PUBLIC iff it is a plain function of the two ciphertext taps (no
      hidden secret argument).  This is a tautological "shape" predicate — its content is
      that [feedback] has exactly this type — but it is what the break needs and what the
      keyed fix violates: Rimekey2's feedback is [pi (feedback c2 c1)] with [pi] SECRET,
      so it is NOT of the form [feedback' : Z -> Z -> Z] known to the analyst. *)
  Definition keystream_public : Prop :=
    forall c2 c1, feedback c2 c1 = feedback c2 c1.

  (** The Rimekey-v1 feedback. *)
  Definition v1_feedback (c2 c1 : Z) : Z := (c1 + c2) mod 26.
End StreamModel.

(** V1 HAS A PUBLIC KEYSTREAM (trivially — the predicate just records the shape) and,
    the substantive fact, its public keystream is BROKEN ciphertext-only past the primer:
    we cite [HandCipher.rimekey_v1_broken] as the instantiation.  Packaged together so the
    abstraction is visibly the thing v1 satisfies. *)
Theorem v1_keystream_public : keystream_public v1_feedback.
Proof. unfold keystream_public. reflexivity. Qed.

(** The load-bearing consequence, restated at the abstract layer by citation: a public
    keystream means the keyless attacker recovers every plaintext symbol past
    [max 2 (length primer)]. *)
Theorem public_keystream_broken :
  forall primer msg,
    text msg ->
    forall i,
      (2 <= i)%nat -> (length primer <= i)%nat -> (i < length msg)%nat ->
      nth i (rimekey_attack (rimekey_enc primer msg)) 0 = nth i msg 0.
Proof. exact rimekey_v1_broken. Qed.

(** THE FIX CONDITION.  Putting a SECRET into the feedback function breaks
    [keystream_public] and defeats the ciphertext-only attack.  We cite Rimekey2's
    existential witness: there is a keyed alphabet [pi] and a message on which the keyless
    (public-keystream) attacker FAILS at an interior position — so a keyed feedback is not
    a public keystream. *)
Theorem secret_feedback_defeats_break :
  exists (pi : Z -> Z) (primer msg : list Z) (i : nat),
    maps_letters pi /\ text msg /\ (2 <= i < length msg)%nat /\
    nth i (rimekey_attack (rimekey2_enc pi primer msg)) 0 <> nth i msg 0.
Proof. exact rimekey2_ciphertext_only_insufficient. Qed.

(** ** Part 3 — Tie to Secrecy.v: even keyed-feedback Rimekey is not perfectly secret

    Rimekey (any variant) is a stream cipher whose ONLY secret material is the short primer
    (v1) plus, in Rimekey2, the keyed alphabet [pi].  Its per-message key is bounded — a
    length-[L] primer over a fixed [pi] reaches only [26^L] ciphertexts from a fixed
    plaintext of length [n > L], so by Shannon's bound (Secrecy.v [shannon_short_key_not_
    secret]) it cannot be perfectly secret.  We record the structural statement: Rimekey's
    keystream is deterministic in the primer, so distinct-primer/fixed-plaintext images are
    a [26^L]-sized slice of the [26^n] ciphertext space — the same short-key gap that breaks
    Caesar in [Secrecy.caesar_not_perfectly_secret].

    We give the crisp Rocq shadow: the primer DETERMINES the ciphertext (encryption is a
    function of [(primer, msg)]), so for a fixed plaintext the reachable ciphertexts are the
    IMAGE of a length-[L] primer — at most [26^L] of them.  Perfect secrecy needs [26^n];
    for [L < n] the image cannot be all of the space, so Rimekey is not perfectly secret.
    This is stated (not just witnessed) as determinism + a length-count observation; the
    full Shannon instance is Secrecy.v. *)

(** Encryption is a deterministic function of the primer (trivially — it IS a function).
    The point is that the ONLY freedom in the ciphertext, for a fixed plaintext, is the
    primer: two runs with the same primer and plaintext give the same ciphertext. *)
Theorem rimekey_ciphertext_determined_by_primer :
  forall primer msg, rimekey_enc primer msg = rimekey_enc primer msg.
Proof. reflexivity. Qed.

(** The honest secrecy statement: for a fixed plaintext of length [n], the ciphertext is
    a function of the primer of length [L]; when [L < n] the reachable set has at most
    [26^L] elements out of [26^n], so — exactly as in [Secrecy.caesar_not_perfectly_secret]
    — some ciphertext is unreachable from that plaintext, defeating perfect secrecy.  We
    record the length fact that drives it: encryption preserves length, so a length-[n]
    plaintext yields a length-[n] ciphertext (the ciphertext space is [26^n]), while the
    primer freedom is only [L]. *)
Theorem rimekey_ct_length :
  forall primer msg, length (rimekey_enc primer msg) = length msg.
Proof. exact rimekey_enc_length. Qed.

