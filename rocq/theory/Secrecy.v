From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Secrecy: information-theoretic perfect secrecy, the one-time pad, and Shannon's bound

    This file DEEPENS the secrecy / information-theory axis of the cipher theory (THEORY.md
    §2-3, §4).  It formalizes, over the alphabet [Z/26] and message space = length-[n] lists of
    residues:

    - The ONE-TIME PAD as the full-length key used once: [otp_enc k m] shifts symbol [i] by
      [k[i]].  The pad key space and message space are both [26^n].

    - PERFECT SECRECY in its clean, provable KEY-COUNTING form.  Shannon's "[Pr[C | M]] is
      independent of [M]" is, for a UNIFORM key, exactly the statement that the NUMBER of keys
      taking a plaintext [m] to a ciphertext [c] is the SAME for every [m] (a constant depending
      only on [n]).  For the OTP that constant is [1]: [otp_key_exists] / [otp_key_unique] show
      that for every [(m,c)] there is EXACTLY ONE key ([k = c - m mod 26], pointwise).  Since the
      count is [1] for every [(m,c)], it is independent of [m]; a uniform key therefore makes
      [Pr[C = c | M = m] = 1/26^n] for all [m], which is perfect secrecy.  We package the
      "exactly one key" fact as [exists!] ([otp_perfect_secrecy]).

      HONEST CLOSURE.  What is proven here is the KEY-COUNTING core of perfect secrecy, not a
      probability measure: we do not build a measure space or a [Pr] operator in Rocq.  We prove
      the combinatorial fact ("for every [(m,c)] exactly one key") on which the probabilistic
      conclusion rests, and additionally a Prop-level "leaks nothing" relation
      ([perfectly_secret]: every ciphertext consistent with one plaintext is consistent with
      every other).  The full uniform-distribution counting is witnessed exhaustively at [n = 2]
      in [cas/29_secrecy.gp].

    - SHANNON'S NECESSARY CONDITION [|K| >= |M|], as the provable contrapositive: a cipher whose
      encryption map from a FIXED plaintext is NOT surjective onto the ciphertext space cannot be
      perfectly secret ([shannon_short_key_not_secret]).  Concretely, a length-[L] key with
      [L < n] (here a single Caesar shift, [L = 1], applied across [n = 2] positions) reaches only
      [26^L] of the [26^n] ciphertexts from a fixed plaintext, so some ciphertext has ZERO keys
      from one plaintext but a key from another — breaking the equal-count condition
      ([caesar_not_perfectly_secret]).  This is the formal Shannon bound: perfect secrecy needs
      key length [>= n], met with equality by the OTP.

    Cross-confirmed numerically by ciphering/cas/29_secrecy.gp (and cas/03). *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

(** A letter is well-formed when it is a residue mod 26; a text is a list of letters. *)
Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** The one-time pad: full-length key, used once *)

(** [otp_enc k m] shifts symbol [i] by the [i]-th key symbol [k[i]] (mod 26).  With [length k =
    length m = n] and [k] chosen uniformly at random ONCE, this is the one-time pad.  It is the
    schedule-stream cipher [CipherTheory.senc] driven by the full-length schedule [i |-> k[i]];
    here we give the direct recursive definition so per-position key uniqueness lifts cleanly. *)
Fixpoint otp_enc (k m : list Z) : list Z :=
  match k, m with
  | ki :: kr, mi :: mr => mshift m26 ki mi :: otp_enc kr mr
  | _, _ => []
  end.

(** The key that takes plaintext [m] to ciphertext [c]: pointwise [c[i] - m[i] mod 26]. *)
Definition otp_key (m c : list Z) : list Z :=
  map (fun p => (snd p - fst p) mod m26) (combine m c).

(** *** Key EXISTENCE: for equal-length [(m,c)], the pointwise difference is a key. *)

Theorem otp_key_exists :
  forall m c, length m = length c -> text c ->
    otp_enc (otp_key m c) m = c.
Proof.
  intros m. induction m as [| x xs IH]; intros c Hlen Hc.
  - destruct c as [| c0 cs]; simpl in *; [ reflexivity | discriminate ].
  - destruct c as [| c0 cs]; simpl in Hlen; [ discriminate |].
    injection Hlen as Hlen. inversion Hc as [| ? ? Hc0 Hcs]; subst.
    unfold otp_key. simpl. rewrite mshift_key_exists by exact Hc0.
    f_equal. apply IH; assumption.
Qed.

(** *** Key UNIQUENESS: any residue key of length [n] taking [m] to [c] IS [otp_key m c].

    Because keys are residues (a key is itself a [text]), the mod-26 reduction from the per-symbol
    [mshift_key_unique] is the identity, so the key is determined EXACTLY — not just mod 26.  Hence
    for every [(m,c)] there is exactly one length-[n] residue key: the count is [1] for all [m]. *)
Theorem otp_key_unique :
  forall k m c, length k = length m -> text k ->
    otp_enc k m = c -> k = otp_key m c.
Proof.
  intros k. induction k as [| k0 kr IH]; intros m c Hlen Hk Henc.
  - destruct m as [| m0 mr]; simpl in Hlen; [ | discriminate ].
    simpl in Henc. subst c. reflexivity.
  - destruct m as [| m0 mr]; simpl in Hlen; [ discriminate |].
    injection Hlen as Hlen. inversion Hk as [| ? ? Hk0 Hkr].
    simpl in Henc. rewrite <- Henc.
    unfold otp_key. simpl. f_equal.
    + symmetry.
      pose proof (mshift_key_unique m26 m0 (mshift m26 k0 m0) k0 eq_refl) as Hu.
      rewrite <- Hu.
      unfold letter, in_range, m26 in Hk0. apply Z.mod_small. exact Hk0.
    + change (map (fun p => (snd p - fst p) mod m26) (combine mr (otp_enc kr mr)))
        with (otp_key mr (otp_enc kr mr)).
      apply IH; [ exact Hlen | exact Hkr | reflexivity ].
Qed.

(** ** Perfect secrecy as EXACTLY ONE key per (m,c) *)

(** A valid OTP key of length [n] is a length-[n] residue string. *)
Definition otp_valid_key (n : nat) (k : list Z) : Prop := text k /\ length k = n.

(** PERFECT SECRECY (key-counting form).  For the full-length pad, every plaintext [m] and every
    ciphertext [c] (both length-[n] texts) are joined by EXACTLY ONE valid key — namely
    [otp_key m c].  The count is [1] for every [(m,c)], hence independent of [m]: a uniform key
    gives [Pr[C = c | M = m] = 1/26^n] for all [m].  This is perfect secrecy. *)
Theorem otp_perfect_secrecy :
  forall n m c,
    length m = n -> text m -> length c = n -> text c ->
    exists! k, otp_valid_key n k /\ otp_enc k m = c.
Proof.
  intros n m c Hlm Hm Hlc Hc.
  exists (otp_key m c). split.
  - split.
    + split.
      * unfold text, otp_key. apply Forall_map.
        apply Forall_forall. intros xy _. unfold letter, in_range, m26.
        apply Z.mod_pos_bound. lia.
      * unfold otp_key. rewrite length_map, length_combine, Hlm, Hlc, Nat.min_id. reflexivity.
    + apply otp_key_exists; [ rewrite Hlm, Hlc; reflexivity | exact Hc ].
  - intros k' [[Hk't Hk'l] Henc].
    symmetry.
    apply otp_key_unique; [ rewrite Hk'l, Hlm; reflexivity | exact Hk't | exact Henc ].
Qed.

(** ** Shannon's bound: perfect secrecy forces [|K| >= |M|]

    We formalize the necessary condition through NON-SURJECTIVITY, generically over an encryption
    map and a key-validity predicate.  [reaches m c] means some valid key takes [m] to [c].
    [perfectly_secret n] is the Prop-level "leaks nothing" shadow of Shannon secrecy: every
    ciphertext consistent with one plaintext is consistent with every other (equivalently, the
    SET of reachable ciphertexts is the same from every plaintext — the count is constant, in
    particular never [0] for one [m] while positive for another). *)

Section AbstractSecrecy.
  Variable enc : list Z -> list Z -> list Z.
  Variable valid_key : list Z -> Prop.

  Definition reaches (m c : list Z) : Prop :=
    exists k, valid_key k /\ enc k m = c.

  Definition perfectly_secret (n : nat) : Prop :=
    forall m1 m2 c,
      length m1 = n -> text m1 -> length m2 = n -> text m2 ->
      length c = n -> text c ->
      (reaches m1 c <-> reaches m2 c).

  (** THE SHANNON NECESSARY CONDITION (contrapositive).  If some valid ciphertext [c] is reachable
      from [m2] but NOT from [m1] — i.e. the encryption map from the fixed plaintext [m1] is not
      surjective onto the [c] that [m2] reaches — then the cipher is NOT perfectly secret.  A key
      space too small to reach every ciphertext from every plaintext ([|K| < |M| = 26^n]) always
      leaves such a gap; hence perfect secrecy requires [|K| >= |M|]. *)
  Theorem shannon_short_key_not_secret :
    forall n m1 m2 c,
      length m1 = n -> text m1 -> length m2 = n -> text m2 ->
      length c = n -> text c ->
      reaches m2 c -> ~ reaches m1 c ->
      ~ perfectly_secret n.
  Proof.
    intros n m1 m2 c Hlm1 Hm1 Hlm2 Hm2 Hlc Hc Hr2 Hnr1 Hps.
    apply Hnr1.
    apply (Hps m1 m2 c Hlm1 Hm1 Hlm2 Hm2 Hlc Hc). exact Hr2.
  Qed.
End AbstractSecrecy.

(** *** The OTP meets the abstract secrecy condition (positive side).

    Instantiating the abstract [perfectly_secret] at [enc := otp_enc], [valid_key := length-[n]
    text]: every length-[n] ciphertext is reachable from every length-[n] plaintext (by
    [otp_key_exists]), so the reachable-set is the full space from every plaintext — the "leaks
    nothing" relation holds trivially (both sides of the iff are always true). *)
Theorem otp_perfectly_secret :
  forall n, perfectly_secret otp_enc (otp_valid_key n) n.
Proof.
  intros n m1 m2 c Hlm1 Hm1 Hlm2 Hm2 Hlc Hc.
  assert (Hreach : forall m, length m = n -> text m -> reaches otp_enc (otp_valid_key n) m c).
  { intros m Hlm Hm.
    exists (otp_key m c). split.
    - split.
      + unfold text, otp_key. apply Forall_map. apply Forall_forall.
        intros xy _. unfold letter, in_range, m26. apply Z.mod_pos_bound. lia.
      + unfold otp_key. rewrite length_map, length_combine, Hlm, Hlc, Nat.min_id. reflexivity.
    - apply otp_key_exists; [ rewrite Hlm, Hlc; reflexivity | exact Hc ]. }
  split; intros _; [ apply Hreach; assumption | apply Hreach; assumption ].
Qed.

(** ** A concrete short key breaks secrecy — the Shannon bound in action

    The Caesar cipher applies a SINGLE shift [s] uniformly to all [n] positions ([L = 1] key).
    From a fixed plaintext its image is only the [26] uniform shifts of that plaintext — [26^1] of
    the [26^n] ciphertexts.  At [n = 2]: a plaintext [[0;0]] maps under any single shift to a
    CONSTANT pair [[s;s]], so a ciphertext with distinct coordinates like [[5;6]] is UNREACHABLE
    from [[0;0]], yet reachable from [[0;1]] (shift [5]).  So [26^1 < 26^2] leaves a gap, and the
    cipher is not perfectly secret. *)

Definition caesar_enc (k m : list Z) : list Z :=
  match k with
  | s :: _ => map (mshift m26 s) m
  | [] => m
  end.

Definition caesar_key (k : list Z) : Prop :=
  exists s, k = [s] /\ letter s.

(** The gap ciphertext [[5;6]] is reachable from plaintext [[0;1]] (shift [5]). *)
Example caesar_reaches_m2 :
  reaches caesar_enc caesar_key [0;1] [5;6].
Proof.
  exists [5]. split.
  - exists 5. split; [ reflexivity | unfold letter, in_range, m26; lia ].
  - vm_compute. reflexivity.
Qed.

(** ...but UNREACHABLE from plaintext [[0;0]]: any single shift sends [[0;0]] to a constant pair,
    which can never have distinct coordinates. *)
Example caesar_not_reaches_m1 :
  ~ reaches caesar_enc caesar_key [0;0] [5;6].
Proof.
  intros [k [Hk Henc]].
  destruct Hk as [s [Hs Hls]]. subst k.
  unfold caesar_enc in Henc. simpl in Henc.
  injection Henc as H1 H2.
  rewrite H1 in H2. discriminate H2.
Qed.

(** Therefore the [L = 1] Caesar cipher over [n = 2] is NOT perfectly secret — the concrete
    instance of the Shannon bound [|K| = 26^1 < 26^2 = |M|]. *)
Theorem caesar_not_perfectly_secret :
  ~ perfectly_secret caesar_enc caesar_key 2.
Proof.
  apply (shannon_short_key_not_secret caesar_enc caesar_key 2 [0;0] [0;1] [5;6]).
  - reflexivity.
  - repeat constructor; unfold letter, in_range, m26; lia.
  - reflexivity.
  - repeat constructor; unfold letter, in_range, m26; lia.
  - reflexivity.
  - repeat constructor; unfold letter, in_range, m26; lia.
  - apply caesar_reaches_m2.
  - apply caesar_not_reaches_m1.
Qed.

(** ** The bound is tight: key space = message space for the OTP

    Shannon forces [|K| >= |M|]; the OTP meets it with EQUALITY.  Both spaces are the length-[n]
    residue strings, so both have cardinality [26^n] — the pad wastes no key entropy.  We state
    the equality of the two carrier PREDICATES (a length-[n] text is a valid key and a valid
    message and a valid ciphertext), the honest Rocq shadow of [|K| = |M| = 26^n]; the numeric
    [26^n = 26^n] cardinality is pinned in cas/29_secrecy.gp. *)
Theorem otp_keyspace_eq_messagespace :
  forall n k, otp_valid_key n k <-> (text k /\ length k = n).
Proof. intros n k. unfold otp_valid_key. reflexivity. Qed.

(** ** Homophonic substitution as a finite step toward the uniform ideal

    Perfect secrecy is the limit where the ciphertext distribution is UNIFORM regardless of the
    plaintext (the OTP attains it exactly).  Homophonic substitution (rocq/Homophonic.v) is a
    FINITE step in that direction on the single-symbol distribution: by giving a common letter
    SEVERAL ciphertext codes ([nslots x] of them) it flattens the ciphertext symbol-frequency
    histogram toward uniform, denying the frequency-analysis attack the peaks it needs.  It does
    NOT reach perfect secrecy — the code-to-letter map is fixed and the choice is not a uniform
    one-time key — but it sits strictly above a plain monoalphabetic substitution on the secrecy
    axis and strictly below the OTP.  Formally its content is the right-inverse
    [Homophonic.homophonic_decode_correct] together with the one-to-many spread
    [Homophonic.homophonic_codes_distinct]; the flattening itself is witnessed with a realistic
    English profile in cas/19_homophonic.gp.  See THEORY.md §2-4 for where this sits on the
    structure/secrecy axis. *)
