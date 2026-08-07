From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Keystream: the stateful / feedback schedule generalization, period, and PRNG linearity

    This file DEEPENS the keystream axis of the theory (THEORY.md sec 6: feedforward -> feedback).
    It supplies the abstraction the Autokey / RunningKey / Gromark agents all flagged: a single
    generic FEEDBACK CIPHER whose one round-trip lemma subsumes the fixed-schedule stream cipher
    ([CipherTheory.senc], feedforward), the Autokey cipher (plaintext feedback), and the Gromark
    lagged-Fibonacci PRNG keystream (a register with no plaintext feedback).  It then treats

      - PERIOD : a fixed schedule [i |-> key[i mod L]] has period L, and the applied shift repeats
                 every L positions on ANY plaintext (the Kasiski handle); a FEEDBACK keystream carries
                 no such guarantee (stated, with a concrete non-periodicity witness);
      - LINEARITY : the Gromark lagged-Fibonacci keystream is a LINEAR function of the primer, so
                 knowing enough output pins the seed by linear algebra -- the "PRNG is linear =>
                 breakable" negative theorem (why modern stream ciphers add nonlinearity to the LFSR).

    ** Headline results.

    Generic model:
    - [feedback_roundtrip_gen] : the one generic round-trip -- given enc's and dec's step agree on
                                 the shift and next-state for equal recovered symbols (as an explicit
                                 state-coupling relation [R]), dec inverts enc on any all-residue msg.
    - [feedback_roundtrip]     : the shared-step corollary ([R := eq]), used by every instance.

    Instances (each reduces to [feedback_roundtrip]):
    - [senc_is_feedback_instance]    : (a) the fixed schedule ([S = nat]) -- FEEDFORWARD.
    - [autokey_is_feedback_instance] : (b) Autokey ([S = FIFO of pending shifts]) -- FEEDBACK;
      [autokey_realizes_concat_keystream] pins it to the textbook keystream [key ++ msg].
    - [gromark_is_feedback_instance] : (c) Gromark ([S = the running-key register]) -- a feedforward
                                       PRNG schedule, hence literally an instance of (a).

    Period:
    - [periodic_sched_has_period] / [has_period_mod] / [fixed_sched_kasiski].
    - [autokey_keystream_not_forced_periodic] : the feedback contrast.

    Linearity (Gromark PRNG):
    - [lfg_raw_additive] / [lfg_raw_scale] / [lfg_raw_linear] : the raw lagged-Fibonacci generator is
                                       a Z-linear map of the primer (additive + homogeneous).
    - [gromark_keystream_superposition] : the reduced (mod 10) keystream of a summed primer is the
                                       mod-10 sum of the two keystreams -- the falsifiable form the
                                       CAS checks by superposition.
    - [lfg_raw_delta_primer_independent] : a primer perturbation moves the output by a
                                       primer-INDEPENDENT amount -- the linear-algebra seed handle.
    - [gromark_keystream_is_real] : the [lfg_raw]-then-mod keystream equals the real reduce-each-step
                                       Gromark running key, so linearity is about the actual object.

    Honest closure: the generic round-trip is proven at the FULL-MESSAGE level for every all-residue
    plaintext and every start state, under exactly the two step-agreement hypotheses ([Hshift],
    [Hnext]); the instances discharge them definitionally.  The linearity theorems are over Z (the
    raw generator) and mod 10 (the reduced keystream); the full aperiodicity of a feedback keystream
    is data-dependent and is witnessed statistically in the Rimekey/Gromark CAS, not claimed here as
    an unconditional theorem.

    Cross-confirmed numerically by ciphering/cas/28_keystream.gp. *)

(** The alphabet modulus (A=0 .. Z=25) and the keystream-digit modulus (base 10). *)
Definition m26 : Z := 26.
Definition m10 : Z := 10.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** * 1. The generic stateful / feedback cipher *)

(** ** The model

    A feedback cipher carries a state [S].  At each symbol, [eshift : S -> Z] reads the shift off the
    state (it must depend on state ALONE, so decryption -- which does not yet know the plaintext --
    can compute the same shift), and [enext : S -> Z -> S] advances the state using the recovered /
    plaintext symbol (this is where feedback enters).  Decryption mirrors it with [dshift]/[dnext].
    This one signature spans the whole feedforward->feedback spectrum:

      - feedforward (senc)  : [S = nat]; [eshift i = sched i]; [enext i _ = S i] (ignores plaintext);
      - feedback (autokey)  : [S = list Z] (FIFO); [eshift (k::_) = k]; [enext q m = tail q ++ [m]];
      - PRNG register (gromark) : the schedule is a pure function of the primer -- an instance of the
                              feedforward case with [sched = ]the Gromark digit schedule. *)

Section Feedback.
  Context {S : Type}.
  Variable eshift : S -> Z.
  Variable enext  : S -> Z -> S.
  Variable dshift : S -> Z.
  Variable dnext  : S -> Z -> S.

  Fixpoint fenc (s : S) (msg : list Z) : list Z :=
    match msg with
    | [] => []
    | m :: ms => mshift m26 (eshift s) m :: fenc (enext s m) ms
    end.

  Fixpoint fdec (s : S) (ct : list Z) : list Z :=
    match ct with
    | [] => []
    | c :: cr =>
        let m := munshift m26 (dshift s) c in
        m :: fdec (dnext s m) cr
    end.
End Feedback.

(** ** The one generic round-trip

    Enc and dec need not use the same state type of values; they only need to stay COUPLED by a
    relation [R] such that coupled states (i) agree on the shift and (ii) stay coupled after each
    advances on the recovered plaintext symbol.  These are exactly the honest hypotheses. *)
Section FeedbackRT.
  Context {S : Type}.
  Variable eshift : S -> Z.
  Variable enext  : S -> Z -> S.
  Variable dshift : S -> Z.
  Variable dnext  : S -> Z -> S.
  Variable R : S -> S -> Prop.
  Hypothesis Hshift : forall se sd, R se sd -> eshift se = dshift sd.
  Hypothesis Hnext  : forall se sd m, R se sd -> R (enext se m) (dnext sd m).

  Lemma feedback_roundtrip_gen :
    forall msg se sd,
      R se sd ->
      text msg ->
      fdec dshift dnext sd (fenc eshift enext se msg) = msg.
  Proof.
    induction msg as [| m ms IH]; intros se sd HR Htext.
    - reflexivity.
    - inversion Htext as [| ? ? Hm Hrest]; subst.
      simpl.
      rewrite (Hshift se sd HR).
      rewrite mshift_correct by exact Hm.
      rewrite (IH (enext se m) (dnext sd m)).
      + reflexivity.
      + apply Hnext. exact HR.
      + exact Hrest.
  Qed.
End FeedbackRT.

(** The shared-step corollary: when enc and dec use the SAME shift/next and the SAME start state,
    the coupling relation is equality and both hypotheses hold trivially.  Every instance below is
    of this shared-step form; [feedback_roundtrip] is the workhorse they all reduce to. *)
Theorem feedback_roundtrip :
  forall {S : Type} (shiftf : S -> Z) (nextf : S -> Z -> S) (s0 : S) (msg : list Z),
    text msg ->
    fdec shiftf nextf s0 (fenc shiftf nextf s0 msg) = msg.
Proof.
  intros S shiftf nextf s0 msg Htext.
  apply (feedback_roundtrip_gen shiftf nextf shiftf nextf eq).
  - intros se sd Hr. subst. reflexivity.
  - intros se sd m Hr. subst. reflexivity.
  - reflexivity.
  - exact Htext.
Qed.

(** * 2. Instance (a): the fixed-schedule stream cipher (FEEDFORWARD) *)

(** [S = nat] (the position index).  The shift is the schedule value; the state advance ignores the
    plaintext -- the defining mark of a feedforward keystream. *)
Definition ff_shift (sched : nat -> Z) : nat -> Z := sched.
Definition ff_next : nat -> Z -> nat := fun i _ => S i.

Lemma fenc_is_senc_gen :
  forall (sched : nat -> Z) msg i,
    fenc (ff_shift sched) ff_next i msg
    = mapi_from (fun j x => mshift m26 (sched j) x) i msg.
Proof.
  intros sched msg. induction msg as [| x xs IH]; intro i; simpl.
  - reflexivity.
  - unfold ff_shift, ff_next. rewrite IH. reflexivity.
Qed.

Lemma fenc_is_senc :
  forall sched msg,
    fenc (ff_shift sched) ff_next 0%nat msg = senc m26 sched msg.
Proof.
  intros sched msg. unfold senc, mapi. apply fenc_is_senc_gen.
Qed.

Lemma fdec_is_sdec_gen :
  forall (sched : nat -> Z) ct i,
    fdec (ff_shift sched) ff_next i ct
    = mapi_from (fun j x => munshift m26 (sched j) x) i ct.
Proof.
  intros sched ct. induction ct as [| c cr IH]; intro i; simpl.
  - reflexivity.
  - unfold ff_shift, ff_next. rewrite IH. reflexivity.
Qed.

Lemma fdec_is_sdec :
  forall sched ct,
    fdec (ff_shift sched) ff_next 0%nat ct = sdec m26 sched ct.
Proof.
  intros sched ct. unfold sdec, mapi. apply fdec_is_sdec_gen.
Qed.

(** The fixed-schedule stream cipher [senc]/[sdec] is the [S = nat] feedforward instance, and its
    round-trip is [feedback_roundtrip].  This is the sense in which the generic model SUBSUMES the
    library's [stream_roundtrip] (see REPORT point 3). *)
Theorem senc_is_feedback_instance :
  forall sched msg,
    text msg ->
    sdec m26 sched (senc m26 sched msg) = msg.
Proof.
  intros sched msg Htext.
  rewrite <- fenc_is_senc, <- fdec_is_sdec.
  apply (feedback_roundtrip (ff_shift sched) ff_next 0%nat msg Htext).
Qed.

(** * 3. Instance (b): Autokey (plaintext FEEDBACK) *)

(** [S = list Z] is the FIFO of pending shift symbols.  The shift is the head; the advance drops the
    head and pushes the plaintext symbol onto the tail, so each plaintext symbol becomes the shift
    [L] positions later.  Empty queue = shift by 0 (degenerate; the real cipher uses a nonempty
    primer, see [autokey_realizes_concat_keystream]). *)
Definition ak_shift (q : list Z) : Z :=
  match q with [] => 0 | k :: _ => k end.
Definition ak_next (q : list Z) (m : Z) : list Z :=
  match q with [] => [m] | _ :: qr => qr ++ [m] end.

Definition autokey_enc (key msg : list Z) : list Z := fenc ak_shift ak_next key msg.
Definition autokey_dec (key ct  : list Z) : list Z := fdec ak_shift ak_next key ct.

(** Autokey is the FIFO feedback instance; enc and dec share the step, so [R = eq]. *)
Theorem autokey_is_feedback_instance :
  forall key msg,
    text msg ->
    autokey_dec key (autokey_enc key msg) = msg.
Proof.
  intros key msg Htext. unfold autokey_dec, autokey_enc.
  apply (feedback_roundtrip ak_shift ak_next key msg Htext).
Qed.

(** The FIFO model realizes the textbook keystream [key ++ msg]: the shift applied at position [i]
    is exactly [(key ++ msg)_i], for any NONEMPTY primer.  [ak_spec_ks] shifts [msg_i] by keystream
    symbol [ks_i]. *)
Fixpoint ak_spec_ks (ks msg : list Z) : list Z :=
  match msg, ks with
  | [], _ => []
  | m :: ms, k :: ksr => mshift m26 k m :: ak_spec_ks ksr ms
  | m :: ms, [] => mshift m26 0 m :: ak_spec_ks [] ms
  end.

Lemma autokey_enc_is_keystream_gen :
  forall msg q,
    q <> [] ->
    fenc ak_shift ak_next q msg = ak_spec_ks (q ++ msg) msg.
Proof.
  induction msg as [| m ms IH]; intros q Hq; simpl.
  - destruct q; reflexivity.
  - destruct q as [| k qr]; [ contradiction | ].
    simpl. unfold ak_shift, ak_next. f_equal.
    rewrite IH by (destruct qr; simpl; discriminate).
    rewrite <- app_assoc. reflexivity.
Qed.

Theorem autokey_realizes_concat_keystream :
  forall key msg,
    key <> [] ->
    autokey_enc key msg = ak_spec_ks (key ++ msg) msg.
Proof.
  intros key msg Hkey. unfold autokey_enc.
  apply autokey_enc_is_keystream_gen. exact Hkey.
Qed.

(** * 4. Period of a schedule (the Kasiski handle) *)

Definition has_period (sched : nat -> Z) (L : nat) : Prop :=
  (0 < L)%nat /\ forall i, sched (i + L)%nat = sched i.

Definition periodic_sched (key : list Z) : nat -> Z :=
  fun i => nth (i mod length key) key 0.

(** A periodic schedule [i |-> key[i mod L]] has period [L = length key]. *)
Lemma periodic_sched_has_period :
  forall key,
    (0 < length key)%nat ->
    has_period (periodic_sched key) (length key).
Proof.
  intros key Hlen. unfold has_period, periodic_sched. split.
  - exact Hlen.
  - intro i. f_equal.
    replace (i + length key)%nat with (i + 1 * length key)%nat by lia.
    rewrite Nat.Div0.mod_add. reflexivity.
Qed.

(** A period-[L] schedule depends only on [i mod L]. *)
Lemma has_period_mod :
  forall sched L i,
    has_period sched L ->
    sched i = sched (i mod L)%nat.
Proof.
  intros sched L i [HL Hper].
  rewrite (Nat.div_mod_eq i L) at 1.
  set (q := (i / L)%nat). set (r := (i mod L)%nat).
  induction q as [| q' IH]; simpl.
  - replace (L * 0 + r)%nat with r by lia. reflexivity.
  - replace (L * S q' + r)%nat with ((L * q' + r) + L)%nat by lia.
    rewrite Hper. exact IH.
Qed.

(** The Kasiski handle: under a FIXED schedule of period [L], the shift applied at position [i + L]
    equals that at position [i] -- on ANY plaintext.  Two equal plaintext symbols [L] apart encipher
    identically; this data-independent repetition is what Kasiski / Friedman exploit to recover [L]. *)
Lemma fixed_sched_kasiski :
  forall sched L i x,
    has_period sched L ->
    mshift m26 (sched (i + L)%nat) x = mshift m26 (sched i) x.
Proof.
  intros sched L i x [_ Hper]. rewrite Hper. reflexivity.
Qed.

(** Contrast: a FEEDBACK keystream need NOT be periodic.  The autokey keystream IS [key ++ msg], so
    it inherits the plaintext's structure and is periodic only if the plaintext is.  Concrete
    witness: with a length-1 primer, the applied shift at position 1 differs from position 0 (not
    even period 1).  The full aperiodicity is data-dependent -- the statistical / period tests live
    in the Rimekey/Gromark CAS witnesses. *)
Theorem autokey_keystream_not_forced_periodic :
  exists key msg,
    key <> [] /\ text msg /\
    nth 1 (key ++ msg) 0 <> nth 0 (key ++ msg) 0.
Proof.
  exists [0], [5;7].
  split; [ discriminate | ].
  split.
  - unfold text, letter, in_range. repeat constructor; unfold m26; lia.
  - vm_compute. discriminate.
Qed.

(** * 5. The lagged-Fibonacci keystream is a LINEAR function of the primer (Gromark)

    We isolate the linear structure by generating the keystream in two stages: an INTEGER
    lagged-Fibonacci [lfg_raw] (each new element is the plain integer sum of two taps, NO reduction),
    then a pointwise [mod 10].  [lfg_raw] is visibly Z-linear in the primer: every generated digit is
    an integer-linear combination of the primer digits.  Reduction mod 10 preserves that linear
    structure, giving the negative theorem: knowing enough output digits yields linear equations that
    pin the primer (a solvable linear system over Z/10) -- the "PRNG is linear => breakable" weakness,
    and the reason modern stream ciphers add nonlinearity (nonlinear filter / clock control) to the
    LFSR. *)

Definition next_raw (L : nat) (k : list Z) : Z :=
  (nth (length k - L) k 0) + (nth (length k - L + 1) k 0).

Fixpoint lfg_raw (L : nat) (k : list Z) (steps : nat) : list Z :=
  match steps with
  | O => k
  | S s => lfg_raw L (k ++ [next_raw L k]) s
  end.

Lemma lfg_raw_length :
  forall L steps k, length (lfg_raw L k steps) = (length k + steps)%nat.
Proof.
  intros L steps. induction steps as [| s IH]; intro k; simpl.
  - lia.
  - rewrite IH, length_app. simpl. lia.
Qed.

(** Pointwise Z addition of two equal-length digit lists (the seed vector-space operation). *)
Fixpoint zadd (a b : list Z) : list Z :=
  match a, b with
  | x :: xs, y :: ys => (x + y) :: zadd xs ys
  | _, _ => []
  end.

Lemma zadd_length : forall a b, length a = length b -> length (zadd a b) = length a.
Proof.
  induction a as [| x xs IH]; intros b Hlen; destruct b as [| y ys]; simpl in *; try lia.
  rewrite IH by lia. reflexivity.
Qed.

Lemma zadd_nth :
  forall a b i, length a = length b -> nth i (zadd a b) 0 = nth i a 0 + nth i b 0.
Proof.
  induction a as [| x xs IH]; intros b i Hlen; destruct b as [| y ys]; simpl in *; try lia.
  - destruct i; simpl; reflexivity.
  - destruct i; simpl.
    + reflexivity.
    + apply IH. lia.
Qed.

(** ** Additivity: [lfg_raw] is a group homomorphism of the primer. *)

Lemma next_raw_additive :
  forall L a b, length a = length b ->
    next_raw L (zadd a b) = next_raw L a + next_raw L b.
Proof.
  intros L a b Hlen. unfold next_raw.
  rewrite zadd_length by exact Hlen.
  rewrite !zadd_nth by exact Hlen.
  rewrite <- Hlen. ring.
Qed.

Lemma zadd_app :
  forall a b x y, length a = length b ->
    zadd (a ++ [x]) (b ++ [y]) = zadd a b ++ [x + y].
Proof.
  induction a as [| p ps IH]; intros b x y Hlen; destruct b as [| q qs]; simpl in *; try lia.
  - reflexivity.
  - f_equal. apply IH. lia.
Qed.

Lemma lfg_raw_additive :
  forall L steps a b, length a = length b ->
    lfg_raw L (zadd a b) steps = zadd (lfg_raw L a steps) (lfg_raw L b steps).
Proof.
  intros L steps. induction steps as [| s IH]; intros a b Hlen; simpl.
  - reflexivity.
  - rewrite next_raw_additive by exact Hlen.
    rewrite <- zadd_app by exact Hlen.
    rewrite IH.
    + reflexivity.
    + rewrite !length_app. simpl. lia.
Qed.

(** ** Homogeneity: scaling the primer scales every generated digit. *)

Lemma nth_map_mul :
  forall c a i, nth i (map (Z.mul c) a) 0 = c * nth i a 0.
Proof.
  intros c a i.
  rewrite <- (Z.mul_0_r c). rewrite map_nth. rewrite Z.mul_0_r. reflexivity.
Qed.

Lemma next_raw_scale :
  forall c L a, next_raw L (map (Z.mul c) a) = c * next_raw L a.
Proof.
  intros c L a. unfold next_raw.
  rewrite length_map. rewrite !nth_map_mul. ring.
Qed.

Lemma lfg_raw_scale :
  forall L steps c a,
    lfg_raw L (map (Z.mul c) a) steps = map (Z.mul c) (lfg_raw L a steps).
Proof.
  intros L steps. induction steps as [| s IH]; intros c a; simpl.
  - reflexivity.
  - rewrite next_raw_scale.
    replace (map (Z.mul c) a ++ [c * next_raw L a])
      with (map (Z.mul c) (a ++ [next_raw L a]))
      by (rewrite map_app; reflexivity).
    rewrite IH. reflexivity.
Qed.

(** The reduced keystream: raw lagged-Fibonacci, then digit-wise mod 10.  (The primer is the length
    prefix; [gromark_keystream primer steps] is the running key of length [length primer + steps].) *)
Definition gromark_keystream (primer : list Z) (steps : nat) : list Z :=
  map (fun x => x mod m10) (lfg_raw (length primer) primer steps).

(** [lfg_raw] is a Z-LINEAR map of the primer: a scaled sum of primers maps to the scaled sum of
    raw keystreams (any integer coefficients).  This is the single "linear combination" statement --
    each output digit is a fixed integer-linear combination of the primer digits. *)
Theorem lfg_raw_linear :
  forall L steps c1 c2 a b,
    length a = length b ->
    lfg_raw L (zadd (map (Z.mul c1) a) (map (Z.mul c2) b)) steps
    = zadd (map (Z.mul c1) (lfg_raw L a steps))
           (map (Z.mul c2) (lfg_raw L b steps)).
Proof.
  intros L steps c1 c2 a b Hlen.
  rewrite lfg_raw_additive by (rewrite !length_map; exact Hlen).
  rewrite !lfg_raw_scale. reflexivity.
Qed.

(** A primer perturbation moves the raw keystream by a primer-INDEPENDENT amount ([lfg_raw L d]):
    an attacker recovers the fixed coefficient columns by perturbing one primer digit at a time.
    This is the constructive core of "a linear PRNG is broken by linear algebra." *)
Theorem lfg_raw_delta_primer_independent :
  forall L steps p d,
    length p = length d ->
    lfg_raw L (zadd p d) steps = zadd (lfg_raw L p steps) (lfg_raw L d steps).
Proof.
  intros L steps p d Hlen. apply lfg_raw_additive. exact Hlen.
Qed.

(** Digit-wise mod 10 through a map. *)
Lemma nth_map_mod :
  forall l i, nth i (map (fun x => x mod m10) l) 0 = (nth i l 0) mod m10.
Proof.
  induction l as [| x xs IH]; intros i; simpl.
  - destruct i; reflexivity.
  - destruct i; simpl.
    + reflexivity.
    + apply IH.
Qed.

(** Keystream-level superposition -- the property the CAS witness checks numerically: the reduced
    (mod 10) keystream digit of a summed primer is the mod-10 sum of the two keystream digits.
    Because the raw generator is additive and [(x + y) mod 10 = (x mod 10 + y mod 10) mod 10]. *)
Theorem gromark_keystream_superposition :
  forall L steps a b i,
    length a = L -> length b = L ->
    nth i (map (fun x => x mod m10) (lfg_raw L (zadd a b) steps)) 0
    = (nth i (map (fun x => x mod m10) (lfg_raw L a steps)) 0
       + nth i (map (fun x => x mod m10) (lfg_raw L b steps)) 0) mod m10.
Proof.
  intros L steps a b i Ha Hb.
  assert (Hlen : length a = length b) by (rewrite Ha, Hb; reflexivity).
  assert (Hlfg : length (lfg_raw L a steps) = length (lfg_raw L b steps))
    by (rewrite !lfg_raw_length, Hlen; reflexivity).
  rewrite !nth_map_mod.
  rewrite lfg_raw_additive by exact Hlen.
  destruct (Nat.lt_ge_cases i (length (lfg_raw L a steps))) as [Hlt | Hge].
  - rewrite zadd_nth by exact Hlfg.
    rewrite Zplus_mod. reflexivity.
  - rewrite (nth_overflow (lfg_raw L a steps)) by exact Hge.
    rewrite (nth_overflow (lfg_raw L b steps)) by (rewrite <- Hlfg; exact Hge).
    rewrite (nth_overflow (zadd _ _)).
    + reflexivity.
    + rewrite zadd_length by exact Hlfg. exact Hge.
Qed.

(** ** Linking [lfg_raw] to the REAL Gromark keystream (reduce-each-step)

    Gromark reduces mod 10 at EVERY step ([next_digit]); [lfg_raw] reduces only at the end.  They
    produce the same digits because [mod 10] is a ring homomorphism: a sum's residue depends only on
    the summands' residues.  So [gromark_keystream] is the actual cipher keystream, not a stand-in --
    and the linearity theorems above are about the real object. *)
Definition next_digit (L : nat) (k : list Z) : Z :=
  ((nth (length k - L) k 0) + (nth (length k - L + 1) k 0)) mod m10.

Fixpoint gromark_extend (L : nat) (k : list Z) (steps : nat) : list Z :=
  match steps with
  | O => k
  | S s => gromark_extend L (k ++ [next_digit L k]) s
  end.

Lemma gromark_extend_length :
  forall L steps k, length (gromark_extend L k steps) = (length k + steps)%nat.
Proof.
  intros L steps. induction steps as [| s IH]; intro k; simpl.
  - lia.
  - rewrite IH, length_app. simpl. lia.
Qed.

Lemma step_congruent_mod10 :
  forall L k1 k2,
    length k1 = length k2 ->
    map (fun x => x mod m10) k1 = map (fun x => x mod m10) k2 ->
    (next_raw L k1) mod m10 = (next_digit L k2) mod m10.
Proof.
  intros L k1 k2 Hlen Hmap. unfold next_raw, next_digit.
  assert (Hnth : forall i, (nth i k1 0) mod m10 = (nth i k2 0) mod m10).
  { intro i.
    replace ((nth i k1 0) mod m10) with (nth i (map (fun x => x mod m10) k1) 0)
      by (rewrite nth_map_mod; reflexivity).
    replace ((nth i k2 0) mod m10) with (nth i (map (fun x => x mod m10) k2) 0)
      by (rewrite nth_map_mod; reflexivity).
    rewrite Hmap. reflexivity. }
  rewrite Hlen.
  rewrite (Zmod_mod (nth (length k2 - L) k2 0 + nth (length k2 - L + 1) k2 0) m10).
  rewrite Zplus_mod. rewrite (Hnth (length k2 - L)%nat), (Hnth (length k2 - L + 1)%nat).
  rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma lfg_raw_eq_gromark_extend_mod10 :
  forall L steps k1 k2,
    length k1 = length k2 ->
    map (fun x => x mod m10) k1 = map (fun x => x mod m10) k2 ->
    map (fun x => x mod m10) (lfg_raw L k1 steps)
    = map (fun x => x mod m10) (gromark_extend L k2 steps).
Proof.
  intros L steps. induction steps as [| s IH]; intros k1 k2 Hlen Hmap; simpl.
  - exact Hmap.
  - apply IH.
    + rewrite !length_app. rewrite Hlen. reflexivity.
    + rewrite !map_app. simpl. rewrite Hmap. f_equal. f_equal.
      apply step_congruent_mod10; assumption.
Qed.

Theorem gromark_keystream_is_real :
  forall primer steps,
    gromark_keystream primer steps
    = map (fun x => x mod m10) (gromark_extend (length primer) primer steps).
Proof.
  intros primer steps. unfold gromark_keystream.
  apply lfg_raw_eq_gromark_extend_mod10; reflexivity.
Qed.

(** * 6. Instance (c): Gromark is the feedforward register instance

    Gromark encrypts with [senc m26 (gromark digit schedule)] over the identity alphabet.  Its
    keystream is a pure function of the primer (no plaintext feedback), so it is literally the
    fixed-schedule instance (a), and its round-trip is [senc_is_feedback_instance] applied to the
    Gromark schedule. *)
Definition gromark_sched (primer : list Z) (n : nat) : nat -> Z :=
  fun i => nth i (gromark_keystream primer (n - length primer)) 0.

Theorem gromark_is_feedback_instance :
  forall primer msg,
    text msg ->
    sdec m26 (gromark_sched primer (length msg))
             (senc m26 (gromark_sched primer (length msg)) msg) = msg.
Proof.
  intros primer msg Htext.
  apply senc_is_feedback_instance. exact Htext.
Qed.

(** * 7. Concrete test vectors (pinned with vm_compute; mirrored in cas/28_keystream.gp) *)

(* Autokey: ATTACKATDAWN / LEMON -> LXFOPKTMDCGN via the generic feedback model. *)
Definition msg_ATTACK : list Z := [0;19;19;0;2;10;0;19;3;0;22;13].
Definition key_LEMON  : list Z := [11;4;12;14;13].
Definition ct_LXFOPK  : list Z := [11;23;5;14;15;10;19;12;3;2;6;13].

Theorem autokey_test_vector :
  autokey_enc key_LEMON msg_ATTACK = ct_LXFOPK.
Proof. vm_compute. reflexivity. Qed.

Theorem autokey_test_vector_roundtrip :
  autokey_dec key_LEMON ct_LXFOPK = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.

(* Gromark: primer 32941 -> running key 3 2 9 4 1 5 1 3 5 6 (via lfg_raw then mod 10). *)
Definition primer_32941 : list Z := [3;2;9;4;1].

Theorem gromark_keystream_test_vector :
  gromark_keystream primer_32941 5 = [3;2;9;4;1;5;1;3;5;6].
Proof. vm_compute. reflexivity. Qed.

(* Attested ACA WRIGHT/643125 -> running key 6431250743757. *)
Definition primer_643125 : list Z := [6;4;3;1;2;5].

Theorem gromark_keystream_WRIGHT :
  gromark_keystream primer_643125 7 = [6;4;3;1;2;5;0;7;4;3;7;5;7].
Proof. vm_compute. reflexivity. Qed.

(* Superposition, concrete: keystream(e0 + e1) =digitwise (ks(e0) + ks(e1)) mod 10 at index 5. *)
Theorem gromark_superposition_concrete :
  let p1 := [1;0;0;0;0] in
  let p2 := [0;1;0;0;0] in
  nth 5 (map (fun x => x mod m10) (lfg_raw 5 (zadd p1 p2) 5)) 0
  = (nth 5 (map (fun x => x mod m10) (lfg_raw 5 p1 5)) 0
     + nth 5 (map (fun x => x mod m10) (lfg_raw 5 p2 5)) 0) mod m10.
Proof. vm_compute. reflexivity. Qed.
