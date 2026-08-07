From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Running key, Progressive key, Interrupted key — three feedforward keystreams

    All three ciphers in this file are Vigenere over the 26-letter alphabet, i.e. exactly
    [CipherTheory.StreamShiftCipher] at modulus [m26], differing ONLY in the choice of the key
    schedule [sched : nat -> Z].  This is the payoff of the schedule abstraction: three distinct
    classical keystream ciphers are three [sched] instances, and the round-trip correctness for each
    is a one-line instance of the reusable [stream_roundtrip] (or, for the stateful interrupted key,
    an autokey-style FIFO/counter argument).

    They sit at different points on the FEEDFORWARD keystream spectrum, between Vigenere's short
    PERIODIC schedule and the one-time pad's UNIFORM-RANDOM schedule:

    - **Running key**    — [sched i = keytext[i]] for a keytext at least as long as the message: a
                           FIXED, NON-PERIODIC schedule (a "book").  Period = message length; the key
                           never repeats within one message.  WEAKNESS: unlike the OTP, the keystream
                           is NATURAL-LANGUAGE text, so its symbols are highly non-uniform (English
                           letter frequencies) and correlated (digraph structure) — see the weakness
                           note at [runkey_weakness].
    - **Progressive key** — [sched i = (base[i mod L] + (i / L) * step) mod 26]: a COUNTER-ADVANCED
                           schedule.  Each period the whole tableau row advances by a fixed [step];
                           a deterministic counter drives the keystream (no plaintext feedback).
    - **Interrupted key** — the key restarts from its beginning whenever a chosen TRIGGER plaintext
                           letter appears: a DATA-TRIGGERED-RESET schedule (stateful, plaintext
                           dependent, like autokey).  Modelled operationally as a key-index counter
                           that resets after emitting the trigger, and proven to round-trip
                           sequentially. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ============================================================================================ *)
(** ** 1. Running key: a fixed, non-periodic, message-length keystream (a "book") *)
(** ============================================================================================ *)

(** The schedule reads position [i] straight off the keytext (the "book").  Provided the keytext is
    at least as long as the message, no default is ever needed within range — but even out of range
    the definition is total (the round-trip holds for the given [sched] whatever it returns past the
    end, because [senc]/[sdec] use the SAME schedule). *)
Definition runkey_sched (keytext : list Z) : nat -> Z :=
  fun i => nth i keytext 0.

Definition runkey_enc (keytext msg : list Z) : list Z := senc m26 (runkey_sched keytext) msg.
Definition runkey_dec (keytext ct  : list Z) : list Z := sdec m26 (runkey_sched keytext) ct.

(** ** Correctness: decryption inverts encryption.

    A direct instance of [stream_roundtrip] with [sched i = nth i keytext 0].  Holds for ANY
    keytext and any all-residue message; when the keytext is shorter than the message the tail
    shifts read the [nth] default [0] (identity shift), which still round-trips — so correctness is
    unconditional in the keytext length. *)
Theorem runkey_roundtrip :
  forall keytext msg, text msg -> runkey_dec keytext (runkey_enc keytext msg) = msg.
Proof.
  intros keytext msg Htext. unfold runkey_dec, runkey_enc.
  apply stream_roundtrip. exact Htext.
Qed.

(** ** WEAKNESS: the keystream is natural-language, NOT uniform.

    The one-time pad and the running key share the "key at least as long as the message, used once"
    structure — but the OTP key is UNIFORM RANDOM, whereas the running-key keystream is ordinary
    text.  We witness the structural gap by a *counting* fact: a real book keytext is drawn from a
    tiny non-uniform subset of all 26^n strings (its symbols follow English frequencies and digraph
    structure), so knowing the plaintext is language lets the analyst peel key and message apart
    (the classic running-key attack: subtract a probable word, test the residual key for
    readability).  Here we pin the mechanical consequence that makes the attack possible: for a
    KNOWN keytext the cipher is a plain Vigenere with that schedule, i.e. the shift at every position
    is a deterministic function of the (non-uniform) keytext — [otp_symbol_key]-style uniqueness
    holds per position but, crucially, the KEY DISTRIBUTION is language, not uniform.  The uniform
    OTP counterpart lives in [Vigenere.otp_symbol_key]; the exhaustive uniformity story is
    ciphering/cas/03. *)
Corollary runkey_shift_is_keytext_determined :
  forall keytext msg,
    runkey_enc keytext msg
    = List.map (fun p => p) (mapi (fun i x => mshift m26 (nth i keytext 0) x) msg).
Proof.
  intros keytext msg. unfold runkey_enc, senc, runkey_sched. rewrite map_id. reflexivity.
Qed.

(** ** Running-key test vector (independently computed; pinned with vm_compute).

    Plaintext  ATTACKATDAWN = [0;19;19;0;2;10;0;19;3;0;22;13]
    Keytext    THEQUICKBROW ("THE QUICK BROWn ...", a book):
               T=19 H=7 E=4 Q=16 U=20 I=8 C=2 K=10 B=1 R=17 O=14 W=22
    Ciphertext c_i = (msg_i + key_i) mod 26:
       (0+19)(19+7)(19+4)(0+16)(2+20)(10+8)(0+2)(19+10)(3+1)(0+17)(22+14)(13+22) mod 26
     = 19  0    23   16   22   18   2   3    4   17   10   9
     = T  A    X    Q    W    S    C   D    E   R    K    J  *)
Definition msg_ATTACK  : list Z := [0;19;19;0;2;10;0;19;3;0;22;13].
Definition key_THEQUICK : list Z := [19;7;4;16;20;8;2;10;1;17;14;22].
Definition ct_TAXQWSCDERKJ : list Z := [19;0;23;16;22;18;2;3;4;17;10;9].

Theorem runkey_test_vector :
  runkey_enc key_THEQUICK msg_ATTACK = ct_TAXQWSCDERKJ.
Proof. vm_compute. reflexivity. Qed.

Theorem runkey_test_vector_roundtrip :
  runkey_dec key_THEQUICK ct_TAXQWSCDERKJ = msg_ATTACK.
Proof. vm_compute. reflexivity. Qed.

(** ============================================================================================ *)
(** ** 2. Progressive key: a counter-advanced keystream *)
(** ============================================================================================ *)

(** The Vigenere key [base] (length [L]) is used period by period, but each successive period the
    whole row is advanced by a fixed increment [step]: at position [i] the shift is the base letter
    [base[i mod L]] plus [(i / L) * step], reduced mod 26.  A deterministic counter ([i / L], the
    period index) drives the keystream — no plaintext feedback. *)
Definition progkey_sched (base : list Z) (step : Z) : nat -> Z :=
  fun i => (nth (i mod length base) base 0 + Z.of_nat (i / length base) * step) mod m26.

Definition progkey_enc (base : list Z) (step : Z) (msg : list Z) : list Z :=
  senc m26 (progkey_sched base step) msg.
Definition progkey_dec (base : list Z) (step : Z) (ct : list Z) : list Z :=
  sdec m26 (progkey_sched base step) ct.

(** ** Correctness: decryption inverts encryption.

    Again a direct [stream_roundtrip] instance: the schedule is a fixed function of position, so dec
    regenerates the identical shift at every index and subtracts it. *)
Theorem progkey_roundtrip :
  forall base step msg, text msg -> progkey_dec base step (progkey_enc base step msg) = msg.
Proof.
  intros base step msg Htext. unfold progkey_dec, progkey_enc.
  apply stream_roundtrip. exact Htext.
Qed.

(** ** [step = 0] collapses progressive key to plain Vigenere.

    With no progression the counter term vanishes and the schedule is [base[i mod L] mod 26] —
    exactly the periodic Vigenere schedule.  This places progressive key ON the spectrum: it IS
    Vigenere plus a counter, degenerating to Vigenere when the counter increment is zero.  (The
    residual outer [mod 26] is harmless: on a well-formed base each letter is already a residue, and
    [senc] would reduce it anyway.) *)
Theorem progkey_step0_is_vigenere :
  forall base msg,
    progkey_enc base 0 msg = senc m26 (fun i => (nth (i mod length base) base 0) mod m26) msg.
Proof.
  intros base msg. unfold progkey_enc.
  apply senc_ext. intro i. unfold progkey_sched.
  rewrite Z.mul_0_r, Z.add_0_r. reflexivity.
Qed.

(** ** Progressive-key test vector (independently computed; pinned with vm_compute).

    Plaintext ATTACK = [0;19;19;0;2;10]   base AB = [0;1] (L = 2)   step = 3.
    period(i) = i / 2 :  i=0,1 -> 0 ; i=2,3 -> 1 ; i=4,5 -> 2.
    shift_i = (base[i mod 2] + period(i)*3) mod 26:
       i=0: (0 + 0) = 0     i=1: (1 + 0) = 1
       i=2: (0 + 3) = 3     i=3: (1 + 3) = 4
       i=4: (0 + 6) = 6     i=5: (1 + 6) = 7
    c_i = (msg_i + shift_i) mod 26:
       (0+0)(19+1)(19+3)(0+4)(2+6)(10+7) = 0 20 22 4 8 17 = A U W E I R  *)
Definition msg_ATTACK6 : list Z := [0;19;19;0;2;10].
Definition base_AB     : list Z := [0;1].
Definition ct_AUWEIR   : list Z := [0;20;22;4;8;17].

Theorem progkey_test_vector :
  progkey_enc base_AB 3 msg_ATTACK6 = ct_AUWEIR.
Proof. vm_compute. reflexivity. Qed.

Theorem progkey_test_vector_roundtrip :
  progkey_dec base_AB 3 ct_AUWEIR = msg_ATTACK6.
Proof. vm_compute. reflexivity. Qed.

(** ============================================================================================ *)
(** ** 3. Interrupted key: a data-triggered-reset keystream (stateful) *)
(** ============================================================================================ *)

(** The key [key] (length [L]) is applied Vigenere-style, but the key POSITION restarts from 0
    whenever the current PLAINTEXT symbol equals a chosen trigger letter [trig].  This is a stateful,
    plaintext-dependent schedule (in the same family as autokey): the shift applied to symbol [i] is
    [key[pos]], where [pos] advances by 1 each symbol but is RESET to 0 immediately after a symbol
    whose plaintext equals [trig].  Because [trig] is a PLAINTEXT property, decryption is sequential
    but exact: recovering plaintext symbol [i] reveals whether to reset [pos] for symbol [i+1].

    We model both directions with an explicit key-position counter [pos] threaded through the fold.
    Enc reads plaintext [m], resetting [pos] when [m = trig]; dec recovers [m] first, then makes the
    SAME reset decision — so the two counters stay identical and each step cancels via
    [mshift_correct]. *)

(** Advance the key position: reset to 0 after a trigger plaintext symbol, else increment (wrapping
    at [L] so the index stays in range for a length-[L] key). *)
Definition next_pos (L : nat) (trig m : Z) (pos : nat) : nat :=
  if Z.eqb m trig then 0%nat else ((S pos) mod L).

Fixpoint intr_enc_pos (key : list Z) (trig : Z) (pos : nat) (msg : list Z) : list Z :=
  match msg with
  | [] => []
  | m :: ms =>
      let L := length key in
      mshift m26 (nth pos key 0) m
        :: intr_enc_pos key trig (next_pos L trig m pos) ms
  end.

Fixpoint intr_dec_pos (key : list Z) (trig : Z) (pos : nat) (ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      let L := length key in
      let m := munshift m26 (nth pos key 0) c in
      m :: intr_dec_pos key trig (next_pos L trig m pos) cs
  end.

Definition intrkey_enc (key : list Z) (trig : Z) (msg : list Z) : list Z :=
  intr_enc_pos key trig 0 msg.
Definition intrkey_dec (key : list Z) (trig : Z) (ct : list Z) : list Z :=
  intr_dec_pos key trig 0 ct.

(** ** Correctness: decryption inverts encryption.

    Induction on the plaintext, generalizing over the shared key position [pos].  Each step:
    [munshift k (mshift k m) = m] by [mshift_correct], so dec recovers exactly [m]; both directions
    then compute [next_pos L trig m pos] on the SAME [m] and recurse with equal positions. *)
Lemma intr_roundtrip_gen :
  forall msg key trig pos,
    Forall (in_range m26) msg ->
    intr_dec_pos key trig pos (intr_enc_pos key trig pos msg) = msg.
Proof.
  induction msg as [| m ms IH]; intros key trig pos Hall.
  - reflexivity.
  - inversion Hall as [| ? ? Hm Hrest]; subst.
    simpl.
    rewrite mshift_correct by (first [ unfold m26; lia | exact Hm ]).
    rewrite IH by exact Hrest. reflexivity.
Qed.

Theorem intrkey_roundtrip :
  forall key trig msg, text msg -> intrkey_dec key trig (intrkey_enc key trig msg) = msg.
Proof.
  intros key trig msg Htext. unfold intrkey_dec, intrkey_enc.
  apply intr_roundtrip_gen. exact Htext.
Qed.

(** ** Interrupted-key test vector (independently computed; pinned with vm_compute).

    key KEY = [10;4;24] (K E Y), trigger = A = 0.
    Plaintext ABACAX = [0;1;0;2;0;23]:
       i=0 m=0(A=trig): pos=0 key[0]=10 -> (0+10)=10 ; A is trigger -> reset pos to 0
       i=1 m=1        : pos=0 key[0]=10 -> (1+10)=11 ; not trigger -> pos=1
       i=2 m=0(A=trig): pos=1 key[1]=4  -> (0+4) =4  ; trigger -> reset pos to 0
       i=3 m=2        : pos=0 key[0]=10 -> (2+10)=12 ; not trigger -> pos=1
       i=4 m=0(A=trig): pos=1 key[1]=4  -> (0+4) =4  ; trigger -> reset pos to 0
       i=5 m=23       : pos=0 key[0]=10 -> (23+10)=33 mod 26 = 7
    Ciphertext = [10;11;4;12;4;7] = K L E M E H  *)
Definition key_KEY   : list Z := [10;4;24].
Definition msg_ABACAX : list Z := [0;1;0;2;0;23].
Definition ct_KLEMEH  : list Z := [10;11;4;12;4;7].

Theorem intrkey_test_vector :
  intrkey_enc key_KEY 0 msg_ABACAX = ct_KLEMEH.
Proof. vm_compute. reflexivity. Qed.

Theorem intrkey_test_vector_roundtrip :
  intrkey_dec key_KEY 0 ct_KLEMEH = msg_ABACAX.
Proof. vm_compute. reflexivity. Qed.

(** ** When the trigger never occurs, interrupted key is plain Vigenere.

    If no plaintext symbol equals [trig], the position counter simply advances [(S pos) mod L] every
    step — the periodic Vigenere schedule.  This anchors interrupted key ON the spectrum: it is
    Vigenere whose period is broken only where the data triggers a reset. *)
Theorem intrkey_no_trigger_advances :
  forall key trig pos m ms,
    m <> trig ->
    intr_enc_pos key trig pos (m :: ms)
    = mshift m26 (nth pos key 0) m
        :: intr_enc_pos key trig ((S pos) mod length key) ms.
Proof.
  intros key trig pos m ms Hne. simpl. unfold next_pos.
  destruct (Z.eqb m trig) eqn:Heq.
  - apply Z.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.
