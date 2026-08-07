From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Gromark: GROnsfeld with Mixed Alphabet and Running Key — a PRNG keystream cipher

    Gromark (ACA; introduced by DUMBO, The Cryptogram, Mar-Apr 1969) drives a Gronsfeld-style
    numeric shift with a *self-extending* running key generated from a short numeric primer.  The
    interesting, novel-relevant part — and the focus of this file — is the KEYSTREAM GENERATOR: a
    lagged-Fibonacci sequence mod 10.  It is the closest classical analogue to a modern PRNG /
    stream cipher: a fixed finite seed (the primer) deterministically unrolls into an arbitrarily
    long pseudo-random digit stream, with NO dependence on the plaintext (contrast Autokey's
    plaintext feedback) and NO periodicity at the key length (contrast Vigenere).

    ** The exact recurrence (verified against the ACA definition).

    A numeric primer of length [L] (digits 0..9) is extended by adding the pair of digits at lag [L]
    and [L-1], dropping the 10's carry, and appending: "the 1st plus 2nd giving the (L+1)-th, the 2nd
    plus 3rd giving the (L+2)-th, etc."  ACA worked example (cryptogram.org / Young Tyros), keyword
    WRIGHT -> primer 643125 (L = 6):

        6 4 3 1 2 5 | 0 7 4 3 7 5 7 ...
          k[6]  = k[0]+k[1] = 6+4 = 10 -> 0
          k[7]  = k[1]+k[2] = 4+3 = 7
          k[8]  = k[2]+k[3] = 3+1 = 4
          k[9]  = k[3]+k[4] = 1+2 = 3
          k[10] = k[4]+k[5] = 2+5 = 7
          k[11] = k[5]+k[6] = 5+0 = 5
          k[12] = k[6]+k[7] = 0+7 = 7 ...

    So, 0-based, for i >= L the new digit is

        k[i] = (k[i - L] + k[i - L + 1]) mod 10.

    This is a lagged-Fibonacci generator LFG(L, L-1, +) mod 10.  NB: the taps are a FIXED lag [L],
    [L-1] measured from position [i] — NOT "the two most recently generated digits" (a lag-1/lag-2
    reading some tutorials give, which produces a DIFFERENT sequence and is not the ACA cipher).  We
    verified against the WRIGHT/643125 running key above (each digit reproduced exactly).

    ** The Gronsfeld shift.

    We model the keystream generator faithfully and drive the classical [senc]/[sdec] stream shift
    over the IDENTITY (unmixed) alphabet mod 26 with it — isolating the PRNG.  The "mixed alphabet"
    layer of Gromark (a keyed Sym(26) permutation applied to plaintext before / ciphertext after)
    is a separate, COMPOSABLE bijection (see Substitution.v); it does not touch the keystream and is
    orthogonal to everything proven here.

    Proven here:

    - [gromark_keystream_recurrence] — the generated keystream obeys its defining lagged-Fibonacci
                                       law k[i] = (k[i-L] + k[i-L+1]) mod 10 for all L <= i < n.
                                       This is the PRNG-CORRECTNESS theorem, the heart of the cipher.
    - [gromark_roundtrip]            — decrypt inverts encrypt: with the primer fixed, the keystream
                                       is deterministic, so dec regenerates the identical schedule and
                                       subtracts.  Headline correctness.
    - [gromark_test_vector]          — the ACA primer WRIGHT/643125 produces running key 6431250743...,
                                       and primer 32941 produces 3294151356..., by computation (pinned
                                       with vm_compute); plus a concrete Gronsfeld encipherment.

    Honest closure: the recurrence is proven for EVERY primer of length [L >= 2] (the well-defined
    regime; see note at [gromark_keystream_recurrence]) and every length [n], over all indices
    [L <= i < n]; the roundtrip for every primer and every all-residue message
    (the mod-26 shift only needs residue plaintext; the mod-10 keystream is unconstrained digits).

    Cross-confirmed numerically by ciphering/cas/13_gromark.gp. *)

(** The keystream digit modulus (base 10) and the alphabet modulus (26). *)
Definition m10 : Z := 10.
Definition m26 : Z := 26.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** The lagged-Fibonacci keystream generator

    Given the running key built so far [k] (length >= L), the next digit taps positions [len-L] and
    [len-L+1] — the pair at lag [L] and [L-1] from the tail — and reduces the sum mod 10. *)
Definition next_digit (L : nat) (k : list Z) : Z :=
  ((nth (length k - L) k 0) + (nth (length k - L + 1) k 0)) mod m10.

(** Extend the running key by [steps] digits, appending one lagged-Fibonacci digit at a time. *)
Fixpoint gromark_extend (L : nat) (k : list Z) (steps : nat) : list Z :=
  match steps with
  | O => k
  | S s => gromark_extend L (k ++ [next_digit L k]) s
  end.

(** The length-[n] running key from [primer] (of length [L]).  If [n <= L] we take the first [n]
    primer digits; otherwise we extend the full primer by [n - L] digits, landing at length [n]. *)
Definition gromark_ks (primer : list Z) (n : nat) : list Z :=
  let L := length primer in
  if Nat.leb n L then firstn n primer
  else gromark_extend L primer (n - L).

(** ** Structural facts about [gromark_extend]: it only appends, and grows length by [steps]. *)

Lemma gromark_extend_length :
  forall L steps k, length (gromark_extend L k steps) = (length k + steps)%nat.
Proof.
  intros L steps. induction steps as [| s IH]; intro k; simpl.
  - lia.
  - rewrite IH, length_app. simpl. lia.
Qed.

(** Extension appends: there is a suffix [ext] with [gromark_extend L k steps = k ++ ext].
    Hence [nth i] is preserved for every original index [i < length k]. *)
Lemma gromark_extend_app :
  forall L steps k, exists ext, gromark_extend L k steps = k ++ ext.
Proof.
  intros L steps. induction steps as [| s IH]; intro k; simpl.
  - exists []. rewrite app_nil_r. reflexivity.
  - destruct (IH (k ++ [next_digit L k])) as [ext Hext].
    exists ([next_digit L k] ++ ext).
    rewrite Hext, app_assoc. reflexivity.
Qed.

Lemma gromark_extend_nth_stable :
  forall L steps k i, (i < length k)%nat ->
    nth i (gromark_extend L k steps) 0 = nth i k 0.
Proof.
  intros L steps k i Hi.
  destruct (gromark_extend_app L steps k) as [ext Hext].
  rewrite Hext. rewrite app_nth1 by exact Hi. reflexivity.
Qed.

(** ** The recurrence invariant, preserved along extension.

    [Recurs L g] says every index [i] with [L <= i < length g] obeys the lagged-Fibonacci law. *)
Definition Recurs (L : nat) (g : list Z) : Prop :=
  forall i, (L <= i < length g)%nat ->
    nth i g 0 = ((nth (i - L) g 0) + (nth (i - L + 1) g 0)) mod m10.

(** A primer of length exactly [L] satisfies [Recurs] vacuously: no index [i >= L] is in range. *)
Lemma Recurs_primer :
  forall L primer, length primer = L -> Recurs L primer.
Proof.
  intros L primer Hlen i [Hlo Hhi]. rewrite Hlen in Hhi. lia.
Qed.

(** One extension step preserves [Recurs] when the key is long enough for the tap [L >= 1,
    length k >= L].  The single new element (index [length k]) satisfies the law BY DEFINITION of
    [next_digit]; every old element is unchanged (appending does not touch [nth i] for [i < len]),
    and its two taps are also unchanged (they are at indices [< length k]). *)
Lemma Recurs_step :
  forall L k, (2 <= L)%nat -> (L <= length k)%nat ->
    Recurs L k -> Recurs L (k ++ [next_digit L k]).
Proof.
  intros L k HL Hlen HR i [Hlo Hhi].
  rewrite length_app in Hhi. simpl in Hhi.
  (* case on whether i is the freshly appended index (= length k) or an old index (< length k) *)
  destruct (Nat.eq_dec i (length k)) as [Heq | Hne].
  - (* the new element: nth (length k) (k ++ [d]) 0 = d = next_digit, and its taps are old. *)
    subst i.
    rewrite nth_middle.
    unfold next_digit.
    (* the two taps land at indices length k - L and length k - L + 1, both < length k *)
    rewrite (app_nth1 k [_] 0) by lia.
    rewrite (app_nth1 k [_] 0) by lia.
    reflexivity.
  - (* an old element i < length k: value and both taps unchanged by the append. *)
    assert (Hi : (i < length k)%nat) by lia.
    rewrite app_nth1 by exact Hi.
    rewrite (app_nth1 k [_] 0) by lia.
    rewrite (app_nth1 k [_] 0) by lia.
    apply HR. lia.
Qed.

(** Extension by any number of steps preserves [Recurs] (length stays >= L throughout). *)
Lemma Recurs_extend :
  forall L steps k, (2 <= L)%nat -> (L <= length k)%nat ->
    Recurs L k -> Recurs L (gromark_extend L k steps).
Proof.
  intros L steps. induction steps as [| s IH]; intros k HL Hlen HR; simpl.
  - exact HR.
  - apply IH.
    + exact HL.
    + rewrite length_app. simpl. lia.
    + apply Recurs_step; assumption.
Qed.

(** ** PRNG correctness: the generated keystream obeys the lagged-Fibonacci recurrence.

    For any primer of length [L >= 2] and any requested length [n], every keystream index in
    [L .. n) satisfies k[i] = (k[i-L] + k[i-L+1]) mod 10.  When [n <= L] the claim is vacuous
    (there are no in-range indices); the content is for [n > L].  ([L >= 2] is the well-defined
    regime: the two taps at lag [L] and [L-1] are then STRICTLY before [i]; with [L = 1] the second
    tap [i-L+1 = i] would be self-referential — a degenerate case the ACA cipher never uses, its
    canonical primer having length 5.) *)
Theorem gromark_keystream_recurrence :
  forall primer n,
    (2 <= length primer)%nat ->
    let L := length primer in
    forall i, (L <= i < n)%nat ->
      nth i (gromark_ks primer n) 0
      = ((nth (i - L) (gromark_ks primer n) 0)
         + (nth (i - L + 1) (gromark_ks primer n) 0)) mod m10.
Proof.
  intros primer n Hprimer L i [Hlo Hhi].
  unfold gromark_ks. fold L.
  destruct (Nat.leb n L) eqn:Hle.
  - (* n <= L: no in-range i, contradiction *)
    apply Nat.leb_le in Hle. lia.
  - apply Nat.leb_gt in Hle.
    (* the extended key has length L + (n - L) = n, so i (< n) is in range *)
    apply Recurs_extend.
    + exact Hprimer.
    + subst L. reflexivity.
    + apply Recurs_primer. reflexivity.
    + split.
      * exact Hlo.
      * rewrite gromark_extend_length. subst L. lia.
Qed.

(** ** The cipher: Gronsfeld shift over the identity alphabet, driven by the keystream schedule.

    The schedule reads position [i] off the length-[n] running key ([n] = message length).  We
    reduce each keystream DIGIT mod 26 implicitly through [mshift] (mod-26 add); digits are 0..9 so
    this is just the digit itself, but stating it via the schedule keeps the composition with the
    library exact. *)
Definition gromark_sched (primer : list Z) (n : nat) : nat -> Z :=
  fun i => nth i (gromark_ks primer n) 0.

Definition gromark_enc (primer msg : list Z) : list Z :=
  senc m26 (gromark_sched primer (length msg)) msg.
Definition gromark_dec (primer ct : list Z) : list Z :=
  sdec m26 (gromark_sched primer (length ct)) ct.

(** ** Correctness: decryption inverts encryption.

    The keystream is a pure function of the primer and the length, so dec (given the same primer,
    and [length ct = length (enc msg) = length msg]) regenerates the IDENTICAL schedule and subtracts
    it back.  Follows from [stream_roundtrip] once the two schedules are seen to coincide. *)

Lemma senc_length :
  forall p sched m, length (senc p sched m) = length m.
Proof.
  intros p sched m. unfold senc, mapi.
  generalize 0%nat. induction m as [| x xs IH]; intro i; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Theorem gromark_roundtrip :
  forall primer msg, text msg -> gromark_dec primer (gromark_enc primer msg) = msg.
Proof.
  intros primer msg Htext. unfold gromark_dec, gromark_enc.
  (* the ciphertext has the same length as the message, so dec rebuilds the same schedule *)
  rewrite senc_length.
  apply stream_roundtrip. exact Htext.
Qed.

(** ** Concrete test vectors (computed independently; pinned with vm_compute)

    Two attested ACA running keys, plus a concrete Gronsfeld encipherment. *)

(* Attested ACA example: keyword WRIGHT -> primer 643125, running key 6431250743757... *)
Definition primer_643125 : list Z := [6;4;3;1;2;5].

Theorem gromark_ks_WRIGHT :
  gromark_ks primer_643125 13 = [6;4;3;1;2;5;0;7;4;3;7;5;7].
Proof. vm_compute. reflexivity. Qed.

(* primer 32941 (L = 5): running key 3 2 9 4 1 5 1 3 5 6 (k[9] = k[4]+k[5] = 1+5 = 6). *)
Definition primer_32941 : list Z := [3;2;9;4;1].

Theorem gromark_ks_test_vector :
  gromark_ks primer_32941 10 = [3;2;9;4;1;5;1;3;5;6].
Proof. vm_compute. reflexivity. Qed.

(* the recurrence pinned concretely at the first extended positions (indices 5..9) *)
Theorem gromark_ks_recurrence_concrete :
  let g := gromark_ks primer_32941 10 in
  nth 5 g 0 = (nth 0 g 0 + nth 1 g 0) mod m10 /\
  nth 6 g 0 = (nth 1 g 0 + nth 2 g 0) mod m10 /\
  nth 7 g 0 = (nth 2 g 0 + nth 3 g 0) mod m10 /\
  nth 8 g 0 = (nth 3 g 0 + nth 4 g 0) mod m10 /\
  nth 9 g 0 = (nth 4 g 0 + nth 5 g 0) mod m10.
Proof. intro g. unfold g. vm_compute. repeat apply conj; reflexivity. Qed.

(* Gronsfeld encipher of HELLOWORLD (length 10) by keystream 3 2 9 4 1 5 1 3 5 6.
   H=7 E=4 L=11 L=11 O=14 W=22 O=14 R=17 L=11 D=3
   -> (7+3) (4+2) (11+9) (11+4) (14+1) (22+5) (14+1) (17+3) (11+5) (3+6) mod 26
   =  10 6 20 15 15 1 15 20 16 9  = K G U P P B P U Q J *)
Definition msg_HELLOWORLD : list Z := [7;4;11;11;14;22;14;17;11;3].
Definition ct_KGUPPBPUQJ  : list Z := [10;6;20;15;15;1;15;20;16;9].

Theorem gromark_test_vector :
  gromark_enc primer_32941 msg_HELLOWORLD = ct_KGUPPBPUQJ.
Proof. vm_compute. reflexivity. Qed.

Theorem gromark_test_vector_roundtrip :
  gromark_dec primer_32941 ct_KGUPPBPUQJ = msg_HELLOWORLD.
Proof. vm_compute. reflexivity. Qed.
