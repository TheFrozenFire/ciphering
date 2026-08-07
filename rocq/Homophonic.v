From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Homophonic and Baconian: two "non-standard monoalphabetic" maps

    Both ciphers here still act one-symbol-at-a-time (monoalphabetic in the loose sense: the map is
    fixed and position-independent), but they break the shape of a plain substitution [Sym(26)] in
    opposite directions.

    - HOMOPHONIC — a *one-to-many* map.  A single plaintext letter has SEVERAL ciphertext codes; the
      encoder picks any one of them.  Because a code carries strictly more room than 26 letters need,
      the common letters are given MORE codes, which flattens the ciphertext's symbol-frequency
      histogram toward uniform.  Correctness is therefore not a two-sided inverse but a RIGHT inverse:
      whatever homophone the encoder chose, the decoder recovers the letter — [decode (encode x i) = x]
      for every choice index [i].  (There is no left inverse: [encode] is not even a function of [x]
      alone, and two different codes for the same letter are equal after decoding but not before.)

    - BACONIAN — an *injective fixed-length bit encoding*.  Each of the 26 letters is a distinct 5-bit
      codeword (A=00000, B=00001, ..., Z=11001), the classic Bacon cipher on the FULL 26-letter
      alphabet (we use the 26-letter variant, not the 24-letter I/J,U/V-merged one, so the map is a
      clean bijection onto its image [0..25] of the 32 possible 5-bit words).  A message becomes the
      concatenation of 5-bit blocks; decoding reads the bits back five at a time.  This is a
      deterministic *bijection* onto 5-bit strings — the [Sym]-free, length-EXPANDING counterpart of a
      substitution, and the classical steganographic carrier (the bits hide in a typographic feature).

    Cross-confirmed numerically by ciphering/cas/19_homophonic.gp. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** Part 1 — Homophonic substitution as a residue-class one-to-many map

    MODELING CHOICE.  The homophone codes for letter [x] are exactly the naturals congruent to [x]
    mod 26 that lie below [26 * nslots x], i.e. [x, x + 26, x + 52, ...].  A letter's homophone SET is
    the residue class of [x] mod 26 truncated to [nslots x] members; [encode x i] picks the [i]-th of
    them, [x + 26 * i].  Decoding a code is just [c mod 26] — the many-to-one collapse back onto the
    owning letter.  The residue classes are DISJOINT (they are the fibres of [mod 26]), which is what
    makes decoding well defined no matter which homophone was chosen.

    [nslots x] is the number of codes allotted to [x]; larger [nslots] for common letters is exactly
    the frequency-flattening lever (witnessed in the CAS file with a realistic English profile).  The
    right-inverse theorem below does not depend on [nslots] — every code of [x], at any slot [i],
    decodes to [x] — so we keep [nslots] as a parameter of the frequency story, not of correctness. *)

Definition homo_encode (x : Z) (i : Z) : Z := x + m26 * i.

Definition homo_decode (c : Z) : Z := c mod m26.

(** *** The right-inverse: every homophone of [x] decodes to [x].

    For any in-range letter [x] and ANY choice index [i >= 0], the chosen code [x + 26*i] decodes
    back to [x].  This is the homophonic correctness property — a right inverse, holding uniformly
    over the (unbounded) choice of homophone. *)
Theorem homophonic_decode_correct :
  forall x i, letter x -> 0 <= i -> homo_decode (homo_encode x i) = x.
Proof.
  intros x i Hx Hi. unfold homo_decode, homo_encode, m26.
  unfold letter, in_range, m26 in Hx.
  rewrite Z.mul_comm.
  rewrite Z_mod_plus_full.
  apply Z.mod_small. lia.
Qed.

(** *** The choice is genuinely one-to-many: distinct slots give distinct codes.

    Two different homophones of the same letter are different ciphertext symbols — so the encoder
    really does have a choice, and the ciphertext histogram really is spread across several codes per
    letter.  (Contrast a substitution, where every occurrence of a letter is the SAME symbol.) *)
Theorem homophonic_codes_distinct :
  forall x i j, i <> j -> homo_encode x i <> homo_encode x j.
Proof.
  intros x i j Hij. unfold homo_encode, m26. lia.
Qed.

(** *** Distinct letters never share a code (fibres of [mod 26] are disjoint).

    Whatever slots are chosen, a code of letter [x] is never a code of a different in-range letter
    [y] — the residue classes partition the code space.  This is the well-definedness of decoding. *)
Theorem homophonic_letters_disjoint :
  forall x y i j,
    letter x -> letter y -> 0 <= i -> 0 <= j ->
    homo_encode x i = homo_encode y j -> x = y.
Proof.
  intros x y i j Hx Hy Hi Hj Heq.
  assert (Hdx : homo_decode (homo_encode x i) = x) by (apply homophonic_decode_correct; assumption).
  assert (Hdy : homo_decode (homo_encode y j) = y) by (apply homophonic_decode_correct; assumption).
  rewrite <- Hdx, <- Hdy, Heq. reflexivity.
Qed.

(** *** Message-level right inverse: a whole message under any choice VECTOR decodes back.

    Lifting the symbol fact over [map]: encode each letter [msg[k]] at its own chosen slot [choices[k]],
    then decode the whole thing.  We take the choices as a same-length list of non-negative indices. *)

Definition homo_enc_msg (msg choices : list Z) : list Z :=
  map (fun p => homo_encode (fst p) (snd p)) (combine msg choices).

Definition homo_dec_msg (ct : list Z) : list Z := map homo_decode ct.

Theorem homophonic_msg_roundtrip :
  forall msg choices,
    length msg = length choices ->
    text msg ->
    Forall (fun i => 0 <= i) choices ->
    homo_dec_msg (homo_enc_msg msg choices) = msg.
Proof.
  intros msg. induction msg as [| x xs IH]; intros choices Hlen Htext Hch.
  - reflexivity.
  - destruct choices as [| i cs]; [ simpl in Hlen; discriminate |].
    simpl in Hlen. injection Hlen as Hlen.
    inversion Htext as [| ? ? Hx Hxs]; subst.
    inversion Hch as [| ? ? Hi Hcs]; subst.
    unfold homo_dec_msg, homo_enc_msg. simpl.
    rewrite homophonic_decode_correct by assumption.
    f_equal. apply IH; assumption.
Qed.

(** *** Concrete homophone test vectors, pinned by [vm_compute].

    Give E(4) three homophones and A(0) two.  Whichever slot is chosen, decode collapses to the
    letter.  These exact numbers are reproduced in cas/19_homophonic.gp. *)

(* letter E = 4: codes 4, 30, 56 (slots 0,1,2) *)
Theorem homo_E_slot0 : homo_encode 4 0 = 4.   Proof. vm_compute. reflexivity. Qed.
Theorem homo_E_slot1 : homo_encode 4 1 = 30.  Proof. vm_compute. reflexivity. Qed.
Theorem homo_E_slot2 : homo_encode 4 2 = 56.  Proof. vm_compute. reflexivity. Qed.

Theorem homo_E_all_decode :
  map homo_decode [homo_encode 4 0; homo_encode 4 1; homo_encode 4 2] = [4; 4; 4].
Proof. vm_compute. reflexivity. Qed.

(* A message "HELLO" = [7;4;11;11;14] under choice vector [0;2;1;0;1]:
   H(7,0)=7  E(4,2)=56  L(11,1)=37  L(11,0)=11  O(14,1)=40  -> decodes back to HELLO,
   yet the two L's use DIFFERENT codes (37 vs 11) — the histogram is spread. *)
Definition msg_HELLO : list Z := [7; 4; 11; 11; 14].
Definition ch_HELLO  : list Z := [0; 2; 1; 0; 1].

Theorem homo_HELLO_encode :
  homo_enc_msg msg_HELLO ch_HELLO = [7; 56; 37; 11; 40].
Proof. vm_compute. reflexivity. Qed.

Theorem homo_HELLO_roundtrip :
  homo_dec_msg (homo_enc_msg msg_HELLO ch_HELLO) = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** ** Part 2 — Baconian: an injective 5-bit encoding (26-letter variant)

    Encode a letter [x] (0..25) as its 5 bits, MSB first: bit k (k = 4..0) is [(x / 2^k) mod 2].
    A message becomes the flat concatenation of these 5-bit blocks.  Decoding reassembles each block
    of five bits back into a residue.  Because every letter 0..25 is < 32 = 2^5, the 5-bit block is a
    faithful base-2 representation and the encode/decode pair is a bijection on [0..25].  We work with
    an explicit bit-list rather than [Z] blocks so the "fixed-length binary string" nature is literal. *)

(** The 5 bits of [x], most significant first. *)
Definition bacon_bits (x : Z) : list Z :=
  [ (x / 16) mod 2 ; (x / 8) mod 2 ; (x / 4) mod 2 ; (x / 2) mod 2 ; x mod 2 ].

(** Reassemble 5 bits (MSB first) into a residue. *)
Definition bacon_unbits (bs : list Z) : Z :=
  match bs with
  | [b4; b3; b2; b1; b0] => 16*b4 + 8*b3 + 4*b2 + 2*b1 + b0
  | _ => 0
  end.

Definition bacon_encode (msg : list Z) : list Z := flat_map bacon_bits msg.

(** Decode: peel five bits at a time.  [bacon_decode_fuel] recurses on an explicit fuel bound equal
    to the number of remaining letters, so the function is structurally terminating. *)
Fixpoint bacon_decode_fuel (fuel : nat) (bits : list Z) : list Z :=
  match fuel with
  | O => []
  | S f =>
    match bits with
    | b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
        bacon_unbits [b4; b3; b2; b1; b0] :: bacon_decode_fuel f rest
    | _ => []
    end
  end.

Definition bacon_decode (bits : list Z) : list Z :=
  bacon_decode_fuel (length bits) bits.

(** *** Symbol-level bijection: unbits inverts bits on every letter. *)
Lemma bacon_symbol_roundtrip :
  forall x, letter x -> bacon_unbits (bacon_bits x) = x.
Proof.
  intros x Hx. unfold letter, in_range, m26 in Hx.
  unfold bacon_bits, bacon_unbits.
  (* Each letter 0..25 is fixed by its 5-bit base-2 expansion; decide it by computation. *)
  assert (Hcases : x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7
                \/ x = 8 \/ x = 9 \/ x = 10 \/ x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15
                \/ x = 16 \/ x = 17 \/ x = 18 \/ x = 19 \/ x = 20 \/ x = 21 \/ x = 22 \/ x = 23
                \/ x = 24 \/ x = 25) by lia.
  repeat (destruct Hcases as [Hc | Hcases]; [ subst; vm_compute; reflexivity |]).
  subst; vm_compute; reflexivity.
Qed.

(** *** Message-level round-trip: [bacon_decode (bacon_encode msg) = msg].

    The [S (length xs)] fuel is enough to peel every block; the head block reassembles to [x] by the
    symbol lemma and the tail follows by induction. *)
Lemma bacon_decode_fuel_roundtrip :
  forall msg fuel,
    (length msg <= fuel)%nat ->
    text msg ->
    bacon_decode_fuel fuel (bacon_encode msg) = msg.
Proof.
  intros msg. induction msg as [| x xs IH]; intros fuel Hfuel Htext.
  - destruct fuel; reflexivity.
  - destruct fuel as [| f]; [ simpl in Hfuel; lia |].
    inversion Htext as [| ? ? Hx Hxs]; subst.
    unfold bacon_encode. simpl flat_map. fold (bacon_encode xs).
    change (bacon_decode_fuel (S f)
              ((x / 16) mod 2 :: (x / 8) mod 2 :: (x / 4) mod 2 :: (x / 2) mod 2 :: x mod 2
               :: bacon_encode xs))
      with (bacon_unbits [(x / 16) mod 2; (x / 8) mod 2; (x / 4) mod 2; (x / 2) mod 2; x mod 2]
            :: bacon_decode_fuel f (bacon_encode xs)).
    change [(x / 16) mod 2; (x / 8) mod 2; (x / 4) mod 2; (x / 2) mod 2; x mod 2]
      with (bacon_bits x).
    rewrite (bacon_symbol_roundtrip x Hx). f_equal.
    apply IH; [ simpl in Hfuel; lia | exact Hxs ].
Qed.

(** *** The encoding expands length exactly fivefold — the fixed-length property. *)
Theorem baconian_length :
  forall msg, length (bacon_encode msg) = (5 * length msg)%nat.
Proof.
  intros msg. induction msg as [| x xs IH].
  - reflexivity.
  - unfold bacon_encode in *. simpl. rewrite IH. unfold bacon_bits. simpl. lia.
Qed.

Theorem baconian_roundtrip :
  forall msg, text msg -> bacon_decode (bacon_encode msg) = msg.
Proof.
  intros msg Htext. unfold bacon_decode.
  apply bacon_decode_fuel_roundtrip; [ | exact Htext ].
  (* the bit-string has 5 * (length msg) bits, so its length dominates length msg *)
  rewrite baconian_length. lia.
Qed.

(** *** Injectivity of the encoding: distinct in-range messages give distinct bit-strings.

    A clean consequence of the round-trip: [bacon_decode] is a left inverse, so [bacon_encode] cannot
    collapse two messages.  This is the injective / carrier property — every message is a unique
    5-bit-per-letter string. *)
Theorem baconian_injective :
  forall m1 m2, text m1 -> text m2 -> bacon_encode m1 = bacon_encode m2 -> m1 = m2.
Proof.
  intros m1 m2 Ht1 Ht2 Henc.
  rewrite <- (baconian_roundtrip m1 Ht1), <- (baconian_roundtrip m2 Ht2).
  unfold bacon_decode. rewrite Henc. reflexivity.
Qed.

(** *** Concrete Baconian test vector, pinned by [vm_compute].

    B = 1 -> 00001, A = 0 -> 00000, C = 2 -> 00010.  So "BAC" = [1;0;2] encodes to
    00001 00000 00010 and decodes back to [1;0;2]. *)
Definition msg_BAC : list Z := [1; 0; 2].

Theorem bacon_BAC_encode :
  bacon_encode msg_BAC = [0;0;0;0;1; 0;0;0;0;0; 0;0;0;1;0].
Proof. vm_compute. reflexivity. Qed.

Theorem bacon_BAC_roundtrip :
  bacon_decode (bacon_encode msg_BAC) = msg_BAC.
Proof. vm_compute. reflexivity. Qed.

(* Z = 25 -> 11001, the last letter of the 26-letter Bacon alphabet. *)
Theorem bacon_Z_bits : bacon_bits 25 = [1;1;0;0;1].
Proof. vm_compute. reflexivity. Qed.
