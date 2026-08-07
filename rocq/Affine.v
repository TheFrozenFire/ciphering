From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * Affine: the linear (affine) monoalphabetic cipher over Z/26

    The affine cipher enciphers a letter by an invertible *linear* map:

        [affine_enc a b p = (a * p + b) mod 26]

    with the multiplier [a] a *unit* of Z/26 (i.e. [gcd(a,26)=1]).  Decryption applies
    the inverse map [affine_dec ainv b c = (ainv * (c - b)) mod 26], where [ainv] is the
    modular inverse of [a] ([a * ainv congruent 1 (mod 26)]).

    This is a genuinely new structure beyond Vigenere/Caesar (which are additive
    *translations* — [CipherTheory.mshift]).  Affine adds MULTIPLICATION, so correctness
    hinges on [a] being a unit of the ring Z/26, whose unit group (Z/26)^* has the 12
    elements {1,3,5,7,9,11,15,17,19,21,23,25}.  We therefore prove correctness
    PARAMETRICALLY on the inverse hypothesis [(a * ainv) mod 26 = 1] — no gcd machinery —
    and instantiate a concrete unit.  The special case [a=25 (congruent -1), b=25] is Atbash.

    Headline results (each cross-confirmed numerically by ciphering/cas/05_affine.gp):

    - [affine_roundtrip]       — decrypt inverts encrypt at the symbol level, for any
                                 [(a,ainv,b)] with [(a*ainv) mod 26 = 1] and any residue;
    - [affine_roundtrip_msg]   — the same lifted to whole messages (per-symbol map);
    - [affine_nonunit_collides] — a=2 (a NON-unit) maps [p] and [p+13] to the same
                                  ciphertext, so a non-unit multiplier is NOT injective —
                                  the concrete "must be a unit" witness;
    - [affine_test_vector]     — HELLO -> RCLLA under (a=5, b=8), by computation;
    - [atbash_*]               — Atbash as the [a=25, b=25] instance, self-inverse. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

(** A letter is well-formed when it is a residue mod 26. *)
Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** The affine symbol maps *)

(** Encrypt a symbol: the invertible linear map [x |-> (a*x + b) mod 26]. *)
Definition affine_enc (a b x : Z) : Z := (a * x + b) mod m26.

(** Decrypt a symbol: the inverse linear map [c |-> (ainv*(c - b)) mod 26]. *)
Definition affine_dec (ainv b c : Z) : Z := (ainv * (c - b)) mod m26.

(** Encryption always lands in range. *)
Lemma affine_enc_in_range : forall a b x, in_range m26 (affine_enc a b x).
Proof. intros a b x. unfold in_range, affine_enc. apply Z.mod_pos_bound. unfold m26. lia. Qed.

(** ** Correctness: decryption inverts encryption (symbol level)

    Parametric in [(a, ainv, b)] on the single hypothesis that [ainv] is a modular inverse
    of [a] mod 26.  No gcd reasoning: the unit condition enters *exactly* as [a*ainv ≡ 1].
    This is the affine analogue of [CipherTheory.mshift_correct] (which needs no inverse
    because additive shifts are always invertible; multiplicative ones are not). *)

Theorem affine_roundtrip :
  forall a ainv b p,
    (a * ainv) mod m26 = 1 ->
    in_range m26 p ->
    affine_dec ainv b (affine_enc a b p) = p.
Proof.
  intros a ainv b p Hinv Hp. unfold affine_dec, affine_enc.
  (* Goal: [(ainv * ((a*p+b) mod 26 - b)) mod 26 = p].  Rewrite the inner
     [(a*p+b) mod 26] under the whole expression's mod so we may cancel [+ b - b]:
     [(ainv * (X - b)) mod 26], with [X mod 26] under an outer mod, equals
     [(ainv * (a*p+b - b)) mod 26].  Then reduce [ainv*(a*p)] to [(a*ainv)*p] and apply
     the inverse hypothesis [(a*ainv) mod 26 = 1]. *)
  rewrite Zmult_mod, (Zminus_mod ((a * p + b) mod m26) b), Zmod_mod.
  rewrite <- Zminus_mod, <- Zmult_mod.
  replace (ainv * (a * p + b - b)) with ((a * ainv) * p) by ring.
  rewrite Zmult_mod, Hinv, Z.mul_1_l, Zmod_mod.
  apply Z.mod_small. exact Hp.
Qed.

(** ** Correctness lifted to whole messages via the per-symbol map *)

Definition affine_enc_msg (a b : Z) (m : list Z) : list Z := List.map (affine_enc a b) m.
Definition affine_dec_msg (ainv b : Z) (c : list Z) : list Z := List.map (affine_dec ainv b) c.

Theorem affine_roundtrip_msg :
  forall a ainv b m,
    (a * ainv) mod m26 = 1 ->
    text m ->
    affine_dec_msg ainv b (affine_enc_msg a b m) = m.
Proof.
  intros a ainv b m Hinv Htext. unfold affine_dec_msg, affine_enc_msg.
  rewrite List.map_map.
  rewrite <- (List.map_id m) at 2.
  apply List.map_ext_in.
  intros x Hx.
  apply affine_roundtrip; [ exact Hinv | ].
  unfold text in Htext. rewrite List.Forall_forall in Htext. apply Htext. exact Hx.
Qed.

(** Injectivity in the plaintext for a unit multiplier — the concrete reason decryption is
    well defined.  Follows from [affine_roundtrip] exactly as in [cipher_enc_injective]. *)
Theorem affine_enc_injective :
  forall a ainv b p1 p2,
    (a * ainv) mod m26 = 1 ->
    in_range m26 p1 -> in_range m26 p2 ->
    affine_enc a b p1 = affine_enc a b p2 -> p1 = p2.
Proof.
  intros a ainv b p1 p2 Hinv H1 H2 Heq.
  rewrite <- (affine_roundtrip a ainv b p1 Hinv H1).
  rewrite <- (affine_roundtrip a ainv b p2 Hinv H2).
  rewrite Heq. reflexivity.
Qed.

(** ** Why the multiplier MUST be a unit: a non-unit collides (is not injective)

    [a=2] is not a unit of Z/26 ([gcd(2,26)=2 != 1]).  It has no modular inverse, and
    concretely it maps the two DISTINCT residues [p] and [p+13] to the same ciphertext,
    because [2*13 = 26 ≡ 0].  So [affine_enc 2 b] cannot be inverted — the roundtrip
    hypothesis [(2*ainv) mod 26 = 1] is unsatisfiable, and here is the witness that its
    conclusion (injectivity) genuinely fails. *)

Theorem affine_nonunit_collides :
  forall b p, affine_enc 2 b p = affine_enc 2 b ((p + 13) mod m26).
Proof.
  intros b p. unfold affine_enc.
  (* 2 * ((p+13) mod 26) ≡ 2*(p+13) = 2*p + 26 ≡ 2*p  (mod 26). *)
  rewrite (Zplus_mod (2 * ((p + 13) mod m26)) b).
  rewrite Zmult_mod_idemp_r.
  replace (2 * (p + 13)) with (2 * p + 1 * m26) by (unfold m26; ring).
  rewrite Z_mod_plus_full.
  rewrite <- Zplus_mod. reflexivity.
Qed.

(** And the two colliding plaintexts are genuinely distinct residues (p=0, p+13=13). *)
Theorem affine_nonunit_collision_distinct :
  0 <> (0 + 13) mod m26 /\ in_range m26 0 /\ in_range m26 ((0 + 13) mod m26).
Proof.
  unfold in_range, m26. repeat split; vm_compute; try discriminate; lia.
Qed.

(** ** Concrete test vector: HELLO -> RCLLA under (a = 5, b = 8), and its roundtrip

    [a = 5] is a unit of Z/26; its inverse is [ainv = 21] ([5*21 = 105 = 4*26 + 1]).
    Computed independently and cross-confirmed in cas/05_affine.gp. *)

(* HELLO *)
Definition msg_HELLO : list Z := [7; 4; 11; 11; 14].
(* RCLLA *)
Definition ct_RCLLA : list Z := [17; 2; 11; 11; 0].

Theorem affine_test_vector : affine_enc_msg 5 8 msg_HELLO = ct_RCLLA.
Proof. vm_compute. reflexivity. Qed.

Theorem affine_test_vector_roundtrip : affine_dec_msg 21 8 ct_RCLLA = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** The inverse fact underpinning the test vector, by computation. *)
Theorem affine_5_unit : (5 * 21) mod m26 = 1.
Proof. vm_compute. reflexivity. Qed.

(** ** Atbash: the special case a = 25 (= -1 mod 26), b = 25 *)

(** Atbash reverses the alphabet: A<->Z, B<->Y, ...  It is the affine map with [a=25],
    [b=25], and it is its OWN inverse ([25 * 25 = 625 = 24*26 + 1], so [ainv = 25]). *)
Definition atbash_enc (x : Z) : Z := affine_enc 25 25 x.

Theorem atbash_25_unit : (25 * 25) mod m26 = 1.
Proof. vm_compute. reflexivity. Qed.

(** Atbash-encrypt coincides with affine-DECRYPT under [ainv = 25, b = 25]: the encrypt
    map [(25*x + 25) mod 26] equals the decrypt map [(25*(x - 25)) mod 26] because their
    difference [25*25 + 25*25 = 650 = 25*26] vanishes mod 26.  Hence Atbash is its own
    inverse, and involutivity is just [affine_roundtrip] with [a = ainv = 25]. *)
Lemma atbash_enc_is_affine_dec :
  forall x, atbash_enc x = affine_dec 25 25 x.
Proof.
  intro x. unfold atbash_enc, affine_enc, affine_dec.
  (* [25*(x-25)] and [25*x + 25] differ by [25*25 + 25*25 = 650 = 25*26], a multiple of 26. *)
  replace (25 * (x - 25)) with (25 * x + 25 + (-25) * m26) by (unfold m26; ring).
  rewrite Z_mod_plus_full. reflexivity.
Qed.

(** Atbash is an involution on residues: applying it twice is the identity. *)
Theorem atbash_involutive :
  forall p, in_range m26 p -> atbash_enc (atbash_enc p) = p.
Proof.
  intros p Hp. rewrite (atbash_enc_is_affine_dec (atbash_enc p)).
  unfold atbash_enc.
  apply affine_roundtrip; [ exact atbash_25_unit | exact Hp ].
Qed.

(** Concrete Atbash: A(0)->Z(25), B(1)->Y(24), Z(25)->A(0). *)
Theorem atbash_test_vector :
  List.map atbash_enc [0; 1; 25] = [25; 24; 0].
Proof. vm_compute. reflexivity. Qed.
