From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.ModularArithmetic.

Open Scope Z_scope.

(** * Hill: the polygraphic LINEAR (matrix) cipher over Z/26 — the 2x2 case

    Hill is the MATRIX generalization of Affine.  Where Affine enciphers ONE letter by an
    invertible scalar map [p |-> (a*p + b) mod 26] with the multiplier [a] a *unit* of Z/26,
    Hill enciphers a BLOCK of [n] letters as a vector over Z/26 by an invertible matrix
    [A in GL(n, Z/26)]:

        c = A . p   (mod 26)          decrypt   p = A^{-1} . c   (mod 26)

    where [A^{-1}] is the inverse mod 26, which exists iff [det(A)] is a *unit* of Z/26
    (i.e. [gcd(det(A), 26) = 1]).  This is exactly the scalar unit condition of Affine lifted
    to the determinant: the scalar [a] becomes the matrix [A], and "[a] is a unit" becomes
    "[A] is invertible mod 26", i.e. "[det(A)] is a unit".

    We do the **2x2 case concretely** for a clean, total result.  Following the Affine model,
    we PARAMETERIZE on the inverse matrix (rather than reasoning about determinants/gcd): we take
    2x2 integer matrices [A] and [Ainv] with the single hypothesis that [Ainv . A ≡ I (mod 26)]
    ENTRYWISE, and prove the roundtrip [hill_dec Ainv (hill_enc A p) = p] for an in-range block.

    A block is a pair of residues; a matrix is four integers [a b c d] (row-major).  The core
    step reuses the same left-cancellation idea as [ModularArithmetic.mod_mul_inv_cancel] — here
    per output coordinate — but the ENTRYWISE inverse hypothesis lets us cancel with the ring
    identity directly (a matrix left-inverse cancels a matrix, no scalar-inverse detour).

    Headline results (each cross-confirmed numerically by ciphering/cas/10_hill.gp):

    - [hill_roundtrip]           — decrypt inverts encrypt at the block level, for any 2x2
                                   [A, Ainv] with [Ainv . A ≡ I (mod 26)] entrywise and any
                                   in-range plaintext block;
    - [hill_enc_injective]       — the encryption of an in-range block is injective;
    - [hill_key_invertible]      — the textbook key [[3,3],[2,5]] (det 9, a unit mod 26) has
                                   the entrywise mod-26 inverse [[15,17],[20,9]];
    - [hill_singular_collides]   — a SINGULAR key [[2,4],[6,8]] (det = -8, EVEN, shares factor
                                   2 with 26) maps two DISTINCT blocks to the same ciphertext —
                                   the concrete "det must be a unit" witness, mirroring Affine's
                                   [affine_nonunit_collides];
    - [hill_test_vector]         — block (H,I)=(7,8) -> (T,C)=(19,2) under [[3,3],[2,5]]. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

(** A 2-letter plaintext block is a pair of residues mod 26. *)
Definition block := (Z * Z)%type.

(** A block is well-formed when both coordinates are residues mod 26. *)
Definition in_block (p : block) : Prop :=
  in_range m26 (fst p) /\ in_range m26 (snd p).

(** ** The Hill 2x2 symbol maps

    A 2x2 key is given by its four entries [a b / c d] (row-major).  The linear map applied to
    a block [(x, y)] and reduced mod 26 componentwise. *)

(** Encrypt a block: [(x,y) |-> ((a*x + b*y) mod 26, (c*x + d*y) mod 26)]. *)
Definition hill_enc (a b c d : Z) (p : block) : block :=
  ((a * fst p + b * snd p) mod m26, (c * fst p + d * snd p) mod m26).

(** Decrypt a block: apply the inverse key [e f / g h] the same way. *)
Definition hill_dec (e f g h : Z) (q : block) : block :=
  ((e * fst q + f * snd q) mod m26, (g * fst q + h * snd q) mod m26).

(** Encryption always lands in range (both coordinates are residues). *)
Lemma hill_enc_in_range : forall a b c d p, in_block (hill_enc a b c d p).
Proof.
  intros a b c d p. unfold in_block, in_range, hill_enc; simpl.
  split; apply Z.mod_pos_bound; unfold m26; lia.
Qed.

(** ** Correctness: decryption inverts encryption (block level)

    Parametric on the entrywise hypothesis that [Ainv . A ≡ I (mod 26)]: writing
    [A = [a b / c d]] and [Ainv = [e f / g h]], the product [Ainv . A] has entries
    [e*a+f*c, e*b+f*d / g*a+h*c, g*b+h*d], and the four congruences say this is the identity
    mod 26.  Each output coordinate of [hill_dec .. (hill_enc .. p)] expands to a linear form in
    those very entries, so the four hypotheses collapse it to [(x, y)].

    This is the matrix analogue of [affine_roundtrip]: the scalar cancellation
    [(a * ainv) mod 26 = 1] there is replaced by the four entrywise identities of the matrix
    product here — the SAME "a left inverse undoes the map" idea, one dimension up. *)

Theorem hill_roundtrip :
  forall a b c d e f g h p,
    (* Ainv . A ≡ I (mod 26), entrywise: *)
    (e * a + f * c) mod m26 = 1 ->
    (e * b + f * d) mod m26 = 0 ->
    (g * a + h * c) mod m26 = 0 ->
    (g * b + h * d) mod m26 = 1 ->
    in_block p ->
    hill_dec e f g h (hill_enc a b c d p) = p.
Proof.
  intros a b c d e f g h [x y] Haa Hab Hba Hbb [Hx Hy].
  unfold hill_dec, hill_enc; simpl in *.
  (* Reduce each coordinate: pull the inner mods out, regroup as (Ainv.A) applied to (x,y). *)
  f_equal.
  - (* first coordinate:  (e*((a*x+b*y) mod26) + f*((c*x+d*y) mod26)) mod26 = x *)
    rewrite Zplus_mod, Zmult_mod_idemp_r, (Zmult_mod f), Zmod_mod, <- Zmult_mod, <- Zplus_mod.
    replace (e * (a * x + b * y) + f * (c * x + d * y))
      with ((e * a + f * c) * x + (e * b + f * d) * y) by ring.
    (* substitute the two congruences via the (._ mod26 = k) hypotheses *)
    rewrite Zplus_mod, (Zmult_mod (e * a + f * c)), (Zmult_mod (e * b + f * d)).
    rewrite Haa, Hab. rewrite Z.mul_1_l, Z.mul_0_l, Z.mod_0_l by (unfold m26; lia).
    rewrite Z.add_0_r, !Zmod_mod.
    apply Z.mod_small. unfold in_range in Hx. exact Hx.
  - (* second coordinate:  (g*((a*x+b*y) mod26) + h*((c*x+d*y) mod26)) mod26 = y *)
    rewrite Zplus_mod, Zmult_mod_idemp_r, (Zmult_mod h), Zmod_mod, <- Zmult_mod, <- Zplus_mod.
    replace (g * (a * x + b * y) + h * (c * x + d * y))
      with ((g * a + h * c) * x + (g * b + h * d) * y) by ring.
    rewrite Zplus_mod, (Zmult_mod (g * a + h * c)), (Zmult_mod (g * b + h * d)).
    rewrite Hba, Hbb. rewrite Z.mul_0_l, Z.mul_1_l, Z.mod_0_l by (unfold m26; lia).
    rewrite Z.add_0_l, !Zmod_mod.
    apply Z.mod_small. unfold in_range in Hy. exact Hy.
Qed.

(** Injectivity of encryption for an invertible key — decryption is well defined.
    Follows from [hill_roundtrip] exactly as [affine_enc_injective] follows from its roundtrip. *)
Theorem hill_enc_injective :
  forall a b c d e f g h p1 p2,
    (e * a + f * c) mod m26 = 1 ->
    (e * b + f * d) mod m26 = 0 ->
    (g * a + h * c) mod m26 = 0 ->
    (g * b + h * d) mod m26 = 1 ->
    in_block p1 -> in_block p2 ->
    hill_enc a b c d p1 = hill_enc a b c d p2 -> p1 = p2.
Proof.
  intros a b c d e f g h p1 p2 Haa Hab Hba Hbb H1 H2 Heq.
  rewrite <- (hill_roundtrip a b c d e f g h p1 Haa Hab Hba Hbb H1).
  rewrite <- (hill_roundtrip a b c d e f g h p2 Haa Hab Hba Hbb H2).
  rewrite Heq. reflexivity.
Qed.

(** ** The invertibility obligation: a concrete invertible key with its mod-26 inverse

    The standard textbook key [A = [3 3 / 2 5]] has [det A = 3*5 - 3*2 = 9], and
    [gcd(9, 26) = 1], so [A] is a unit of [GL(2, Z/26)].  Since [9^{-1} = 3 (mod 26)]
    ([9*3 = 27 = 26 + 1]), the classical adjugate formula [A^{-1} = det^{-1} * adj(A)] gives

        A^{-1} = 3 * [ 5  -3 / -2  3 ] = [ 15  -9 / -6  9 ] ≡ [ 15  17 / 20  9 ]  (mod 26).

    We verify the four entrywise product identities [Ainv . A ≡ I (mod 26)] by computation. *)

Theorem hill_key_invertible :
  (15 * 3 + 17 * 2) mod m26 = 1 /\
  (15 * 3 + 17 * 5) mod m26 = 0 /\
  (20 * 3 +  9 * 2) mod m26 = 0 /\
  (20 * 3 +  9 * 5) mod m26 = 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The determinant of the textbook key is a unit of Z/26 (its inverse is 3). *)
Theorem hill_det_unit : (9 * 3) mod m26 = 1.
Proof. vm_compute. reflexivity. Qed.

(** ** Why the determinant MUST be a unit: a SINGULAR key collides (is not injective)

    Take [A = [2 4 / 6 8]].  Its determinant is [2*8 - 4*6 = 16 - 24 = -8], which is EVEN and so
    shares the factor 2 with 26 — [gcd(det, 26) = 2 != 1].  [A] is therefore NOT invertible mod 26,
    and concretely it collapses the two DISTINCT blocks [(0,0)] and [(13,0)] to the same ciphertext:
    every entry of [A * (13,0)] is [13 * (even)], a multiple of 26.  So [hill_enc 2 4 6 8] cannot be
    inverted — the roundtrip hypotheses are unsatisfiable, and here is the witness that its
    conclusion (injectivity) genuinely fails.  This mirrors [affine_nonunit_collides]. *)

Theorem hill_singular_collides :
  hill_enc 2 4 6 8 (0, 0) = hill_enc 2 4 6 8 (13, 0).
Proof. vm_compute. reflexivity. Qed.

(** And the two colliding blocks are genuinely distinct in-range blocks. *)
Theorem hill_singular_collision_distinct :
  (0, 0) <> (13, 0) /\ in_block (0, 0) /\ in_block (13, 0).
Proof.
  repeat split; try (intro Hc; discriminate Hc);
    unfold in_block, in_range, m26; simpl; lia.
Qed.

(** ** Concrete test vector: block (H, I) = (7, 8) under the textbook key [[3,3],[2,5]]

      c1 = (3*7 + 3*8) mod 26 = 45 mod 26 = 19  (letter T)
      c2 = (2*7 + 5*8) mod 26 = 54 mod 26 = 2   (letter C), pinned exactly below by computation.

    Computed independently and cross-confirmed in cas/10_hill.gp. *)

(* We pin the exact computed ciphertext of the block (7, 8) rather than trust hand-arithmetic. *)
Theorem hill_test_vector : hill_enc 3 3 2 5 (7, 8) = (19, 2).
Proof. vm_compute. reflexivity. Qed.

(** Its roundtrip through the inverse key recovers the plaintext block. *)
Theorem hill_test_vector_roundtrip : hill_dec 15 17 20 9 (19, 2) = (7, 8).
Proof. vm_compute. reflexivity. Qed.
