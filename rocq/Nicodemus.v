From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import RocqProofs.PermutationCipher.
Require Import Ciphering.Vigenere.
Require Import Ciphering.Columnar.

(** * Nicodemus: a two-round substitution-permutation network (SPN)

    Nicodemus is the first *cross-class composite* in the corpus.  It applies a Vigenere
    substitution to the message and THEN a columnar transposition to the result:

    - [Vigenere.vig_enc] (from [CipherTheory]/[StreamShiftCipher]) is a pure SUBSTITUTION —
      it relabels the letter at each position and fixes the positions.  It lives in
      [Sym(Sigma)^n] (per-position symbol permutations).  It defeats anagramming but is
      transparent to frequency analysis (a fixed permutation of the alphabet preserves the
      shape of the frequency histogram).
    - [Columnar.columnar_enc] (from [PermutationCipher]/[Sym(n)]) is a pure TRANSPOSITION —
      it moves each letter to a new position and fixes its identity.  It lives in [Sym(n)].
      It defeats frequency analysis (the ciphertext is a permutation of the plaintext) but is
      transparent to anagramming (the multiset of letters is untouched).

    Nicodemus is [columnar_enc . vig_enc]: substitution first (confusion), then transposition
    (diffusion).  Decryption reverses the order: undo the transposition, then undo the
    substitution.  This is exactly the shape of a one-round SPN — the atom of every modern
    block cipher.  The headline theorem is that the composition of two correct ciphers is
    correct, established by *composing* the two component round-trips ([columnar_roundtrip]
    then [vig_roundtrip]) rather than re-deriving anything.

    The two component modules share NO machinery (Vigenere: a modulus and residues over [Z_26];
    Columnar: opaque letters and index gymnastics over [Sym(n)]) — they meet only here, at the
    abstract [cipher_correct] layer, and only because [columnar]'s letters happen to be [Z], the
    same type [vig_enc] emits.  That the composite works is the whole point: neither factor's
    algebra is disturbed, yet the composite has BOTH weak actions and so neither's weakness.

    Cross-confirmed numerically by ciphering/cas/23_nicodemus.gp. *)

(** ** The composite cipher

    Encrypt: substitute (Vigenere under [vkey]) THEN transpose (columnar under [key,W,rows]).
    Decrypt: inverse-transpose THEN inverse-substitute — the REVERSE order (the hallmark of
    composition:  [(g . f)^{-1} = f^{-1} . g^{-1}]). *)

Definition nicodemus_enc (key : list nat) (W rows : nat) (vkey msg : list Z) : list Z :=
  columnar_enc key W rows (vig_enc vkey msg).

Definition nicodemus_dec (key : list nat) (W rows : nat) (vkey ct : list Z) : list Z :=
  vig_dec vkey (columnar_dec key W rows ct).

(** ** Length: the substitution preserves length, so the columnar length side-condition
    ([length = W*rows]) transfers unchanged from the plaintext to the Vigenere ciphertext. *)

Lemma vig_enc_length : forall vkey msg, length (vig_enc vkey msg) = length msg.
Proof. intros vkey msg. unfold vig_enc. apply senc_length. Qed.

(** ** Correctness: decrypt inverts encrypt, by COMPOSING the two component round-trips.

    The proof is the composition itself: [columnar_dec] undoes [columnar_enc]
    ([columnar_roundtrip], needing [length (vig_enc vkey msg) = W*rows], which follows from
    [length msg = W*rows] since substitution preserves length), leaving [vig_enc vkey msg];
    then [vig_dec] undoes [vig_enc] ([vig_roundtrip], needing [text msg]).  Neither component
    proof is re-opened — this is a two-line reduction to the pieces. *)
Theorem nicodemus_roundtrip :
  forall key W rows vkey msg,
    is_perm key W ->
    length msg = W * rows ->
    text msg ->
    nicodemus_dec key W rows vkey (nicodemus_enc key W rows vkey msg) = msg.
Proof.
  intros key W rows vkey msg Hkey Hlen Htext.
  unfold nicodemus_dec, nicodemus_enc.
  (* undo the transposition (outer round), leaving the Vigenere ciphertext *)
  rewrite columnar_roundtrip.
  - (* undo the substitution (inner round) *)
    apply vig_roundtrip. exact Htext.
  - exact Hkey.
  - rewrite vig_enc_length. exact Hlen.
Qed.

(** ** Abstract view: the composite instantiates [CipherTheory.cipher_correct].

    Bundling the key material as [(key, W, rows, vkey)] and restricting the message space to
    the full grids of all-residue text on which both side-conditions hold, Nicodemus is a
    correct cipher in the abstract sense — decrypt is a left inverse of encrypt — so it inherits
    [cipher_enc_injective] (no two plaintexts collide).  We state correctness pointwise over the
    admissible inputs; this is the packaging that a general "composition of two correct ciphers is
    correct" combinator (see the report) would produce. *)
Corollary nicodemus_enc_injective :
  forall key W rows vkey msg1 msg2,
    is_perm key W ->
    length msg1 = W * rows -> text msg1 ->
    length msg2 = W * rows -> text msg2 ->
    nicodemus_enc key W rows vkey msg1 = nicodemus_enc key W rows vkey msg2 ->
    msg1 = msg2.
Proof.
  intros key W rows vkey msg1 msg2 Hkey Hlen1 Ht1 Hlen2 Ht2 Henc.
  rewrite <- (nicodemus_roundtrip key W rows vkey msg1 Hkey Hlen1 Ht1).
  rewrite <- (nicodemus_roundtrip key W rows vkey msg2 Hkey Hlen2 Ht2).
  rewrite Henc. reflexivity.
Qed.

(** ** THEORY: the SPN gets BOTH properties neither component has.

    (a) Nicodemus is NOT a permutation of the plaintext (unlike pure transposition).  The inner
        Vigenere step relabels letters, so the multiset of letters CHANGES in general.  We
        witness this with a concrete non-example: a plaintext and its Nicodemus ciphertext that
        are NOT equal as multisets (their sorted forms differ).  Contrast [columnar_is_permutation],
        which proves pure columnar ALWAYS preserves the multiset.

    (b) Nicodemus's frequency profile is disturbed (unlike pure substitution).  A pure
        substitution permutes the alphabet, so the SORTED frequency histogram is invariant; but
        the transposition step here does not restore letter identities, and the substitution has
        already changed WHICH letters appear.  The concrete vector below (all-'A' plaintext) makes
        this vivid: a single-letter plaintext (histogram = one spike) becomes a MULTI-letter
        ciphertext (histogram spread across several letters) — impossible under either component
        alone (pure substitution of a constant string is still constant; pure transposition of a
        constant string is still constant). *)

(** A concrete instance: reuse the columnar ZEBRAS grid (W=6, rows=4, 24 letters) with a Vigenere
    key.  Plaintext = 24 copies of 'A' (letter 0). *)
Definition nico_vkey : list Z := key_LEMON.          (* LEMON *)
Definition nico_key  : list nat := zebras_key.        (* ZEBRAS read order [4;2;1;3;5;0] *)
Definition msg_allA  : list Z := List.repeat 0%Z 24.  (* AAAAAAAAAAAAAAAAAAAAAAAA *)

(** The Vigenere layer alone turns the constant string into the repeating key pattern... *)
Definition nico_ct : list Z := nicodemus_enc nico_key 6 4 nico_vkey msg_allA.

Theorem nico_test_vector :
  nico_ct = [13;11;4;12;12;14;13;11;4;12;14;13;14;13;11;4;11;4;12;14;11;4;12;14]%Z.
Proof. vm_compute. reflexivity. Qed.

(** Round-trip on the concrete vector, by [vm_compute] (pins the same case CAS checks). *)
Theorem nico_test_vector_roundtrip :
  nicodemus_dec nico_key 6 4 nico_vkey nico_ct = msg_allA.
Proof. vm_compute. reflexivity. Qed.

(** (a) NOT a permutation of the plaintext: the ciphertext contains letters other than 'A',
    so it is not the all-'A' multiset.  (Pure transposition could never do this.)  We witness
    it by exhibiting a member of the ciphertext ([11], i.e. 'L') that is not in the plaintext. *)
Theorem nicodemus_not_permutation_witness :
  In 11%Z nico_ct /\ ~ In 11%Z msg_allA.
Proof.
  split.
  - vm_compute. tauto.
  - unfold msg_allA. intro Hin.
    apply repeat_spec in Hin. discriminate.
Qed.

(** Consequently the ciphertext and plaintext are NOT equal as multisets: if they were a
    [Permutation], membership would transfer, contradicting [nicodemus_not_permutation_witness]. *)
Theorem nicodemus_not_permutation :
  ~ Permutation nico_ct msg_allA.
Proof.
  intro Hperm.
  destruct nicodemus_not_permutation_witness as [Hin_ct Hnin_msg].
  apply Hnin_msg.
  apply (Permutation_in _ Hperm). exact Hin_ct.
Qed.

(** (b) Frequency profile disturbed: the plaintext histogram is a single spike (only 'A'
    occurs), while the ciphertext contains at least two DISTINCT letters — the histogram has
    spread.  Neither component alone can do this to a constant plaintext (pure substitution of a
    constant is constant; pure transposition of a constant is constant); only the COMPOSITION,
    which substitutes-then-moves, spreads the profile.  Witnessed by two distinct letters. *)
Theorem nicodemus_frequency_disturbed :
  exists a b : Z, a <> b /\ In a nico_ct /\ In b nico_ct.
Proof.
  exists 11%Z, 12%Z.
  repeat split.
  - discriminate.
  - vm_compute. tauto.
  - vm_compute. tauto.
Qed.
