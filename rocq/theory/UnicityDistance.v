From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import QArith Qminmax.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * UnicityDistance: Shannon's unicity distance U = H(K)/D for each Rimekey variant.

    The known-plaintext ruler ([KnownPlaintext.v]) measures how many CRIBS (plaintext-ciphertext
    pairs) recover the key.  Unicity distance measures the dual: how many CIPHERTEXT symbols an
    unbounded adversary needs before the key is (information-theoretically) unique — before all but
    one candidate key is ruled out by the plaintext's redundancy.  Shannon's formula:

        U = H(K) / D

    where [H(K)] is the key entropy (bits) and [D] is the plaintext redundancy per symbol (bits of
    redundancy each ciphertext symbol removes from the key uncertainty).  Below [U] symbols the key
    is ambiguous (spurious keys survive); above it, essentially unique.

    ** What is PROVEN vs what is a MODELING INPUT (honest closure, CLAUDE.md #5)

    - [H(K)] is grounded in the PROVEN keyspaces of this corpus:
        * primer 26^2 = 676  -> H = log2(676),  bracketed [9 <= H < 10] bits (proven).
        * affine keyed alphabet, group order 26*13 = 338 -> [8 <= H < 9] bits (proven).
        * full keyed alphabet, 26! keys -> [88 <= H < 89] bits, from the PROVEN factorial
          inequality [2^88 <= 26! < 2^89] ([fact26_bounds] below, closed by [vm_compute]).
      We never take a real logarithm in Rocq; we bracket [H] by integer powers of two we prove.

    - [D], the plaintext redundancy, is a STATED MODELING INPUT, NOT proven.  It is an empirical
      property of the message SOURCE (English text, a Baudot stream, ...), not of the cipher, so no
      cipher theorem can pin it.  We carry it as an explicit rational parameter [D_bits] and label
      every unicity number with the [D] it assumed.  The canonical value used for the concrete
      numbers is English redundancy D ~ 3.2 bits/letter (Shannon 1951, on the 26-letter alphabet:
      absolute entropy log2 26 ~ 4.7, true entropy ~ 1.5, redundancy ~ 3.2) — an ASSUMPTION we flag,
      not a Rocq result.

    So each concrete unicity number is "[U] symbols, ASSUMING source redundancy [D] bits/symbol";
    the [H(K)] half is proven, the [D] half and hence [U] itself are model-conditional.  Cross-
    confirmed numerically in [cas/46_kp_unicity.gp] (same H brackets, same D, same U). *)

(** ** 1. Key entropy H(K): proven integer brackets from the corpus keyspaces *)

(** The load-bearing PROVEN fact behind the [26!] entropy: [26!] sits strictly between [2^88] and
    [2^89], so [log2(26!)] is in [[88, 89)].  Closed by computation — the honest replacement for a
    real-valued logarithm. *)
Definition fact26 : Z := 403291461126605635584000000.

(** [26!] computed as a product, pinned to the literal (the value CAS also prints). *)
Theorem fact26_is_factorial :
  fact26 = 1*2*3*4*5*6*7*8*9*10*11*12*13*14*15*16*17*18*19*20*21*22*23*24*25*26.
Proof. unfold fact26. vm_compute. reflexivity. Qed.

(** THE ENTROPY BRACKET: [2^88 <= 26! < 2^89], hence [88 <= log2(26!) < 89] bits. *)
Theorem fact26_bounds : 2^88 <= fact26 < 2^89.
Proof. unfold fact26. split; [ vm_compute; discriminate | vm_compute; reflexivity ]. Qed.

(** The other two keyspaces bracket cleanly too. *)
Theorem primer_keyspace_bounds : 2^9 <= 676 < 2^10.
Proof. split; [ vm_compute; discriminate | vm_compute; reflexivity ]. Qed.

Theorem affine_keyspace_bounds : 2^8 <= 338 < 2^9.
Proof. split; [ vm_compute; discriminate | vm_compute; reflexivity ]. Qed.

(** We record the entropy of each variant as a proven INTEGER bracket [lo <= H < hi] (bits).  The
    unicity computation uses the LOWER bracket for a conservative (small) unicity estimate and the
    upper for the generous one — an honest interval, never a single fabricated real. *)
Record HBits : Type := mkHBits { h_lo : Z; h_hi : Z }.

Definition H_primer   : HBits := mkHBits 9 10.   (* 26^2 = 676 primer keyspace *)
Definition H_affine   : HBits := mkHBits 8 9.    (* affine keyed alphabet, order 338 *)
Definition H_keyed    : HBits := mkHBits 88 89.  (* full keyed alphabet, 26! *)

(** ** 2. Redundancy D: the explicit MODELING INPUT (rational bits/symbol, NOT proven) *)

Local Open Scope Q_scope.

(** The redundancy per plaintext symbol, in bits.  This is a property of the message SOURCE, given
    as a parameter — the honest flag that it is assumed, not derived.  The canonical English value
    (Shannon) is [D = 16/5 = 3.2] bits/letter on the 26-letter alphabet. *)
Definition D_english : Q := 16 # 5.   (* 3.2 bits/symbol — MODELING INPUT, not a theorem *)

(** ** 3. Unicity distance U = H(K)/D (a rational, computed from the proven H bracket + assumed D) *)

(** Unicity distance interval: [U_lo = h_lo / D], [U_hi = h_hi / D].  Since [D > 0] both are
    well-defined rationals; the true unicity distance lies in [[U_lo, U_hi]] (the H bracket is
    proven; the interval is conditional on the assumed [D]). *)
Definition U_lo (h : HBits) (D : Q) : Q := (inject_Z (h_lo h)) / D.
Definition U_hi (h : HBits) (D : Q) : Q := (inject_Z (h_hi h)) / D.

(** For [D > 0] the interval is non-empty and ordered, since [h_lo <= h_hi]. *)
Theorem U_interval_ordered :
  forall h D, 0 < D -> (h_lo h <= h_hi h)%Z -> U_lo h D <= U_hi h D.
Proof.
  intros h D HD Hle. unfold U_lo, U_hi.
  apply Qmult_le_r; [ apply Qinv_lt_0_compat; exact HD | ].
  rewrite <- Zle_Qle. exact Hle.
Qed.

(** Monotonicity in the key entropy: a bigger keyspace (larger H bracket) yields a strictly larger
    unicity distance for the same source — more key to pin down needs more ciphertext.  This is the
    unicity-distance analogue of the atlas keyspace ordering. *)
Theorem U_lo_monotone :
  forall h1 h2 D, 0 < D -> (h_lo h1 < h_lo h2)%Z -> U_lo h1 D < U_lo h2 D.
Proof.
  intros h1 h2 D HD Hlt. unfold U_lo.
  apply Qmult_lt_r; [ apply Qinv_lt_0_compat; exact HD | ].
  rewrite <- Zlt_Qlt. exact Hlt.
Qed.

(** ** 4. Concrete unicity numbers (bits proven; D = 3.2 assumed) *)

(** With [D = 3.2] bits/symbol (English), the unicity intervals in ciphertext SYMBOLS:

      primer 26^2  : U in [9/3.2, 10/3.2]  = [2.81, 3.13]  ~ 3 symbols
      affine alpha : U in [8/3.2,  9/3.2]  = [2.5,  2.81]  ~ 3 symbols
      full 26!     : U in [88/3.2, 89/3.2] = [27.5, 27.8]  ~ 28 symbols

    (The primer and affine numbers are tiny — a few letters of ciphertext already pin the head/the
    affine map; the full keyed alphabet needs ~28 letters before the alphabet is unique.  Both H
    endpoints are PROVEN; the /3.2 and hence the symbol counts are conditional on the English-
    redundancy assumption.) *)

(** We pin the four interval endpoints as exact rationals (checkable against CAS). *)
Theorem U_primer_lo : U_lo H_primer D_english == 45 # 16.   (* 9/3.2 = 45/16 = 2.8125 *)
Proof. unfold U_lo, H_primer, D_english. simpl. reflexivity. Qed.

Theorem U_primer_hi : U_hi H_primer D_english == 25 # 8.    (* 10/3.2 = 25/8 = 3.125 *)
Proof. unfold U_hi, H_primer, D_english. simpl. reflexivity. Qed.

Theorem U_keyed_lo : U_lo H_keyed D_english == 55 # 2.      (* 88/3.2 = 55/2 = 27.5 *)
Proof. unfold U_lo, H_keyed, D_english. simpl. reflexivity. Qed.

Theorem U_keyed_hi : U_hi H_keyed D_english == 445 # 16.    (* 89/3.2 = 445/16 = 27.8125 *)
Proof. unfold U_hi, H_keyed, D_english. simpl. reflexivity. Qed.

(** The KEYED alphabet's unicity distance strictly exceeds the primer's (28 vs 3 symbols): the
    27x larger keyspace demands 27x more ciphertext to reach uniqueness — the proven-H, ordered
    consequence, holding for ANY positive redundancy [D] (the [D] cancels in the comparison, so
    THIS ordering is model-INDEPENDENT). *)
Theorem U_keyed_exceeds_primer :
  forall D, 0 < D -> U_lo H_primer D < U_lo H_keyed D.
Proof.
  intros D HD. apply U_lo_monotone; [ exact HD | unfold H_primer, H_keyed; simpl; lia ].
Qed.

(** And the primer exceeds the affine alphabet (9 vs 8 bits) — the affine special case is the
    cheapest to pin.  Again ordering is [D]-independent. *)
Theorem U_primer_exceeds_affine :
  forall D, 0 < D -> U_lo H_affine D < U_lo H_primer D.
Proof.
  intros D HD. apply U_lo_monotone; [ exact HD | unfold H_affine, H_primer; simpl; lia ].
Qed.

(** ** 5. Honest summary relation: the unicity ORDER is proven, the SCALE is model-conditional.

    The chain [U(affine) < U(primer) < U(keyed)] holds for every positive redundancy [D] (the H
    brackets are proven and [D] cancels), so the RANK of the variants by unicity distance is a
    theorem.  The concrete symbol counts (~3, ~3, ~28) additionally assume [D = 3.2] and are stated
    as such. *)
Theorem unicity_order_chain :
  forall D, 0 < D ->
    U_lo H_affine D < U_lo H_primer D /\ U_lo H_primer D < U_lo H_keyed D.
Proof.
  intros D HD. split.
  - apply U_primer_exceeds_affine; exact HD.
  - apply U_keyed_exceeds_primer; exact HD.
Qed.
