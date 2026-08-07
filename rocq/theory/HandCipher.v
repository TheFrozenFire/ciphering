From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * HandCipher: the pen-and-paper design axis — the tabula recta as a group table,
      and the candidate novel hand cipher "Rimekey"

    This file formalizes the two headline claims of [notes/hand-cipher-design.md]:

    - THE TABULA RECTA IS THE CAYLEY TABLE OF [(Z_26, +)].  The Vigenere square, the
      only lookup aid a hand cipherer needs, is *exactly* the group operation
      [mshift 26]: the cell at row [p], column [k] is [mshift 26 k p = (p + k) mod 26].
      The hand-computation aid IS the formalized group op.  And every row is a full
      permutation of [0..25], so the square is reconstructable from memory (26 shifted
      alphabets).

    - RIMEKEY, a self-synchronizing lagged-ciphertext autokey computed entirely on the
      square: prime with a short key word, then shift each letter (via the square) by
      the SUM OF THE TWO PREVIOUS CIPHERTEXT LETTERS.  Because the keystream depends
      only on ciphertext, both parties regenerate it identically, so decryption is the
      same recurrence with subtraction.  We prove round-trip correctness and the
      bounded / self-synchronizing error-propagation property that makes it robust to
      human error.

    Cross-confirmed numerically by [ciphering/cas/25_rimekey.gp] (same model, same
    concrete cases).

    Honest closure (the linearity caveat): Rimekey is LINEAR over [Z_26] — the
    keystream is an affine function of the ciphertext — so it is a classical-strength
    hand cipher, NOT secure against a computer doing linear algebra.  What is proven
    here is correctness and hand-error robustness, not confidentiality against a
    machine.  See the REPORT paragraph in the task. *)

(** The alphabet modulus.  Letters are residues A=0 .. Z=25. *)
Definition m26 : Z := 26.

Definition letter (x : Z) : Prop := in_range m26 x.
Definition text (xs : list Z) : Prop := Forall letter xs.

(** ** Part 1 — The tabula recta is the Cayley table of [(Z_26, +)]

    [tabula p k] is the cell of the Vigenere square at row [p] (plaintext letter) and
    column [k] (key letter): the letter you read off to encipher [p] under shift [k].
    It is definitionally [(p + k) mod 26], and it is exactly the formalized group
    operation [mshift 26 k p]. *)

Definition tabula (p k : Z) : Z := (p + k) mod 26.

(** THE crisp theorem: the hand aid IS the group operation. *)
Theorem tabula_is_mshift : forall p k, tabula p k = mshift m26 k p.
Proof. intros p k. unfold tabula, mshift, m26. reflexivity. Qed.

(** The square is symmetric (addition is commutative): row/column are interchangeable. *)
Theorem tabula_sym : forall p k, tabula p k = tabula k p.
Proof. intros p k. unfold tabula. f_equal. lia. Qed.

(** Every cell is a valid residue — the square's entries are letters. *)
Theorem tabula_in_range : forall p k, in_range m26 (tabula p k).
Proof.
  intros p k. unfold in_range, tabula, m26.
  apply Z.mod_pos_bound. lia.
Qed.

(** Each row of the square is a full permutation of [0..25]: mapping [tabula p] over
    the 26 column indices [0..25] hits every residue exactly once.  Concretely, the
    row's entries are the 26 distinct residues — so the square is reconstructable and
    every key maps the alphabet bijectively.  We state it two ways: the image is
    exactly [seq 0 26] up to permutation (no duplicates, all residues present). *)

(** Column indices [0,1,...,25] as [Z]. *)
Definition col_indices : list Z := map Z.of_nat (seq 0 26).

(** A row of the square, as a list of 26 cells. *)
Definition tabula_row (p : Z) : list Z := map (tabula p) col_indices.

(** The row for row [p] is a rotation of [0..25]: reading off residue [r] means
    solving [tabula p k = r], i.e. [k = (r - p) mod 26], which is a valid column.
    Hence every residue [r] in [0..25] appears in the row. *)
Theorem tabula_row_surjective :
  forall p r, in_range m26 r -> In r (tabula_row p).
Proof.
  intros p r Hr. unfold tabula_row, tabula, col_indices.
  (* the column that produces [r] is [k := (r - p) mod 26] *)
  set (k := (r - p) mod 26).
  assert (Hk : (0 <= k < 26)%Z) by (unfold k; apply Z.mod_pos_bound; lia).
  apply in_map_iff. exists k. split.
  - (* (p + k) mod 26 = r *)
    unfold k. rewrite Zplus_mod_idemp_r.
    replace (p + (r - p)) with r by ring.
    apply Z.mod_small. unfold in_range, m26 in Hr. exact Hr.
  - (* k is one of the column indices *)
    apply in_map_iff. exists (Z.to_nat k). split.
    + rewrite Z2Nat.id by lia. reflexivity.
    + apply in_seq. split; [ lia | ].
      change (0 + 26)%nat with 26%nat.
      apply (Nat2Z.inj_lt (Z.to_nat k) 26).
      rewrite Z2Nat.id by lia. exact (proj2 Hk).
Qed.

(** The row has exactly 26 entries (one per column) — no residue is missing by count. *)
Theorem tabula_row_length : forall p, length (tabula_row p) = 26%nat.
Proof.
  intro p. unfold tabula_row, col_indices.
  rewrite length_map, length_map, length_seq. reflexivity.
Qed.

(** The 26 row entries are pairwise distinct (a permutation, not a multiset with
    repeats): [tabula p] is injective on the column range because it is a bijection. *)
Theorem tabula_row_nodup : forall p, NoDup (tabula_row p).
Proof.
  intro p. unfold tabula_row, col_indices.
  rewrite map_map.
  apply NoDup_map_NoDup_ForallPairs; [ | apply seq_NoDup ].
  (* injectivity is needed only for PAIRS drawn from [seq 0 26], where both indices
     are bounded by 26 — so [(p+n1) mod 26 = (p+n2) mod 26] forces [n1 = n2]. *)
  unfold ForallPairs. intros n1 n2 Hn1 Hn2 Heq.
  apply in_seq in Hn1. apply in_seq in Hn2.
  change (0 + 26)%nat with 26%nat in Hn1, Hn2.
  unfold tabula in Heq.
  (* turn the mod-equality into an integer equation, then bound-close with lia *)
  assert (Hb1 : (0 <= Z.of_nat n1 < 26)%Z) by lia.
  assert (Hb2 : (0 <= Z.of_nat n2 < 26)%Z) by lia.
  assert (Hmod : (p + Z.of_nat n1) mod 26 = (p + Z.of_nat n2) mod 26) by exact Heq.
  (* (p + n1) and (p + n2) are congruent mod 26; their difference is a multiple of 26
     and lies in (-26, 26), hence is 0. *)
  assert (Hcong : (Z.of_nat n1 - Z.of_nat n2) mod 26 = 0).
  { assert (Hd : (Z.of_nat n1 - Z.of_nat n2)
                 = ((p + Z.of_nat n1) - (p + Z.of_nat n2))) by ring.
    rewrite Hd.
    rewrite Zminus_mod, Hmod, Z.sub_diag. reflexivity. }
  assert (Hzero : Z.of_nat n1 - Z.of_nat n2 = 0).
  { assert (Hrange : (-26 < Z.of_nat n1 - Z.of_nat n2 < 26)%Z) by lia.
    (* a value in (-26,26) that is 0 mod 26 must be 0 *)
    assert (H26 : (26 | (Z.of_nat n1 - Z.of_nat n2))%Z).
    { apply Z.mod_divide; [ lia | exact Hcong ]. }
    destruct H26 as [q Hq]. nia. }
  lia.
Qed.

(** ** Part 2 — Rimekey: the self-synchronizing lagged-ciphertext autokey

    Model (matching [cas/25_rimekey.gp] exactly): with primer [primer] (a short key
    word, its first two symbols are the first two keystream symbols) and message [msg],

        k_i = primer_i                    for i < 2
        k_i = (c_{i-1} + c_{i-2}) mod 26   for i >= 2
        c_i = (p_i + k_i) mod 26.

    The keystream depends only on CIPHERTEXT.  So decryption regenerates the identical
    keystream from the ciphertext it already holds: [p_i = (c_i - k_i) mod 26].

    We thread the two most-recent ciphertext symbols [(prev2, prev1)] ([prev1] = most
    recent) and a primer queue.  While the primer is nonempty the shift is its head;
    once exhausted the shift is [(prev1 + prev2) mod 26].  Both enc and dec run the
    SAME generator; the only difference is [mshift] vs [munshift] on the symbol.  Since
    dec recovers [c_i] verbatim (it IS the ciphertext), the two threaded states stay
    identical, so both realize the same keystream. *)

(** Encryption: [prev2],[prev1] are the two most-recent ciphertext letters; [pr] is the
    remaining primer queue. *)
Fixpoint rimekey_enc_aux (prev2 prev1 : Z) (pr msg : list Z) : list Z :=
  match msg with
  | [] => []
  | pm :: ms =>
      let k := match pr with p0 :: _ => p0 | [] => (prev1 + prev2) mod 26 end in
      let c := mshift m26 k pm in
      let pr' := match pr with _ :: prr => prr | [] => [] end in
      c :: rimekey_enc_aux prev1 c pr' ms
  end.

(** Decryption: identical generator, [munshift] instead of [mshift], threading the
    RECEIVED ciphertext letters (which it has verbatim). *)
Fixpoint rimekey_dec_aux (prev2 prev1 : Z) (pr ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      let k := match pr with p0 :: _ => p0 | [] => (prev1 + prev2) mod 26 end in
      let m := munshift m26 k c in
      let pr' := match pr with _ :: prr => prr | [] => [] end in
      m :: rimekey_dec_aux prev1 c pr' cs
  end.

Definition rimekey_enc (primer msg : list Z) : list Z :=
  rimekey_enc_aux 0 0 primer msg.
Definition rimekey_dec (primer ct : list Z) : list Z :=
  rimekey_dec_aux 0 0 primer ct.

(** *** Round-trip correctness

    Generalized over the shared threaded state [(prev2, prev1)] and primer queue [pr].
    Both directions make the SAME key choice (same [pr], same [(prev2,prev1)]) and dec
    recovers the same [c] enc produced, so the recursive states stay in lockstep; each
    step cancels by [mshift_correct]. *)
Lemma rimekey_roundtrip_gen :
  forall msg prev2 prev1 pr,
    text msg ->
    rimekey_dec_aux prev2 prev1 pr (rimekey_enc_aux prev2 prev1 pr msg) = msg.
Proof.
  induction msg as [| pm ms IH]; intros prev2 prev1 pr Hmsg.
  - reflexivity.
  - inversion Hmsg as [| ? ? Hpm Hrest]; subst.
    destruct pr as [| p0 prr]; simpl.
    + (* primer exhausted: key = (prev1 + prev2) mod 26 *)
      rewrite mshift_correct by (first [ unfold m26; lia | exact Hpm ]).
      rewrite IH by exact Hrest. reflexivity.
    + (* primer head p0 is the key *)
      rewrite mshift_correct by (first [ unfold m26; lia | exact Hpm ]).
      rewrite IH by exact Hrest. reflexivity.
Qed.

Theorem rimekey_roundtrip :
  forall primer msg, text msg -> rimekey_dec primer (rimekey_enc primer msg) = msg.
Proof.
  intros primer msg Hmsg. unfold rimekey_dec, rimekey_enc.
  apply rimekey_roundtrip_gen. exact Hmsg.
Qed.

(** *** Concrete test vector (pinned with vm_compute; must AGREE with cas/25_rimekey.gp)

    Take primer [DO] = [3;14] and plaintext HELLOWORLD = [7;4;11;11;14;22;14;17;11;3].
    The CAS model [rk_enc(msg, [3,14])] computes the same ciphertext; round-trip returns
    the plaintext. *)
Definition primer_DO : list Z := [3; 14].
Definition msg_HELLO : list Z := [7; 4; 11; 11; 14; 22; 14; 17; 11; 3].

(** ct computed by the recurrence (also produced by cas/25 [rk_enc]). *)
Definition ct_HELLO : list Z := rimekey_enc primer_DO msg_HELLO.

Theorem rimekey_test_vector_roundtrip :
  rimekey_dec primer_DO ct_HELLO = msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** Pin the concrete ciphertext value so it is checkable against the CAS witness by eye. *)
Theorem rimekey_test_vector_ct :
  ct_HELLO = [10; 18; 13; 16; 17; 3; 8; 2; 21; 0].
Proof. vm_compute. reflexivity. Qed.

(** ** Part 3 — Bounded / self-synchronizing error propagation

    The hand-cipher robustness theorem.  Corrupting a single ciphertext symbol at an
    interior position [j] confines the decryption damage to the lag-2 window
    [{j, j+1, j+2}]: decryption AGREES with the original plaintext at every position
    [< j] (nothing earlier is touched) and RE-SYNCHRONIZES at every position [>= j+3]
    (agreement resumes after the lag).  A key-schedule slip in a periodic cipher would
    corrupt everything after it; here the ciphertext-feedback keystream reads only the
    two previous ciphertext symbols, so a lone error washes out in two steps.

    HONEST SCOPE: we prove the two *agreement* halves — positions [< j] unaffected, and
    positions [>= j+3] resynchronized — which hold for ANY alteration of [c_j] and are
    the crisp, general content of self-synchronization.  That the window {j,j+1,j+2} is
    *exactly* corrupted (each of the three genuinely differs) depends on the specific
    non-zero perturbation and is witnessed empirically in [cas/25_rimekey.gp]; we do not
    claim it in full generality here (a delta could, in principle, cancel at a position).

    The engine is a LOCALITY lemma: position [i] of [rimekey_dec_aux] reads the
    ciphertext only at indices [i-2], [i-1], [i] (plus the primer, which is fixed).
    Two ciphertexts that agree at those three indices decrypt equally at [i]. *)

(** The two threaded state slots entering position [i] are exactly the ciphertext at
    [i-2] and [i-1], once we are past the primer.  We capture locality directly: a run
    of [rimekey_dec_aux] over [ct], threading [(prev2, prev1)] and primer [pr], has its
    [i]-th output determined by [prev2],[prev1],[pr] and [ct] — and by induction the
    only [ct] positions that reach output [i] are [<= i], with the state at [i]
    reflecting [ct] positions [i-2],[i-1].

    We prove the two consequences we need as separate, self-contained inductions. *)

(** LEMMA A (prefix locality): if two EQUAL-LENGTH ciphertexts agree on their first
    [n] positions, then for the same initial state and primer their decryptions agree
    on their first [n] positions.  Output [i] never reads input beyond [i]. *)
Lemma dec_prefix_agree :
  forall ct ct' prev2 prev1 pr n,
    length ct = length ct' ->
    (forall i, (i < n)%nat -> nth i ct 0 = nth i ct' 0) ->
    (forall i, (i < n)%nat ->
       nth i (rimekey_dec_aux prev2 prev1 pr ct) 0
       = nth i (rimekey_dec_aux prev2 prev1 pr ct') 0).
Proof.
  induction ct as [| c cs IH]; intros ct' prev2 prev1 pr n Hlen Hagree i Hi.
  - destruct ct'; [ | discriminate Hlen ].
    simpl. destruct i; reflexivity.
  - destruct ct' as [| c' cs']; [ discriminate Hlen | ].
    simpl in Hlen. injection Hlen as Hlen.
    (* heads agree if the window reaches index 0 *)
    destruct i as [| i'].
    + (* output 0: key from state/primer is the same; symbols c, c' *)
      assert (Hc : c = c') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst c'. simpl. destruct pr; reflexivity.
    + (* output S i': recurse on tails; the threaded state advances identically because
         the heads c = c' agree (index 0 < n since S i' < n) *)
      assert (Hc : c = c') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst c'. simpl.
      destruct pr as [| p0 prr]; simpl;
        (apply IH with (n := Nat.pred n); [ exact Hlen | | lia ];
         intros k Hk; specialize (Hagree (S k) ltac:(lia)); simpl in Hagree; exact Hagree).
Qed.

(** SKIPN DECOMPOSITION: the decryption run, from index [s] onward, is a FRESH run on
    the ciphertext suffix [skipn s ct] started from the state reached at [s] — which is
    exactly the two ciphertext symbols behind [s], namely [(ct_{s-2}, ct_{s-1})].  This
    is the self-synchronization mechanism made precise: the run at [s] carries no memory
    of the ciphertext before [s-2].  Proven by induction on [ct], peeling two heads to
    reach the [s = 2] base where the state has fully turned over to ciphertext symbols. *)
Lemma dec_skipn_run :
  forall ct prev2 prev1 pr s,
    (2 <= s)%nat -> (s <= length ct)%nat ->
    skipn s (rimekey_dec_aux prev2 prev1 pr ct)
    = rimekey_dec_aux (nth (s - 2) ct 0) (nth (s - 1) ct 0) (skipn s pr) (skipn s ct).
Proof.
  (* Induct on s from 2 upward; peel heads of ct (and pr) in lockstep with s. *)
  intros ct prev2 prev1 pr s. revert ct prev2 prev1 pr.
  induction s as [| s IHs]; intros ct prev2 prev1 pr Hs Hlen; [ lia | ].
  destruct ct as [| c cs]; simpl in Hlen; [ lia | ].
  destruct s as [| s'].
  - lia.
  - (* s = S (S s') >= 2 *)
    destruct s' as [| s''].
    + (* s = 2: base case.  After two peels the state has turned over to (ct0, ct1). *)
      destruct cs as [| c1 cs1]; simpl in Hlen; [ lia | ].
      simpl.
      destruct pr as [| p0 prr]; simpl.
      * reflexivity.
      * destruct prr as [| p1 prr1]; simpl; reflexivity.
    + (* s = S (S (S s'')) : peel one head, apply IHs at s = S (S s'') on cs *)
      cbn [rimekey_dec_aux].
      rewrite skipn_cons.
      rewrite IHs by (simpl in Hlen |- *; lia).
      replace (S (S s'') - 2)%nat with s''%nat by lia.
      replace (S (S s'') - 1)%nat with (S s'')%nat by lia.
      replace (S (S (S s'')) - 2)%nat with (S s'')%nat by lia.
      replace (S (S (S s'')) - 1)%nat with (S (S s''))%nat by lia.
      cbn [nth].
      destruct pr as [| p0 prr]; cbn [skipn]; reflexivity.
Qed.

(** *** The self-synchronization theorems

    Error model: [ct] is the true ciphertext, [ct'] is [ct] with the SINGLE interior
    position [j] altered to an arbitrary value.  Formally: equal lengths, and [ct'] and
    [ct] agree at every position except (possibly) [j]. *)

Section ErrorPropagation.
  Variable primer : list Z.
  Variables ct ct' : list Z.
  Variable j : nat.
  Hypothesis Hlen  : length ct = length ct'.
  Hypothesis Hdiff : forall i, i <> j -> nth i ct 0 = nth i ct' 0.

  (** UNAFFECTED PREFIX: every decrypted position strictly before [j] is untouched —
      the corruption cannot reach backward.  (Immediate from prefix locality.) *)
  Theorem rimekey_error_prefix_unaffected :
    forall i, (i < j)%nat ->
      nth i (rimekey_dec primer ct) 0 = nth i (rimekey_dec primer ct') 0.
  Proof.
    intros i Hi. unfold rimekey_dec.
    apply dec_prefix_agree with (n := j); [ exact Hlen | | exact Hi ].
    intros k Hk. apply Hdiff. lia.
  Qed.

  (** RESYNCHRONIZATION: every decrypted position at or beyond [j + 3] agrees again —
      the cipher recovers after the lag-2 window.  The [skipn] decomposition shows the
      run past [j + 3] is a fresh run whose STATE (the two ciphertext symbols at [j+1],
      [j+2], both untouched) and remaining ciphertext are identical for [ct] and [ct'];
      by prefix locality the two fresh runs then agree pointwise. *)
  Theorem rimekey_error_resynchronizes :
    forall i, (j + 3 <= i)%nat -> (i < length ct)%nat ->
      nth i (rimekey_dec primer ct) 0 = nth i (rimekey_dec primer ct') 0.
  Proof.
    intros i Hi Hilt. unfold rimekey_dec.
    set (s := (j + 3)%nat).
    assert (Hs2 : (2 <= s)%nat) by (unfold s; lia).
    assert (Hsle  : (s <= length ct)%nat)  by (unfold s; lia).
    assert (Hsle' : (s <= length ct')%nat) by (unfold s; lia; rewrite <- Hlen; lia).
    (* rewrite both decryptions from index s as fresh runs on the suffixes *)
    assert (Hnth : nth i (rimekey_dec_aux 0 0 primer ct) 0
                   = nth (i - s) (skipn s (rimekey_dec_aux 0 0 primer ct)) 0).
    { rewrite nth_skipn. f_equal. lia. }
    assert (Hnth' : nth i (rimekey_dec_aux 0 0 primer ct') 0
                    = nth (i - s) (skipn s (rimekey_dec_aux 0 0 primer ct')) 0).
    { rewrite nth_skipn. f_equal. lia. }
    rewrite Hnth, Hnth'.
    rewrite (dec_skipn_run ct 0 0 primer s Hs2 Hsle).
    rewrite (dec_skipn_run ct' 0 0 primer s Hs2 Hsle').
    (* the two fresh runs have identical state (positions s-2 = j+1, s-1 = j+2, both
       <> j), identical primer suffix, and elementwise-equal ciphertext suffixes *)
    assert (Hst2 : nth (s - 2) ct 0 = nth (s - 2) ct' 0)
      by (apply Hdiff; unfold s; lia).
    assert (Hst1 : nth (s - 1) ct 0 = nth (s - 1) ct' 0)
      by (apply Hdiff; unfold s; lia).
    rewrite Hst2, Hst1.
    (* now reduce to prefix agreement of the two ciphertext suffixes *)
    apply dec_prefix_agree with (n := length (skipn s ct)).
    - (* equal-length suffixes *)
      rewrite !length_skipn, Hlen. reflexivity.
    - (* the suffixes agree at every position (all indices >= s are <> j) *)
      intros k Hk. rewrite !nth_skipn. apply Hdiff. lia.
    - (* i - s is within the suffix length *)
      rewrite length_skipn. lia.
  Qed.

End ErrorPropagation.

(** ** Part 4 — Cryptanalysis: the v1 keystream is PUBLIC (ciphertext-only break)

    The honest, load-bearing negative result — the analogue for Rimekey of Glacis's
    "avalanche = 1/8".  Rimekey v1's keystream feedback [k_i = (c_{i-1} + c_{i-2}) mod 26]
    contains NO secret material: it is a function of CIPHERTEXT ALONE.  An adversary who
    sees only the ciphertext therefore reconstructs the keystream — and hence the
    plaintext — at every position past the primer, WITHOUT the key.  Only the
    [length primer] leading symbols (canonically two, keyspace [26^2 = 676],
    hand-brute-forceable) are protected.

    We model "the adversary" as the honest decryptor run with the EMPTY primer, i.e.
    with no key at all: [rimekey_attack] takes only [ct].  This is faithful because the
    decryption recurrence threads the RECEIVED CIPHERTEXT symbols (see [rimekey_dec_aux]:
    it recurses on [prev1 c], the ciphertext [c], not on the recovered plaintext), and
    the attacker holds exactly those.  Its outputs at positions [>= max 2 (length primer)]
    provably equal the true plaintext.

    Design lesson (recorded in THEORY.md): ciphertext feedback leaks unless the feedback
    FUNCTION is keyed.  Modern CFB survives only because its feedback runs through a keyed
    block cipher E_K; Rimekey's runs through key-free addition, so the keystream is public.
    The fix is task #35 — put a secret into the feedback path.

    Cross-confirmed by [cas/31_rimekey_break.gp], which runs the same keyless recovery. *)

(** Encryption preserves length (the ciphertext is as long as the plaintext). *)
Lemma rimekey_enc_aux_length :
  forall msg prev2 prev1 pr,
    length (rimekey_enc_aux prev2 prev1 pr msg) = length msg.
Proof.
  induction msg as [| pm ms IH]; intros prev2 prev1 pr; simpl; [ reflexivity | ].
  destruct pr as [| p0 prr]; simpl; f_equal; apply IH.
Qed.

Lemma rimekey_enc_length :
  forall primer msg, length (rimekey_enc primer msg) = length msg.
Proof. intros primer msg. apply rimekey_enc_aux_length. Qed.

(** THE ADVERSARY.  Decrypt with NO key (empty primer).  Its only input is [ct]. *)
Definition rimekey_attack (ct : list Z) : list Z := rimekey_dec_aux 0 0 [] ct.

(** The keyless attacker agrees with the KEYED decryptor at every position past the
    primer and past the lag-2 turnover, because from index [s = max 2 (length primer)]
    both are the SAME fresh run [rimekey_dec_aux (c_{s-2}) (c_{s-1}) [] (skipn s ct)]:
    the primer suffix is empty in BOTH (attacker started empty; keyed decryptor has
    exhausted its length-[<= s] primer) and the threaded state is pure ciphertext. *)
Lemma rimekey_attack_agrees_dec :
  forall primer ct i,
    (2 <= i)%nat -> (length primer <= i)%nat -> (i < length ct)%nat ->
    nth i (rimekey_attack ct) 0 = nth i (rimekey_dec primer ct) 0.
Proof.
  intros primer ct i Hi2 HiL Hilt.
  unfold rimekey_attack, rimekey_dec.
  set (s := Nat.max 2 (length primer)).
  assert (Hs2  : (2 <= s)%nat)          by (unfold s; lia).
  assert (Hsi  : (s <= i)%nat)          by (unfold s; lia).
  assert (Hsle : (s <= length ct)%nat)  by lia.
  (* express nth i as nth (i - s) of the skipn-suffix, on both sides *)
  assert (Hatt : nth i (rimekey_dec_aux 0 0 [] ct) 0
                 = nth (i - s) (skipn s (rimekey_dec_aux 0 0 [] ct)) 0)
    by (rewrite nth_skipn; f_equal; lia).
  assert (Hdec : nth i (rimekey_dec_aux 0 0 primer ct) 0
                 = nth (i - s) (skipn s (rimekey_dec_aux 0 0 primer ct)) 0)
    by (rewrite nth_skipn; f_equal; lia).
  rewrite Hatt, Hdec.
  rewrite (dec_skipn_run ct 0 0 [] s Hs2 Hsle).
  rewrite (dec_skipn_run ct 0 0 primer s Hs2 Hsle).
  (* both fresh runs now differ only in the primer suffix, and both are empty *)
  assert (Hpr : skipn s primer = []) by (apply skipn_all2; unfold s; lia).
  rewrite Hpr, skipn_nil. reflexivity.
Qed.

(** THE BREAK.  For any primer and any (valid) message, the keyless attacker recovers
    the plaintext at every position [i >= max 2 (length primer)].  With the canonical
    two-letter primer this is every position [i >= 2]: all but the first two symbols
    fall out of the ciphertext with no key. *)
Theorem rimekey_v1_broken :
  forall primer msg,
    text msg ->
    forall i,
      (2 <= i)%nat -> (length primer <= i)%nat -> (i < length msg)%nat ->
      nth i (rimekey_attack (rimekey_enc primer msg)) 0 = nth i msg 0.
Proof.
  intros primer msg Hmsg i Hi2 HiL Hilt.
  assert (Hlen : length (rimekey_enc primer msg) = length msg)
    by apply rimekey_enc_length.
  assert (Hlt' : (i < length (rimekey_enc primer msg))%nat)
    by (rewrite Hlen; exact Hilt).
  rewrite (rimekey_attack_agrees_dec primer (rimekey_enc primer msg) i Hi2 HiL Hlt').
  rewrite rimekey_roundtrip by exact Hmsg. reflexivity.
Qed.

(** *** Concrete crosswalk (pins the break against [cas/31_rimekey_break.gp])

    For the HELLO vector (primer [DO], length 2) the keyless attacker reproduces
    plaintext positions 2..9 verbatim; only positions 0,1 (protected by the 26^2 primer)
    are out of reach. *)
Theorem rimekey_v1_broken_HELLO :
  skipn 2 (rimekey_attack ct_HELLO) = skipn 2 msg_HELLO.
Proof. vm_compute. reflexivity. Qed.

(** And, to show the protection is exactly the primer and nothing more: on THIS vector
    the keyless attacker gets the first two positions wrong (they encode the primer, not
    the plaintext) — so the 26^2 keyspace is the whole of the secret. *)
Theorem rimekey_v1_leading_hidden_HELLO :
  firstn 2 (rimekey_attack ct_HELLO) <> firstn 2 msg_HELLO.
Proof. vm_compute. discriminate. Qed.

