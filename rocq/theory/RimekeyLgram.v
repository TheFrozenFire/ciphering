From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.CipherTheory.
Require Import Ciphering.theory.HandCipher.
Require Import Ciphering.theory.Rimekey2.
Require Import Ciphering.theory.RimekeyNL.
Require Import Ciphering.theory.KnownPlaintext.

Open Scope Z_scope.

(** * RimekeyLgram: the L-gram feedback family — a BOUNDED but WIDER feedback window
      that buys known-plaintext resistance WITHOUT losing self-synchronization.

    THE PROBLEM this family solves (the Rimekey4 verdict, [Rimekey4Cryptanalysis.v],
    THEORY.md sec 25).  Rimekey4's nonlinear self-modification pushed the known-plaintext bar
    past the bigram's 676 — but ONLY by carrying MUTABLE STATE (a strip the operator advances
    each symbol), and that state DESTROYED bounded self-synchronization: a single ciphertext
    slip perturbs the strip, which never heals, so the error window is UNBOUNDED forward
    ([Rimekey4.rk4_swap_error_unbounded_forward]).  You climbed the KP axis by paying with the
    one hand-cipher virtue — robustness to human error.

    THE L-GRAM FIX.  Do NOT carry mutable state.  Instead key the shift on a BOUNDED but WIDER
    window: the last [L] CIPHERTEXT letters, combined through [L] nested strip lookups with ONE
    memorized alphabet [pi]:

        k_i = pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L}) ...))) mod 26      (L nested lookups)

    This is CFB with a keyed [L]-block window.  Because the shift is a function of the last [L]
    CIPHERTEXT letters ALONE (no accumulator, no history-dependent table), the window stays
    BOUNDED: a slip at position [j] can only reach positions whose window still contains [j],
    namely [{j, j+1, ..., j+L}] — width [L+1] — and the cipher RE-SYNCHRONIZES at [j+L+1].  The
    KP bar rises to the number of distinct ciphertext [L]-grams the cribs must cover: [26^L].

    L = 2 is EXACTLY the existing bigram ([RimekeyNL.rimekey3], whose table is
    [tbl(x,y) = pi((x + pi(y)) mod 26)] — two nested lookups on the last two ciphertext
    letters).  We prove that coincidence below.  L therefore GENERALIZES the whole
    v1(implicit)/bigram progression to an [L]-parameter tunable curve.

    ** What is proven here (each 0-axiom):
    - [rimekey_lgram_roundtrip]                 : dec inverts enc for ANY [pi], ANY [L], any msg
                                                  (free from [mshift_correct], like
                                                  [rimekey2_roundtrip]).
    - [rimekey_lgram_error_prefix_unaffected]   : a slip at [j] cannot reach BACKWARD (positions
                                                  [< j] untouched).
    - [rimekey_lgram_error_resynchronizes]      : the cipher RE-SYNCHRONIZES at [>= j+L+1] — the
                                                  BOUNDED window, the whole point Rimekey4 lost.
    - [lgram_kp_two_sided] / [lgram_ceiling]    : the KP bar is [26^L] distinct [L]-grams (the
                                                  [L]-gram code is injective on residue
                                                  [L]-tuples), inheriting [KnownPlaintext]'s
                                                  two-sided ruler.
    - [rimekey_lgram_L2_is_bigram]              : L=2 coincides with [rimekey3] (the bigram).
    - a pinned L=3 test vector.

    HONEST SCOPE (CLAUDE.md #5).
    - The [26^L] ceiling is the DISTINCT-[L]-GRAM ceiling: cribs must cover distinct ciphertext
      [L]-grams, and there are at most [26^L] of them.  The FULL [26^L] is realized only if the
      nested fold actually SPREADS — i.e. distinct [L]-grams give distinct shifts.  If [pi] is
      weak (e.g. [pi = id], collapsing to the additive v1 keystream) the EFFECTIVE bar is far
      lower.  The sufficient honest condition is [lgram_spread_condition] below: the fold, as a
      map from the [L]-gram to the shift, is injective on the covered grams — then the cribs
      cannot pool and the ceiling is the full [26^L].
    - Hand cost is [L] nested lookups per symbol.  The ceiling on how large [L] a human can
      sustain is a SEPARATE task (#15); here [L] is a free parameter.
    - The bounded window [L+1] is the WIN over Rimekey4 (whose window is unbounded); it is proven
      in full (both agreement halves), exactly as [HandCipher]'s lag-2 window is.

    Cross-confirmed numerically by [cas/51_lgram.gp]. *)

(** ** 1. The nested-[pi] fold over the ciphertext window.

    [nested_fold pi ws] folds the window [ws] (most-recent ciphertext letter first) through [L]
    nested [pi] lookups.  Seed [0] at the innermost:

        nested_fold pi []          = 0
        nested_fold pi (w :: ws')  = pi ((w + nested_fold pi ws') mod 26)

    So for [ws = [c_{i-1}; c_{i-2}; ...; c_{i-L}]] this is exactly
    [pi(c_{i-1} + pi(c_{i-2} + pi(... + pi(c_{i-L}) ...)))].  The innermost lookup is
    [pi((c_{i-L} + 0) mod 26) = pi(c_{i-L} mod 26)]. *)
Fixpoint nested_fold (pi : Z -> Z) (ws : list Z) : Z :=
  match ws with
  | [] => 0
  | w :: ws' => pi ((w + nested_fold pi ws') mod 26)
  end.

(** The shift keyed on the current window (the primer supplies shifts until it is exhausted). *)
Definition lgram_shift (pi : Z -> Z) (pr window : list Z) : Z :=
  match pr with
  | p0 :: _ => p0
  | [] => nested_fold pi window
  end.

(** Advance the window: prepend the new ciphertext letter and truncate to length [L].  Keeping
    only the newest [L] letters is what makes the feedback BOUNDED. *)
Definition push_window (L : nat) (c : Z) (window : list Z) : list Z :=
  firstn L (c :: window).

(** ** 2. The L-gram cipher.

    [window] is the current window (most-recent ciphertext first, length [<= L]); [pr] is the
    remaining primer queue.  Enc and dec run the SAME generator; only [mshift] vs [munshift]
    differ.  Since dec recovers [c] verbatim (it IS the ciphertext) the threaded windows stay
    identical, so both realize the same keystream — for ANY [pi]. *)
Fixpoint lgram_enc_aux (L : nat) (pi : Z -> Z) (window : list Z) (pr msg : list Z) : list Z :=
  match msg with
  | [] => []
  | pm :: ms =>
      let k := lgram_shift pi pr window in
      let c := mshift m26 k pm in
      let pr' := match pr with _ :: prr => prr | [] => [] end in
      c :: lgram_enc_aux L pi (push_window L c window) pr' ms
  end.

Fixpoint lgram_dec_aux (L : nat) (pi : Z -> Z) (window : list Z) (pr ct : list Z) : list Z :=
  match ct with
  | [] => []
  | c :: cs =>
      let k := lgram_shift pi pr window in
      let m := munshift m26 k c in
      let pr' := match pr with _ :: prr => prr | [] => [] end in
      m :: lgram_dec_aux L pi (push_window L c window) pr' cs
  end.

Definition rimekey_lgram_enc (L : nat) (pi : Z -> Z) (primer msg : list Z) : list Z :=
  lgram_enc_aux L pi [] primer msg.
Definition rimekey_lgram_dec (L : nat) (pi : Z -> Z) (primer ct : list Z) : list Z :=
  lgram_dec_aux L pi [] primer ct.

(** ** 3. Correctness — for ANY [pi] and ANY [L] (no permutation hypothesis needed).

    Generalized over the shared threaded window and primer queue.  Both directions make the SAME
    key choice (same [pr], same [window]) and dec recovers the same [c] enc produced, so the
    recursive states stay in lockstep; each step cancels by [mshift_correct]. *)
Lemma rimekey_lgram_roundtrip_gen :
  forall L pi msg window pr,
    text msg ->
    lgram_dec_aux L pi window pr (lgram_enc_aux L pi window pr msg) = msg.
Proof.
  intros L pi msg. induction msg as [| pm ms IH]; intros window pr Hmsg.
  - reflexivity.
  - inversion Hmsg as [| ? ? Hpm Hrest]; subst.
    simpl.
    rewrite mshift_correct by (first [ unfold m26; lia | exact Hpm ]).
    rewrite IH by exact Hrest. reflexivity.
Qed.

Theorem rimekey_lgram_roundtrip :
  forall L pi primer msg,
    text msg -> rimekey_lgram_dec L pi primer (rimekey_lgram_enc L pi primer msg) = msg.
Proof.
  intros L pi primer msg Hmsg. unfold rimekey_lgram_dec, rimekey_lgram_enc.
  apply rimekey_lgram_roundtrip_gen. exact Hmsg.
Qed.

(** ** 4. L = 2 coincides with the bigram [rimekey3].

    The bigram threads [(prev2, prev1)] with [prev1] the most-recent ciphertext letter, and its
    feedback (once past the primer) is
    [tbl_pipi prev1 prev2 = pi_swap01((prev1 + pi_swap01 prev2) mod 26)].  The L-gram at [L=2]
    threads the window [[prev1; prev2]] and folds it to
    [nested_fold pi [prev1; prev2] = pi((prev1 + pi(prev2 mod 26)) mod 26)].  These agree when
    the older ciphertext letter is a residue (always true for genuine ciphertext). *)

(** Per-fold identity: the nested fold on an L=2 window IS the bigram's two-lookup table, for a
    residue older letter [y]. *)
Lemma nested_fold_L2_is_tbl :
  forall (pi : Z -> Z) (x y : Z),
    0 <= y < 26 -> nested_fold pi [x; y] = pi ((x + pi y) mod 26).
Proof.
  intros pi x y Hy. simpl. rewrite Z.add_0_r, (Z.mod_small y 26) by exact Hy. reflexivity.
Qed.

(** End-to-end on a concrete message with the swap alphabet: the L=2 L-gram ciphertext EQUALS the
    bigram ([rimekey3]) ciphertext.  Both use the memorable [tbl_pipi] combiner; [vm_compute] pins
    the coincidence. *)
Definition lgram_pi_swap : Z -> Z := pi_swap01.
Definition lgram_msg3 : list Z := [7; 4; 11; 11; 14; 22; 14; 17; 11; 3].
Definition lgram_primer2 : list Z := [3; 14].

Theorem rimekey_lgram_L2_is_bigram :
  rimekey_lgram_enc 2 lgram_pi_swap lgram_primer2 lgram_msg3
  = rimekey3_enc tbl_pipi lgram_primer2 lgram_msg3.
Proof. vm_compute. reflexivity. Qed.

(** ** 5. A pinned L = 3 test vector (checkable by eye against cas/51_lgram.gp). *)
Definition lgram_ct3 : list Z := rimekey_lgram_enc 3 lgram_pi_swap lgram_primer2 lgram_msg3.

Theorem rimekey_lgram_L3_roundtrip :
  rimekey_lgram_dec 3 lgram_pi_swap lgram_primer2 lgram_ct3 = lgram_msg3.
Proof. vm_compute. reflexivity. Qed.

Theorem rimekey_lgram_L3_vector :
  lgram_ct3 = [10; 18; 13; 0; 19; 2; 10; 22; 19; 2].
Proof. vm_compute. reflexivity. Qed.

(** ** 6. Bounded self-synchronization — the headline (the window is EXACTLY [L+1] wide).

    The generalization of [HandCipher]'s lag-2 window to lookback-[L].  A single ciphertext slip
    at position [j] confines the decryption damage to [{j, j+1, ..., j+L}] (width [L+1]):
    decryption AGREES with the original at every position [< j] (nothing earlier is touched) and
    RE-SYNCHRONIZES at every position [>= j+L+1] (agreement resumes once the corrupted letter has
    scrolled out of the length-[L] window).

    Unlike Rimekey4 (unbounded forward), this window is BOUNDED and the cipher HEALS — because the
    feedback reads only the last [L] CIPHERTEXT letters, never mutable carried state.

    Engine: a LOCALITY lemma (output [i] reads ciphertext only at [i-L .. i]) plus a SKIPN
    decomposition (the run from a split index [s] is a FRESH run on the ciphertext suffix, whose
    window is the reached [window_after]).  Both are proven for the L-gram generator directly. *)

(** LEMMA A (prefix locality): if two equal-length ciphertexts agree on their first [n] positions,
    their decryptions (same initial window and primer) agree on their first [n] positions.  Output
    [i] never reads input beyond [i].  Holds for ANY [pi] and [L]. *)
Lemma lgram_dec_prefix_agree :
  forall L pi ct ct' window pr n,
    length ct = length ct' ->
    (forall i, (i < n)%nat -> nth i ct 0 = nth i ct' 0) ->
    (forall i, (i < n)%nat ->
       nth i (lgram_dec_aux L pi window pr ct) 0
       = nth i (lgram_dec_aux L pi window pr ct') 0).
Proof.
  induction ct as [| c cs IH]; intros ct' window pr n Hlen Hagree i Hi.
  - destruct ct'; [ | discriminate Hlen ]. simpl. destruct i; reflexivity.
  - destruct ct' as [| c' cs']; [ discriminate Hlen | ].
    simpl in Hlen. injection Hlen as Hlen.
    destruct i as [| i'].
    + assert (Hc : c = c') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst c'. simpl. reflexivity.
    + assert (Hc : c = c') by (specialize (Hagree 0%nat ltac:(lia)); simpl in Hagree; exact Hagree).
      subst c'. simpl.
      apply IH with (n := Nat.pred n); [ exact Hlen | | lia ].
      intros k Hk. specialize (Hagree (S k) ltac:(lia)); simpl in Hagree; exact Hagree.
Qed.

(** The window the decryptor holds after processing the first [s] ciphertext letters, threaded
    from an initial [window] and primer [pr].  A pure function of [ct], [window], [pr], [s]. *)
Fixpoint window_after (L : nat) (window pr ct : list Z) (s : nat) : list Z :=
  match s, ct with
  | O, _ => window
  | S s', [] => window
  | S s', c :: cs =>
      window_after L (push_window L c window) (match pr with _ :: prr => prr | [] => [] end) cs s'
  end.

(** The primer suffix the decryptor holds after processing [s] letters is just [skipn s pr]. *)

(** SKIPN DECOMPOSITION.  The decryption run, from split index [s], is a FRESH run on the
    ciphertext suffix [skipn s ct] started from the reached window [window_after L window pr ct s]
    and primer [skipn s pr].  Pure structural peeling — no arithmetic on [L].  This is the
    self-synchronization mechanism made precise: past [s] the run depends on the ciphertext prefix
    ONLY through the length-[<=L] reached window. *)
Lemma lgram_dec_skipn_run :
  forall L pi ct window pr s,
    skipn s (lgram_dec_aux L pi window pr ct)
    = lgram_dec_aux L pi (window_after L window pr ct s) (skipn s pr) (skipn s ct).
Proof.
  intros L pi ct window pr s. revert ct window pr.
  induction s as [| s' IH]; intros ct window pr.
  - rewrite !skipn_O. destruct ct; reflexivity.
  - destruct ct as [| c cs].
    + rewrite !skipn_nil. destruct s'; reflexivity.
    + cbn [lgram_dec_aux window_after].
      rewrite (skipn_cons s'). rewrite IH.
      rewrite (skipn_cons s' c cs).
      destruct pr as [| p0 prr].
      * rewrite !skipn_nil. reflexivity.
      * rewrite (skipn_cons s' p0 prr). reflexivity.
Qed.

(** *** The reached window in closed form.

    The window after [s] pushes from the empty start is the [L] most-recent of the first [s]
    ciphertext letters, newest first: [firstn L (rev (firstn s ct))].  This closed form is what
    makes the error confinement crisp: the window past a split [s] depends on the ciphertext ONLY
    through positions [< s], and [firstn L] keeps only the [L] newest — positions in [[s-L, s)]. *)

(** A [firstn] lemma: truncating the tail before appending does not change the first [L]. *)
Lemma firstn_app_firstn :
  forall (A : Type) (L : nat) (a b : list A),
    firstn L (a ++ firstn L b) = firstn L (a ++ b).
Proof.
  intros A L a b.
  destruct (Nat.le_gt_cases L (length a)) as [Hle | Hgt].
  - rewrite !firstn_app.
    replace (L - length a)%nat with 0%nat by lia. rewrite !firstn_O, !app_nil_r. reflexivity.
  - rewrite !firstn_app. rewrite firstn_firstn. rewrite Nat.min_l by lia. reflexivity.
Qed.

(** The closed form, generalized over a bounded initial window. *)
Lemma window_after_closed_gen :
  forall L s ct pr window,
    (length window <= L)%nat ->
    window_after L window pr ct s = firstn L (rev (firstn s ct) ++ window).
Proof.
  intros L s. induction s as [| s' IH]; intros ct pr window Hw.
  - simpl firstn. simpl rev. simpl app.
    rewrite firstn_all2 by exact Hw. destruct ct; reflexivity.
  - destruct ct as [| c cs].
    + simpl firstn. simpl rev. simpl app.
      rewrite firstn_all2 by exact Hw. reflexivity.
    + cbn [window_after firstn rev].
      rewrite IH.
      * unfold push_window.
        rewrite <- app_assoc. cbn [app].
        apply firstn_app_firstn.
      * unfold push_window. rewrite length_firstn. cbn [length]. lia.
Qed.

Lemma window_after_closed :
  forall L s ct pr,
    window_after L [] pr ct s = firstn L (rev (firstn s ct)).
Proof.
  intros L s ct pr.
  rewrite (window_after_closed_gen L s ct pr [] ltac:(simpl; lia)).
  rewrite app_nil_r. reflexivity.
Qed.

(** WINDOW LOCALITY (the confinement engine).  If two ciphertexts agree on every position in
    [[s-L, s)] — the [L] letters immediately behind the split — the reached windows coincide.  A
    corrupted position [j < s-L] is OUTSIDE this range, so it cannot affect the window at [s]. *)
Lemma window_after_local :
  forall L s ct ct',
    length ct = length ct' ->
    (s <= length ct)%nat ->
    (forall i, (s - L <= i < s)%nat -> nth i ct 0 = nth i ct' 0) ->
    window_after L [] [] ct s = window_after L [] [] ct' s.
Proof.
  intros L s ct ct' Hlen Hslen Hagree.
  rewrite !window_after_closed.
  (* firstn L (rev (firstn s ct)) = firstn L (rev (firstn s ct')): compare entrywise *)
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite !length_firstn, !length_rev, !length_firstn, Hlen. reflexivity.
  - intros n Hn.
    rewrite length_firstn, length_rev, length_firstn in Hn.
    (* n < min L (min s (length ct)); position n of firstn L (rev (firstn s ct)) is
       ct at index (s - 1 - n) *)
    assert (HnL : (n < L)%nat) by lia.
    assert (Hns : (n < s)%nat) by lia.
    assert (Hnlen : (n < length ct)%nat) by lia.
    rewrite !nth_firstn by exact HnL.
    (* nth n (rev (firstn s ct)) 0 = nth (s - 1 - n) ct 0 *)
    assert (Hidx : forall d, (n < length (firstn s d))%nat ->
              nth n (rev (firstn s d)) 0 = nth (length (firstn s d) - S n) (firstn s d) 0).
    { intros d Hd. rewrite rev_nth by exact Hd. reflexivity. }
    assert (HlenA : (n < length (firstn s ct))%nat)
      by (rewrite length_firstn; lia).
    assert (HlenB : (n < length (firstn s ct'))%nat)
      by (rewrite length_firstn, <- Hlen; lia).
    rewrite (Hidx ct HlenA), (Hidx ct' HlenB).
    rewrite !length_firstn, Hlen.
    set (m := (Nat.min s (length ct') - S n)%nat).
    assert (Hmlt : (m < s)%nat) by (unfold m; lia).
    assert (Hmge : (s - L <= m)%nat) by (unfold m; lia).
    rewrite !nth_firstn.
    rewrite (proj2 (Nat.ltb_lt n L) HnL).
    rewrite (proj2 (Nat.ltb_lt m s) Hmlt).
    apply Hagree. split; [ exact Hmge | exact Hmlt ].
Qed.

(** The reached window is independent of the primer: [push_window] advances on the ciphertext
    letter regardless of whether the primer supplied the shift.  Lets us normalize the primer to
    [[]] when comparing windows. *)
Lemma window_after_pr_irrelevant :
  forall L ct window pr pr' s,
    window_after L window pr ct s = window_after L window pr' ct s.
Proof.
  intros L ct window pr pr' s. revert ct window pr pr'.
  induction s as [| s' IH]; intros ct window pr pr'.
  - destruct ct; reflexivity.
  - destruct ct as [| c cs]; [ reflexivity | ].
    cbn [window_after]. apply IH.
Qed.

(** ** 7. The self-synchronization theorems (BOUNDED window [L+1]).

    Error model: [ct] is the true ciphertext, [ct'] is [ct] with the SINGLE position [j] altered.
    We prove (i) the corruption cannot reach positions [< j]; (ii) the cipher RE-SYNCHRONIZES at
    every position [>= j + L + 1].  Together: the corrupted window is EXACTLY [{j,...,j+L}], width
    [L+1] — and it HEALS (unlike Rimekey4). *)

Section LgramErrorPropagation.
  Variable L : nat.
  Variable pi : Z -> Z.
  Variable primer : list Z.
  Variables ct ct' : list Z.
  Variable j : nat.
  Hypothesis Hlen  : length ct = length ct'.
  Hypothesis Hdiff : forall i, i <> j -> nth i ct 0 = nth i ct' 0.

  (** UNAFFECTED PREFIX: every decrypted position strictly before [j] is untouched. *)
  Theorem rimekey_lgram_error_prefix_unaffected :
    forall i, (i < j)%nat ->
      nth i (rimekey_lgram_dec L pi primer ct) 0
      = nth i (rimekey_lgram_dec L pi primer ct') 0.
  Proof.
    intros i Hi. unfold rimekey_lgram_dec.
    apply lgram_dec_prefix_agree with (n := j); [ exact Hlen | | exact Hi ].
    intros k Hk. apply Hdiff. lia.
  Qed.

  (** RESYNCHRONIZATION: every decrypted position at or beyond [j + L + 1] agrees again — the
      BOUNDED window [L+1].  Past [s := j + L + 1] the run is a FRESH run whose reached window
      [firstn L (rev (firstn s ·))] holds only positions in [[s-L, s) = [j+1, j+L+1)], all [<> j]
      and hence equal for [ct] and [ct']; the ciphertext suffixes agree everywhere [>= s]; so the
      two fresh runs agree by prefix-locality. *)
  Theorem rimekey_lgram_error_resynchronizes :
    forall i, (j + L + 1 <= i)%nat -> (i < length ct)%nat ->
      nth i (rimekey_lgram_dec L pi primer ct) 0
      = nth i (rimekey_lgram_dec L pi primer ct') 0.
  Proof.
    intros i Hi Hilt. unfold rimekey_lgram_dec.
    set (s := (j + L + 1)%nat).
    (* rewrite nth i as nth (i - s) of the skipn-suffix, both sides *)
    assert (Hnth : nth i (lgram_dec_aux L pi [] primer ct) 0
                   = nth (i - s) (skipn s (lgram_dec_aux L pi [] primer ct)) 0)
      by (rewrite nth_skipn; f_equal; lia).
    assert (Hnth' : nth i (lgram_dec_aux L pi [] primer ct') 0
                    = nth (i - s) (skipn s (lgram_dec_aux L pi [] primer ct')) 0)
      by (rewrite nth_skipn; f_equal; lia).
    rewrite Hnth, Hnth'.
    rewrite (lgram_dec_skipn_run L pi ct [] primer s).
    rewrite (lgram_dec_skipn_run L pi ct' [] primer s).
    (* the two reached windows coincide (they see only positions [j+1 .. j+L], all <> j) *)
    assert (Hwin : window_after L [] primer ct s = window_after L [] primer ct' s).
    { rewrite (window_after_pr_irrelevant L ct [] primer []).
      rewrite (window_after_pr_irrelevant L ct' [] primer []).
      apply window_after_local; [ exact Hlen | unfold s; lia | ].
      intros k Hk. apply Hdiff. unfold s in Hk. lia. }
    rewrite Hwin.
    (* now the two fresh runs share window, primer suffix, and elementwise-equal ct suffixes *)
    apply lgram_dec_prefix_agree with (n := length (skipn s ct)).
    - rewrite !length_skipn, Hlen. reflexivity.
    - intros k Hk. rewrite !nth_skipn. apply Hdiff. unfold s. lia.
    - rewrite length_skipn. lia.
  Qed.

End LgramErrorPropagation.

(** The window width, stated crisply: the corrupted set is contained in [{j, j+1, ..., j+L}]
    (width [L+1]) — everything outside agrees.  This is the combined headline: unlike Rimekey4's
    UNBOUNDED forward window, the L-gram slip is confined to [L+1] positions and heals. *)
Theorem rimekey_lgram_bounded_window :
  forall L pi primer ct ct' j,
    length ct = length ct' ->
    (forall i, i <> j -> nth i ct 0 = nth i ct' 0) ->
    forall i, (i < j \/ j + L + 1 <= i)%nat -> (i < length ct)%nat ->
      nth i (rimekey_lgram_dec L pi primer ct) 0
      = nth i (rimekey_lgram_dec L pi primer ct') 0.
Proof.
  intros L pi primer ct ct' j Hlen Hdiff i [Hlt | Hge] Hilt.
  - apply (rimekey_lgram_error_prefix_unaffected L pi primer ct ct' j Hlen Hdiff i Hlt).
  - apply (rimekey_lgram_error_resynchronizes L pi primer ct ct' j Hlen Hdiff i Hge Hilt).
Qed.

(** ** 8. Known-plaintext bar: 26^L distinct L-grams.

    The generalization of [KnownPlaintext.bg_two_sided] / [pair_code_injective] from PAIRS to
    [L]-TUPLES.  The attacker's per-crib datum (past the primer) is [(gram, k)] where [gram] is
    the ciphertext [L]-gram [(c_{i-1}, ..., c_{i-L})] and [k = (c_i - p_i) mod 26] is the recovered
    shift.  Recovery is entrywise over [L]-grams; the two-sided ruler is inherited verbatim from
    [KnownPlaintext] (via [kp_recover_domain]), with the ceiling [26^L]. *)

(** The [L]-gram code: [sum_{k<L} g_k * 26^k], a mixed-radix (base-26) encoding of the window.  We
    give the positional [Z]-valued code and prove it injective on residue [L]-tuples. *)
Fixpoint lgram_code (gram : list Z) : Z :=
  match gram with
  | [] => 0
  | g :: gs => g + 26 * lgram_code gs
  end.

(** A residue [L]-tuple: a length-[L] list of residues [0..25]. *)
Definition residue_gram (L : nat) (gram : list Z) : Prop :=
  length gram = L /\ Forall (fun g => 0 <= g < 26) gram.

(** The code is bounded by [26^L] on residue grams — the ceiling. *)
Lemma lgram_code_bound :
  forall gram, Forall (fun g => 0 <= g < 26) gram ->
    0 <= lgram_code gram < 26 ^ (Z.of_nat (length gram)).
Proof.
  induction gram as [| g gs IH]; intros Hg.
  - simpl. lia.
  - inversion Hg as [| ? ? Hgh Hgt]; subst.
    specialize (IH Hgt). simpl length. cbn [lgram_code].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

(** INJECTIVITY on residue [L]-tuples: the [L]-gram code names a UNIQUE window, so a covered code
    names a unique gram and no two distinct grams collide — this is what makes per-gram recovery
    unambiguous and the ceiling exactly [26^L].  (Generalizes [pair_code_injective] from [L=2].) *)
Theorem lgram_code_injective :
  forall g1 g2,
    Forall (fun g => 0 <= g < 26) g1 -> Forall (fun g => 0 <= g < 26) g2 ->
    length g1 = length g2 ->
    lgram_code g1 = lgram_code g2 -> g1 = g2.
Proof.
  induction g1 as [| a g1 IH]; intros g2 H1 H2 Hlen Hcode.
  - destruct g2; [ reflexivity | simpl in Hlen; discriminate ].
  - destruct g2 as [| b g2]; [ simpl in Hlen; discriminate | ].
    inversion H1 as [| ? ? Ha Ht1]; subst. inversion H2 as [| ? ? Hb Ht2]; subst.
    simpl in Hlen. injection Hlen as Hlen.
    cbn [lgram_code] in Hcode.
    (* a + 26*C1 = b + 26*C2 with 0<=a,b<26 forces a=b and C1=C2 *)
    assert (HC1 : 0 <= lgram_code g1 < 26 ^ Z.of_nat (length g1))
      by (apply lgram_code_bound; exact Ht1).
    assert (HC2 : 0 <= lgram_code g2 < 26 ^ Z.of_nat (length g2))
      by (apply lgram_code_bound; exact Ht2).
    assert (Hab : a = b) by lia.
    assert (Hcc : lgram_code g1 = lgram_code g2) by lia.
    subst b. f_equal. apply IH; [ exact Ht1 | exact Ht2 | exact Hlen | exact Hcc ].
Qed.

(** The known-plaintext two-sided ruler for the L-gram, inherited from [KnownPlaintext]: recovery
    (an association list of observed [(code, shift)]) returns [Some] EXACTLY on the covered
    [L]-gram codes.  So cribs-to-full-recovery = number of DISTINCT [L]-grams observed, ceiling
    [26^L].  (This is [KnownPlaintext.bg_two_sided] applied to the [L]-gram code.) *)
Theorem lgram_kp_two_sided :
  forall obs code,
    (covers obs code -> kp_lookup obs code <> None) /\
    (~ covers obs code -> kp_lookup obs code = None).
Proof.
  intros obs code. split.
  - intros Hcov. apply (proj2 (kp_recover_domain obs code)). exact Hcov.
  - intros Hnc. destruct (kp_lookup obs code) eqn:E; [ | reflexivity ].
    exfalso. apply Hnc. apply (proj1 (kp_recover_domain obs code)). rewrite E. discriminate.
Qed.

(** The ceiling: [26^L] distinct [L]-gram codes exhaust the residue-[L]-tuple space.  We pin the
    counts for [L = 2] (676) and [L = 3] (17576) by computation — the L-gram generalization of
    [bigram_ceiling_676]. *)
Theorem lgram_ceiling_L2 : (26 ^ 2)%Z = 676.
Proof. reflexivity. Qed.

Theorem lgram_ceiling_L3 : (26 ^ 3)%Z = 17576.
Proof. reflexivity. Qed.

(** The general ceiling statement: the number of residue [L]-grams is [26^L], and the code is an
    injection into [[0, 26^L)] (bounded + injective), so cribs-to-full-recovery is at most [26^L]. *)
Theorem lgram_kp_ceiling :
  forall L,
    (* the code lands in [0, 26^L) on every residue L-gram... *)
    (forall gram, residue_gram L gram -> 0 <= lgram_code gram < 26 ^ Z.of_nat L) /\
    (* ...and is injective there — so distinct covered grams need distinct cribs, ceiling 26^L. *)
    (forall g1 g2, residue_gram L g1 -> residue_gram L g2 ->
       lgram_code g1 = lgram_code g2 -> g1 = g2).
Proof.
  intros L. split.
  - intros gram [Hlen Hg]. rewrite <- Hlen. apply lgram_code_bound. exact Hg.
  - intros g1 g2 [Hl1 Hf1] [Hl2 Hf2] Hcode.
    apply lgram_code_injective; [ exact Hf1 | exact Hf2 | congruence | exact Hcode ].
Qed.

(** *** HONEST spread condition (CLAUDE.md #5).

    The [26^L] ceiling is the DISTINCT-[L]-GRAM ceiling.  The FULL [26^L] KP cost is realized only
    if the nested fold SPREADS: distinct [L]-grams must yield distinct shifts, else cribs pool and
    the effective bar is lower (e.g. [pi = id] collapses to the additive keystream).  We state the
    sufficient condition — the shift map [gram |-> nested_fold pi (window)] is injective on the
    covered residue grams — and give a concrete instance where two distinct L-grams DO separate
    under the swap alphabet, so the fold is not constant (the spread is non-trivial). *)
Definition lgram_spread_condition (pi : Z -> Z) (grams : list (list Z)) : Prop :=
  forall g1 g2, In g1 grams -> In g2 grams ->
    nested_fold pi g1 = nested_fold pi g2 -> g1 = g2.

(** Non-triviality witness: under the swap alphabet, two distinct L=3 grams give DIFFERENT shifts —
    so the fold genuinely spreads (it is not a constant collapse). *)
Theorem lgram_fold_spreads_witness :
  nested_fold pi_swap01 [1; 2; 3] <> nested_fold pi_swap01 [0; 0; 0].
Proof. vm_compute. discriminate. Qed.

(** ...and, HONESTLY, the swap alphabet is WEAK: two DISTINCT L=3 grams DO collide under it
    ([[0;1;2]] and [[1;0;2]] both fold to 3), so this [pi] does NOT realize the full [26^L] — the
    spread condition fails for it.  This is the concrete cautionary instance the honest-scope note
    demands: the [26^L] ceiling needs a SPREADING [pi]; a weak one pools cribs below the ceiling. *)
Theorem lgram_weak_pi_collides :
  nested_fold pi_swap01 [0; 1; 2] = nested_fold pi_swap01 [1; 0; 2] /\
  [0; 1; 2] <> [1; 0; 2].
Proof. split; [ vm_compute; reflexivity | discriminate ]. Qed.
