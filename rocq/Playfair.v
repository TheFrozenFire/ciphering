From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.PermutationCipher.

Open Scope nat_scope.

(** * Playfair: the combinatorial POLYGRAPHIC cipher on digraphs (5x5 keyed square)

    Playfair enciphers LETTER PAIRS (digraphs) through a 5x5 keyed square holding the 25 letters
    (I/J merged).  It is the polygraphic sibling of Hill — both act on blocks — but where Hill is
    LINEAR (a block is a vector, the key an invertible matrix over Z/26), Playfair is purely
    COMBINATORIAL: a fixed permutation of the digraph space with NO algebraic (group/ring)
    structure.  This is the "confusion without linearity" flavour of a modern S-box.

    THE OBJECT.  Positions [0..24] of the square decompose row-major as [pos |-> (pos/5, pos mod 5)];
    the square is a bijection [position <-> letter] over [0..24].  We follow Hill's discipline and
    PARAMETERIZE on the two directions of the bijection: [sq : nat -> nat] gives the letter at a
    position, [pos : nat -> nat] gives the position of a letter, with the single hypothesis that
    they are mutually inverse on range ([Hsq_pos], [Hpos_sq]).  A concrete keyed square (keyword
    PLAYFAIR EXAMPLE) instantiates them for the test vector, discharged by [vm_compute].

    THE THREE RULES, on the two positions [(r1,c1)], [(r2,c2)] of a digraph:
      - same ROW    ([r1 = r2]) : each letter -> the one to its RIGHT, column [+1 mod 5];
      - same COLUMN ([c1 = c2]) : each letter -> the one BELOW, row [+1 mod 5];
      - RECTANGLE   (else)      : swap COLUMNS -> [(r1,c2)], [(r2,c1)].
    Decryption inverts each: column/row [-1 mod 5] for the shift cases; the rectangle swap is its
    OWN inverse (an involution).

    MODEL DOMAIN (stated honestly).  The clean bijection holds on PREPARED digraphs whose two
    letters occupy DISTINCT positions in the square (equivalently, are distinct letters).  A digraph
    of two EQUAL letters is exactly what the classical padding rule (insert 'X') removes before
    enciphering; we take that padding as a PREPROCESSING step and MODEL the core transform on
    already-prepared digraphs.  Distinctness is what makes the row/column cases invertible: with
    [r1 = r2] but [c1 <> c2] the two outputs stay distinct, and the [+1]/[−1] shift on columns
    cancels; the "same square cell twice" degenerate pair is out of scope.

    Cross-confirmed numerically by ciphering/cas/14_playfair.gp. *)

(** ** Coordinates and the [+1 / -1 mod 5] shifts

    A coordinate is a residue [< 5]; a position is a residue [< 25]; a digraph is a pair of
    positions.  We work on positions and lift to letters through the square bijection. *)

Definition coord (x : nat) : Prop := x < 5.
Definition position (x : nat) : Prop := x < 25.

Definition row (p : nat) : nat := p / 5.
Definition col (p : nat) : nat := p mod 5.
Definition mk (r c : nat) : nat := 5 * r + c.

Definition sright (x : nat) : nat := (x + 1) mod 5.   (** shift right/down: [+1 mod 5] *)
Definition sleft  (x : nat) : nat := (x + 4) mod 5.   (** its inverse: [-1 mod 5 = +4 mod 5] *)

(** The row/col decomposition is a bijection with [mk] on in-range coordinates. *)
Lemma mk_row : forall r c, r < 5 -> c < 5 -> row (mk r c) = r.
Proof.
  intros r c Hr Hc. unfold row, mk.
  replace (5 * r + c) with (r * 5 + c) by lia.
  rewrite Nat.div_add_l by lia. rewrite (Nat.div_small c 5) by lia. lia.
Qed.

Lemma mk_col : forall r c, r < 5 -> c < 5 -> col (mk r c) = c.
Proof.
  intros r c Hr Hc. unfold col, mk.
  replace (5 * r + c) with (c + r * 5) by lia.
  rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Hc.
Qed.

Lemma row_col_mk : forall p, position p -> mk (row p) (col p) = p.
Proof. intros p Hp. unfold mk, row, col. symmetry. apply Nat.div_mod_eq. Qed.

Lemma row_lt : forall p, position p -> row p < 5.
Proof. intros p Hp. unfold row, position in *. apply Nat.Div0.div_lt_upper_bound. lia. Qed.

Lemma col_lt : forall p, col p < 5.
Proof. intro p. unfold col. apply Nat.mod_upper_bound. lia. Qed.

Lemma mk_position : forall r c, r < 5 -> c < 5 -> position (mk r c).
Proof. intros r c Hr Hc. unfold position, mk. lia. Qed.

Lemma sright_lt : forall x, sright x < 5.
Proof. intro x. unfold sright. apply Nat.mod_upper_bound. lia. Qed.

Lemma sleft_lt : forall x, sleft x < 5.
Proof. intro x. unfold sleft. apply Nat.mod_upper_bound. lia. Qed.

(** [sleft] inverts [sright] on a coordinate: [( x+1 ) - 1 = x  (mod 5)]. *)
Lemma sleft_sright : forall x, coord x -> sleft (sright x) = x.
Proof.
  intros x Hx. unfold sleft, sright, coord in *.
  rewrite Nat.Div0.add_mod_idemp_l.
  replace (x + 1 + 4) with (x + 1 * 5) by lia.
  rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Hx.
Qed.

(** ** The digraph transform on POSITIONS

    Given two positions, the encryption step chooses a rule by the row/column relation.  We express
    each rule on the [(row, col)] decompositions and recombine with [mk].  [digraph_enc] is the
    encryption step; [digraph_dec] the decryption step (right/down shift becomes left/up, rectangle
    swap unchanged). *)

(* The transform on a pair of positions [(a, b)]. *)
Definition dg_enc (a b : nat) : nat * nat :=
  let ra := row a in let ca := col a in
  let rb := row b in let cb := col b in
  if Nat.eqb ra rb
  then (mk ra (sright ca), mk rb (sright cb))          (* same row: cols +1 *)
  else if Nat.eqb ca cb
       then (mk (sright ra) ca, mk (sright rb) cb)      (* same col: rows +1 *)
       else (mk ra cb, mk rb ca).                       (* rectangle: swap cols *)

Definition dg_dec (a b : nat) : nat * nat :=
  let ra := row a in let ca := col a in
  let rb := row b in let cb := col b in
  if Nat.eqb ra rb
  then (mk ra (sleft ca), mk rb (sleft cb))             (* same row: cols -1 *)
  else if Nat.eqb ca cb
       then (mk (sleft ra) ca, mk (sleft rb) cb)         (* same col: rows -1 *)
       else (mk ra cb, mk rb ca).                        (* rectangle: swap cols (self-inverse) *)

(** A prepared digraph: two in-range positions at DISTINCT cells (distinct letters). *)
Definition prepared (a b : nat) : Prop := position a /\ position b /\ a <> b.

(** Encryption output is a pair of positions (both in range). *)
Lemma dg_enc_positions :
  forall a b, position a -> position b ->
    position (fst (dg_enc a b)) /\ position (snd (dg_enc a b)).
Proof.
  intros a b Ha Hb. unfold dg_enc.
  destruct (Nat.eqb (row a) (row b));
    [| destruct (Nat.eqb (col a) (col b))];
    simpl; split; apply mk_position;
    try apply row_lt; try apply col_lt; try apply sright_lt; assumption.
Qed.

(** ** Correctness of the POSITION transform: decrypt inverts encrypt on a prepared digraph *)

Theorem dg_roundtrip :
  forall a b, prepared a b ->
    let (c, d) := dg_enc a b in dg_dec c d = (a, b).
Proof.
  intros a b [Ha [Hb Hab]].
  (* bounds on the four coordinates, used repeatedly to discharge [mk_row]/[mk_col] premises *)
  assert (Hra : row a < 5) by (apply row_lt; exact Ha).
  assert (Hrb : row b < 5) by (apply row_lt; exact Hb).
  assert (Hca : col a < 5) by apply col_lt.
  assert (Hcb : col b < 5) by apply col_lt.
  unfold dg_enc.
  destruct (Nat.eqb (row a) (row b)) eqn:Hrow.
  - (* same row: outputs (ra, ca+1), (rb, cb+1); decrypt is same-row, cols shift back *)
    apply Nat.eqb_eq in Hrow.
    unfold dg_dec.
    rewrite (mk_row (row a) (sright (col a))) by (assumption || apply sright_lt).
    rewrite (mk_row (row b) (sright (col b))) by (assumption || apply sright_lt).
    rewrite (mk_col (row a) (sright (col a))) by (assumption || apply sright_lt).
    rewrite (mk_col (row b) (sright (col b))) by (assumption || apply sright_lt).
    (* the row-equality test on decrypt: [row a =? row b] is [true] *)
    replace (Nat.eqb (row a) (row b)) with true by (symmetry; apply Nat.eqb_eq; exact Hrow).
    rewrite !sleft_sright by (unfold coord; assumption).
    rewrite !row_col_mk by assumption. reflexivity.
  - apply Nat.eqb_neq in Hrow.
    destruct (Nat.eqb (col a) (col b)) eqn:Hcol.
    + (* same col: outputs (ra+1, ca), (rb+1, cb); decrypt is same-col, rows shift back *)
      apply Nat.eqb_eq in Hcol.
      unfold dg_dec.
      rewrite (mk_row (sright (row a)) (col a)) by (assumption || apply sright_lt).
      rewrite (mk_row (sright (row b)) (col b)) by (assumption || apply sright_lt).
      rewrite (mk_col (sright (row a)) (col a)) by (assumption || apply sright_lt).
      rewrite (mk_col (sright (row b)) (col b)) by (assumption || apply sright_lt).
      (* decrypt's row-equality test is [sright (row a) =? sright (row b)].  If TRUE, then
         [row a = row b] (by [sleft_sright]) and with [col a = col b] we get [a = b] — impossible.
         So it is FALSE and we fall through to the column-equality test, which is TRUE. *)
      destruct (Nat.eqb (sright (row a)) (sright (row b))) eqn:Ht.
      * exfalso. apply Nat.eqb_eq in Ht.
        assert (Hrr : row a = row b).
        { rewrite <- (sleft_sright (row a) Hra), <- (sleft_sright (row b) Hrb), Ht. reflexivity. }
        apply Hab.
        rewrite <- (row_col_mk a Ha), <- (row_col_mk b Hb), Hrr, Hcol. reflexivity.
      * replace (Nat.eqb (col a) (col b)) with true by (symmetry; apply Nat.eqb_eq; exact Hcol).
        rewrite !sleft_sright by (unfold coord; assumption).
        rewrite !row_col_mk by assumption. reflexivity.
    + (* rectangle: outputs (ra, cb), (rb, ca); decrypt swaps cols back (self-inverse) *)
      apply Nat.eqb_neq in Hcol.
      unfold dg_dec.
      rewrite (mk_row (row a) (col b)) by assumption.
      rewrite (mk_row (row b) (col a)) by assumption.
      rewrite (mk_col (row a) (col b)) by assumption.
      rewrite (mk_col (row b) (col a)) by assumption.
      (* decrypt's row test [row a =? row b] is FALSE, col test [col b =? col a] is FALSE *)
      replace (Nat.eqb (row a) (row b)) with false by (symmetry; apply Nat.eqb_neq; exact Hrow).
      replace (Nat.eqb (col b) (col a)) with false
        by (symmetry; apply Nat.eqb_neq; intro Hc; apply Hcol; symmetry; exact Hc).
      rewrite !row_col_mk by assumption. reflexivity.
Qed.

(** ** The rectangle rule is an INVOLUTION; the shifts are NOT

    The rectangle swap [(ra,cb),(rb,ca)] applied twice returns the input — it is its own inverse.
    The row/column shifts are NOT involutions: [+1] then [+1] is [+2 mod 5 <> id], so they invert by
    the OPPOSITE shift ([-1]) instead.  These two facts are what [dg_dec] encodes. *)

(** Rectangle case (distinct rows AND distinct cols) is a self-inverse: encrypting twice = id. *)
Theorem rectangle_involution :
  forall a b, position a -> position b ->
    row a <> row b -> col a <> col b ->
    dg_enc (fst (dg_enc a b)) (snd (dg_enc a b)) = (a, b).
Proof.
  intros a b Ha Hb Hr Hc.
  assert (Hra : row a < 5) by (apply row_lt; exact Ha).
  assert (Hrbb : row b < 5) by (apply row_lt; exact Hb).
  assert (Hca : col a < 5) by apply col_lt.
  assert (Hcbb : col b < 5) by apply col_lt.
  assert (Hrb : Nat.eqb (row a) (row b) = false) by (apply Nat.eqb_neq; exact Hr).
  assert (Hcb : Nat.eqb (col a) (col b) = false) by (apply Nat.eqb_neq; exact Hc).
  (* reduce the INNER [dg_enc a b] first: it is the rectangle branch, giving [(ra,cb),(rb,ca)] *)
  assert (Hinner : dg_enc a b = (mk (row a) (col b), mk (row b) (col a))).
  { unfold dg_enc. rewrite Hrb, Hcb. reflexivity. }
  rewrite Hinner. cbn [fst snd].
  (* now the OUTER [dg_enc (mk ra cb) (mk rb ca)] *)
  unfold dg_enc.
  rewrite (mk_row (row a) (col b)) by assumption.
  rewrite (mk_row (row b) (col a)) by assumption.
  rewrite (mk_col (row a) (col b)) by assumption.
  rewrite (mk_col (row b) (col a)) by assumption.
  (* outputs (ra,cb),(rb,ca): rows ra,rb distinct; cols cb,ca distinct -> rectangle again *)
  rewrite Hrb.
  replace (Nat.eqb (col b) (col a)) with false
    by (symmetry; apply Nat.eqb_neq; intro He; apply Hc; symmetry; exact He).
  rewrite !row_col_mk by assumption. reflexivity.
Qed.

(** The [+1 mod 5] coordinate shift is NOT an involution: applied twice it is [+2], not the
    identity, on some coordinate (e.g. [sright (sright 0) = 2 <> 0]).  So the shift rules genuinely
    need the opposite shift to invert — they are not self-inverse like the rectangle. *)
Theorem sright_not_involution : sright (sright 0) <> 0.
Proof. unfold sright. simpl. discriminate. Qed.

(** ** Lifting to LETTERS through the keyed square, then to a LIST of digraphs

    A keyed square is the bijection pair [(sq, pos)]: [sq p] is the letter at position [p], [pos l]
    the position of letter [l], mutually inverse on range.  A letter-digraph [(x, y)] is enciphered
    by looking up both positions, running [dg_enc], and reading the letters back off the square. *)

Section KeyedSquare.
  Variable sq  : nat -> nat.     (** position -> letter *)
  Variable pos : nat -> nat.     (** letter   -> position *)
  Hypothesis Hsq_range  : forall p, position p -> position (sq p).
  Hypothesis Hpos_range : forall l, position l -> position (pos l).
  Hypothesis Hpos_sq    : forall l, position l -> sq (pos l) = l.   (** sq o pos = id *)
  Hypothesis Hsq_pos    : forall p, position p -> pos (sq p) = p.   (** pos o sq = id *)

  (** Encipher a letter-digraph: positions -> [dg_enc] -> letters. *)
  Definition play_enc (x y : nat) : nat * nat :=
    let (c, d) := dg_enc (pos x) (pos y) in (sq c, sq d).
  Definition play_dec (x y : nat) : nat * nat :=
    let (c, d) := dg_dec (pos x) (pos y) in (sq c, sq d).

  (** A prepared LETTER-digraph: both letters in range and DISTINCT (distinct positions). *)
  Definition lprepared (x y : nat) : Prop := position x /\ position y /\ x <> y.

  (** Distinct in-range letters have distinct positions — [pos] is injective on range. *)
  Lemma pos_injective :
    forall x y, position x -> position y -> x <> y -> pos x <> pos y.
  Proof.
    intros x y Hx Hy Hxy Heq. apply Hxy.
    rewrite <- (Hpos_sq x Hx), <- (Hpos_sq y Hy), Heq. reflexivity.
  Qed.

  (** Correctness at the letter-digraph level. *)
  Theorem play_digraph_roundtrip :
    forall x y, lprepared x y ->
      let (c, d) := play_enc x y in play_dec c d = (x, y).
  Proof.
    intros x y [Hx [Hy Hxy]].
    unfold play_enc.
    assert (Hprep : prepared (pos x) (pos y)).
    { split; [apply Hpos_range; exact Hx |].
      split; [apply Hpos_range; exact Hy |].
      apply pos_injective; assumption. }
    pose proof (dg_roundtrip (pos x) (pos y) Hprep) as Hrt.
    destruct (dg_enc (pos x) (pos y)) as [c d] eqn:Hde.
    (* c, d are positions *)
    pose proof (dg_enc_positions (pos x) (pos y) (Hpos_range x Hx) (Hpos_range y Hy)) as Hcd.
    rewrite Hde in Hcd. simpl in Hcd. destruct Hcd as [Hc Hd].
    unfold play_dec.
    rewrite (Hsq_pos c Hc), (Hsq_pos d Hd).
    rewrite Hrt.
    rewrite (Hpos_sq x Hx), (Hpos_sq y Hy). reflexivity.
  Qed.

  (** ** Lifted to a LIST of prepared digraphs *)

  Fixpoint plist_enc (ds : list (nat * nat)) : list (nat * nat) :=
    match ds with
    | [] => []
    | (x, y) :: rest => play_enc x y :: plist_enc rest
    end.

  Fixpoint plist_dec (ds : list (nat * nat)) : list (nat * nat) :=
    match ds with
    | [] => []
    | (x, y) :: rest => play_dec x y :: plist_dec rest
    end.

  (** Every digraph in the list is prepared. *)
  Definition all_prepared (ds : list (nat * nat)) : Prop :=
    Forall (fun d => lprepared (fst d) (snd d)) ds.

  Theorem play_roundtrip :
    forall ds, all_prepared ds -> plist_dec (plist_enc ds) = ds.
  Proof.
    induction ds as [| [x y] rest IH]; intro Hall.
    - reflexivity.
    - inversion Hall as [| ? ? Hd Hrest]; subst. simpl in Hd.
      simpl. pose proof (play_digraph_roundtrip x y Hd) as Hrt.
      destruct (play_enc x y) as [c d] eqn:He.
      rewrite Hrt. rewrite (IH Hrest). reflexivity.
  Qed.

End KeyedSquare.

(** ** A concrete keyed square (keyword PLAYFAIR EXAMPLE) and a test vector

    Standard construction: write the keyword's distinct letters (I/J merged) first, then the rest of
    the alphabet.  For keyword PLAYFAIREXAMPLE (I/J merged) the square, row-major, is

        P L A Y F / I R E X M / B C D G H / K N O Q S / T U V W Z

    We use letter values A=0..Z=25 with J identified to I (so the 25 square letters are
    A..Z minus J, but we keep the value 9 = 'J' unused; letters below are the 25 present ones).
    To keep a clean [0..24] alphabet for the square we relabel the 25 present letters to [0..24] in
    ALPHABETICAL order (A=0,B=1,...,H=7,I=8,K=9,L=10,...,Z=24 — J skipped).  The square as a list of
    those 25 codes, row-major, is [sq_list] below; [sq]/[pos] read/lookup it. *)

(* Alphabet A..Z minus J relabelled 0..24:
   A0 B1 C2 D3 E4 F5 G6 H7 I8 K9 L10 M11 N12 O13 P14 Q15 R16 S17 T18 U19 V20 W21 X22 Y23 Z24 *)
(* Square row-major:  P L A Y F / I R E X M / B C D G H / K N O Q S / T U V W Z *)
Definition sq_list : list nat :=
  [ 14; 10; 0; 23; 5;    (* P L A Y F *)
    8; 16; 4; 22; 11;     (* I R E X M *)
    1; 2; 3; 6; 7;        (* B C D G H *)
    9; 12; 13; 15; 17;    (* K N O Q S *)
    18; 19; 20; 21; 24 ]. (* T U V W Z *)

Definition csq  (p : nat) : nat := nth p sq_list 0.
Definition cpos (l : nat) : nat := find_first l sq_list.

(** The two directions are mutually inverse on [0..24] — verified by [vm_compute] over the finite
    domain (both compositions equal the identity list on [seq 0 25]). *)
Theorem csq_pos_id :
  List.map (fun l => csq (cpos l)) (seq 0 25) = seq 0 25.
Proof. vm_compute. reflexivity. Qed.

Theorem cpos_sq_id :
  List.map (fun p => cpos (csq p)) (seq 0 25) = seq 0 25.
Proof. vm_compute. reflexivity. Qed.

(** Concrete test vector.  Digraph (H, I): with H at code 7 and I at code 8.
    On the square above, H is at position 14 = (row 2, col 4); I at position 5 = (row 1, col 0).
    Different rows, different cols -> rectangle: outputs (row2,col0)=pos10='B'=code1,
    (row1,col4)=pos9='M'=code11.  We pin the exact computed result. *)
Definition play_enc_c (x y : nat) : nat * nat :=
  let (c, d) := dg_enc (cpos x) (cpos y) in (csq c, csq d).
Definition play_dec_c (x y : nat) : nat * nat :=
  let (c, d) := dg_dec (cpos x) (cpos y) in (csq c, csq d).

Theorem playfair_test_vector : play_enc_c 7 8 = (1, 11).
Proof. vm_compute. reflexivity. Qed.

Theorem playfair_test_vector_roundtrip : play_dec_c 1 11 = (7, 8).
Proof. vm_compute. reflexivity. Qed.

(** A same-ROW digraph to exercise the shift rule: (P, A) = codes (14, 0), both in square row 0
    (P at col 0, A at col 2).  Same row -> cols +1: P->(0,1)='L'=code10, A->(0,3)='Y'=code23. *)
Theorem playfair_test_samerow : play_enc_c 14 0 = (10, 23).
Proof. vm_compute. reflexivity. Qed.

Theorem playfair_test_samerow_roundtrip : play_dec_c 10 23 = (14, 0).
Proof. vm_compute. reflexivity. Qed.

(** A same-COLUMN digraph: (P, I) = codes (14, 8), both in square col 0 (P row 0, I row 1).
    Same col -> rows +1: P->(1,0)='I'=code8, I->(2,0)='B'=code1. *)
Theorem playfair_test_samecol : play_enc_c 14 8 = (8, 1).
Proof. vm_compute. reflexivity. Qed.

Theorem playfair_test_samecol_roundtrip : play_dec_c 8 1 = (14, 8).
Proof. vm_compute. reflexivity. Qed.
