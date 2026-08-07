From Stdlib Require Import ZArith List Lia.
Import ListNotations.

Require Import RocqProofs.DifferentialCryptanalysis.
Require Import Ciphering.Glacis.

Open Scope Z_scope.

(** * DiffCryptDemo: concrete DDT / differential-uniformity and linear-proxy instances

    Cipher-specific instantiation of [RocqProofs.DifferentialCryptanalysis] for the ciphering
    corpus' actual S-boxes.  The generic framework proves the qualitative facts (affine => DU = m,
    the even-modulus x^2 collapse, the row-sum partition); here we PIN concrete numbers by
    [vm_compute], so a nonlinear S-box's differential/linear resistance is a machine-checked value.

    Cross-confirmed by ciphering/cas/38_ddt.gp, which recomputes each number independently in
    PARI/GP (and reproduces the DU(x^2 mod 26) = 26 even-modulus collapse the framework proves).

    Concrete findings (all [vm_compute]-checked below; lower is better, [m] = fully linear):

      - Glacis' [sbox8] read as a permutation of Z/26:  DU = 5,   lin_best = 16  (< 26)
      - the keyed-lookup alphabet [kwperm] over Z/26:    DU = 10,  lin_best = 14  (< 26)
      - the diffusion permutation [p8perm] over Z/8:     DU = 4                    (< 8)

    So each genuinely nonlinear S-box beats the affine ceiling (DU = m, lin_best = m), while the
    affine map and (over an even modulus) x^2 sit exactly at the ceiling — the qualitative gap the
    framework predicts, now with numbers. *)

(** ** S-boxes as functions [Z -> Z] on residues, by table lookup. *)

(** Glacis' nonlinear keyed alphabet [sbox8] (a permutation of [0..25]) read as a map on Z/26. *)
Definition sbox8_fn (x : Z) : Z := Z.of_nat (nth (Z.to_nat (x mod 26)) sbox8 0%nat).

(** A concrete keyed-LOOKUP alphabet over Z/26 (keyword-mixed permutation; matches cas/33's [kw]). *)
Definition kwperm : list nat :=
  [2; 8; 15; 7; 4; 17; 10; 24; 0; 1; 3; 5; 6; 9; 11; 12; 13; 14; 16; 18; 19; 20; 21; 22; 23; 25]%nat.
Definition kwperm_fn (x : Z) : Z := Z.of_nat (nth (Z.to_nat (x mod 26)) kwperm 0%nat).

(** Glacis' diffusion permutation [diff8] (a permutation of [0..7]) read as a map on Z/8. *)
Definition p8perm_fn (x : Z) : Z := Z.of_nat (nth (Z.to_nat (x mod 8)) diff8 0%nat).

(** ** Differential uniformity of each S-box, pinned by [vm_compute]. *)

(** Glacis' [sbox8] over Z/26 has differential uniformity 5 — far below the affine ceiling 26. *)
Theorem sbox8_du : du 26 sbox8_fn = 5.
Proof. vm_compute. reflexivity. Qed.

(** The keyed-lookup alphabet over Z/26 has differential uniformity 10 (< 26). *)
Theorem kwperm_du : du 26 kwperm_fn = 10.
Proof. vm_compute. reflexivity. Qed.

(** The diffusion permutation over Z/8 has differential uniformity 4 (< 8). *)
Theorem p8perm_du : du 8 p8perm_fn = 4.
Proof. vm_compute. reflexivity. Qed.

(** Each is strictly below its modulus — the concrete [has_du_below] witnesses (nonlinearity buys
    genuine, if partial, differential resistance, unlike the affine / even-modulus-x^2 ceilings). *)
Theorem sbox8_has_du_below  : has_du_below 26 sbox8_fn.
Proof. unfold has_du_below. rewrite sbox8_du. lia. Qed.
Theorem kwperm_has_du_below : has_du_below 26 kwperm_fn.
Proof. unfold has_du_below. rewrite kwperm_du. lia. Qed.
Theorem p8perm_has_du_below : has_du_below 8 p8perm_fn.
Proof. unfold has_du_below. rewrite p8perm_du. lia. Qed.

(** ** Linear proxy (affine-predictability) of each Z/26 S-box, pinned by [vm_compute].

    [lin_best] is the largest number of inputs any single linear relation predicts; [< m] means no
    linear approximation is perfect.  Both nonlinear S-boxes sit below the affine ceiling 26. *)
Theorem sbox8_lin_best  : lin_best 26 sbox8_fn = 16.
Proof. vm_compute. reflexivity. Qed.
Theorem kwperm_lin_best : lin_best 26 kwperm_fn = 14.
Proof. vm_compute. reflexivity. Qed.

(** ** The DDT row-sum, instantiated: each fixed input difference partitions the 26 inputs.
    A concrete cross-check of the general [ddt_row_sum] at [dx = 1] for [sbox8_fn]. *)
Theorem sbox8_row_sum_dx1 :
  fold_right Z.add 0 (map (fun dy => ddt_count 26 sbox8_fn 1 dy) (residues 26)) = 26.
Proof. apply (ddt_row_sum 26 ltac:(lia) sbox8_fn 1). Qed.

(** ** The even-modulus x^2 collapse, at the corpus modulus 26 (validates the framework against
    cas/33's CAS finding: DU(x^2 mod 26) = 26 despite x^2 being nonlinear).  This is [sq_du_26]
    from the library, re-exported here so the demo carries the full qualitative picture. *)
Theorem sq26_du_is_26 : du 26 (sq_sbox 26) = 26.
Proof. exact sq_du_26. Qed.
