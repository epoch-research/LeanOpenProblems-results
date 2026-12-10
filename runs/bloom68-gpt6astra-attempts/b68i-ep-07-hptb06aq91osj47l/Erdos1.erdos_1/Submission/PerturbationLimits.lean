import Submission.FlowDefs

/-!
# The leading coefficient of the affine maximal minors

At a fixed integer offset, the normalized minors at dyadic parameters converge
to those of the original matrix.  Column conservation identifies their absolute
values with the positive lower-block determinant.
-/

set_option backward.isDefEq.respectTransparency false

namespace ErdosFlow

open Matrix Filter
open scoped BigOperators Topology

/-- Column conservation makes all unsigned maximal minors equal in absolute value. -/
theorem abs_minor_eq_lower_det {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hcol : ∀ j, ∑ i, C i j = 0) (hdet : 0 ≤ (lowerBlock C).det)
    (i : Fin (n + 1)) :
    |(C.submatrix i.succAbove id).det| = (lowerBlock C).det := by
  have hsum : ∑ i, C i = 0 := by
    ext j
    simpa only [Finset.sum_apply, Pi.zero_apply] using hcol j
  have h := congrArg abs
    (Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det C hsum i 0)
  simpa only [lowerBlock, Fin.val_zero, Nat.cast_zero, sub_zero, Units.smul_def, smul_eq_mul,
    abs_mul, Int.abs_negOnePow, one_mul, Fin.succAbove_zero,
    abs_of_nonneg (show 0 ≤ (C.submatrix Fin.succ id).det from hdet)] using h

/-- The sign in the cofactor convention does not affect absolute values. -/
theorem abs_normal_eq_abs_minor {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (i : Fin (n + 1)) :
    |normal C i| = |(C.submatrix i.succAbove id).det| := by
  simp [normal, abs_mul, abs_pow]

/-- The real matrix in which the dyadic leading scale has been removed. -/
def perturbationScaled {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ) (x : ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => (C i j : ℝ) + x * ((L : ℝ) * (C i j : ℝ) + (F i j : ℝ))

/-- Every minor of the scaled matrix is continuous in the reciprocal parameter. -/
theorem continuous_abs_perturbationScaled_minor {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ) (i : Fin (n + 1)) :
    Continuous (fun x : ℝ => |((perturbationScaled C F L x).submatrix i.succAbove id).det|) := by
  apply Continuous.abs
  apply Continuous.matrix_det
  apply Continuous.matrix_submatrix
  apply continuous_matrix
  intro j k
  dsimp [perturbationScaled]
  fun_prop

/-- At reciprocal parameter zero the absolute minor is the lower determinant. -/
theorem abs_perturbationScaled_minor_zero {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ)
    (hcol : ∀ j, ∑ i, C i j = 0) (hdet : 0 ≤ (lowerBlock C).det)
    (i : Fin (n + 1)) :
    |((perturbationScaled C F L 0).submatrix i.succAbove id).det| =
      ((lowerBlock C).det : ℝ) := by
  have heq : (perturbationScaled C F L 0).submatrix i.succAbove id =
      (Int.castRingHom ℝ).mapMatrix (C.submatrix i.succAbove id) := by
    ext j k
    simp [perturbationScaled]
  rw [heq, ← RingHom.map_det]
  change |((C.submatrix i.succAbove id).det : ℝ)| = ((lowerBlock C).det : ℝ)
  exact_mod_cast abs_minor_eq_lower_det C hcol hdet i

/-- All scaled minors converge simultaneously, since there are only finitely many. -/
theorem eventually_abs_perturbationScaled_minor_lt {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ)
    (hcol : ∀ j, ∑ i, C i j = 0) (hdet : 0 ≤ (lowerBlock C).det)
    (b : ℝ) (hb : ((lowerBlock C).det : ℝ) < b) :
    ∀ᶠ k : ℕ in atTop, ∀ i : Fin (n + 1),
      |((perturbationScaled C F L ((1 / 2 : ℝ) ^ k)).submatrix i.succAbove id).det| < b := by
  apply Filter.eventually_all.mpr
  intro i
  have hlim := (continuous_abs_perturbationScaled_minor C F L i).continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))
  rw [abs_perturbationScaled_minor_zero C F L hcol hdet i] at hlim
  exact hlim.eventually_lt_const hb

/-- An exact factorization at dyadic integral parameters. -/
theorem perturbationScaled_dyadic {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ) (k : ℕ) :
    (perturb C F ((2 : ℤ) ^ k + L)).map (fun z : ℤ => (z : ℝ)) =
      (2 : ℝ) ^ k • perturbationScaled C F L ((1 / 2 : ℝ) ^ k) := by
  have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  ext i j
  simp only [perturb, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, perturbationScaled]
  rw [mul_add, ← mul_assoc, hpow, one_mul]
  ring

/-- The exact absolute cofactor scale before taking a limit. -/
theorem natAbs_normal_perturb_dyadic {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ) (k : ℕ) (i : Fin (n + 1)) :
    ((normal (perturb C F ((2 : ℤ) ^ k + L)) i).natAbs : ℝ) =
      (2 : ℝ) ^ (n * k) *
        |((perturbationScaled C F L ((1 / 2 : ℝ) ^ k)).submatrix i.succAbove id).det| := by
  let P := perturb C F ((2 : ℤ) ^ k + L)
  have hcast : ((P.submatrix i.succAbove id).det : ℝ) =
      ((P.map (fun z : ℤ => (z : ℝ))).submatrix i.succAbove id).det :=
    (Int.castRingHom ℝ).map_det _
  calc
    ((normal P i).natAbs : ℝ) = ((|normal P i| : ℤ) : ℝ) := by
      rw [← Int.natCast_natAbs, Int.cast_natCast]
    _ = |((P.submatrix i.succAbove id).det : ℝ)| := by
      rw [abs_normal_eq_abs_minor, Int.cast_abs]
    _ = |((P.map (fun z : ℤ => (z : ℝ))).submatrix i.succAbove id).det| := by rw [hcast]
    _ = (2 : ℝ) ^ (n * k) *
        |((perturbationScaled C F L ((1 / 2 : ℝ) ^ k)).submatrix i.succAbove id).det| := by
      dsimp [P]
      rw [perturbationScaled_dyadic]
      simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.det_smul, Fintype.card_fin,
        abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < 2 by norm_num), ← pow_mul, Nat.mul_comm k n]

/-- The quantitative coefficient bound, with the exact binary-normalization exponent. -/
theorem eventually_normal_perturb_lt {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ) (L : ℤ)
    (hcol : ∀ j, ∑ i, C i j = 0) (hdet : 0 ≤ (lowerBlock C).det)
    (c : ℝ) (hc : ((lowerBlock C).det : ℝ) / (2 : ℝ) ^ (n + 1) < c) :
    ∀ᶠ k : ℕ in atTop, ∀ i : Fin (n + 1),
      ((normal (perturb C F ((2 : ℤ) ^ k + L)) i).natAbs : ℝ) <
        c * (2 : ℝ) ^ (n * (k + 1) + 1) := by
  have hpow : (0 : ℝ) < 2 ^ (n + 1) := pow_pos (by norm_num) _
  have hb : ((lowerBlock C).det : ℝ) < c * (2 : ℝ) ^ (n + 1) :=
    (div_lt_iff₀ hpow).mp hc
  filter_upwards [eventually_abs_perturbationScaled_minor_lt C F L hcol hdet _ hb] with k hk
  intro i
  rw [natAbs_normal_perturb_dyadic]
  calc
    _ < (2 : ℝ) ^ (n * k) * (c * (2 : ℝ) ^ (n + 1)) :=
      mul_lt_mul_of_pos_left (hk i) (pow_pos (by norm_num) _)
    _ = c * (2 : ℝ) ^ (n * (k + 1) + 1) := by
      rw [show n * (k + 1) + 1 = n * k + (n + 1) by ring, pow_add]
      ring

end ErdosFlow
