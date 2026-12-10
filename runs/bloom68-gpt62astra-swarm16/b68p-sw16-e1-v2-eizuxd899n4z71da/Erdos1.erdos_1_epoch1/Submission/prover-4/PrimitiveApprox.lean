import FormalConjecturesUtil
import Submission.Triangulate

/-!
# Primitive integer approximations to a rectangular rational matrix

A unimodular row operation puts a common integer numerator of the target in
upper trapezoidal form. After prepending a zero column this is strictly upper
triangular, so adding the identity to *any* integer multiple is unimodular.
Undo the row operation, move the first column to the end, and let the scale
tend to infinity along powers of two.
-/

namespace CyclicPack

open Matrix Filter
open scoped Topology

private theorem commonNumerator {r d : ℕ} (T : Matrix (Fin r) (Fin d) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ A : Matrix (Fin r) (Fin d) ℤ,
      ∀ i j, (A i j : ℚ) = D * T i j := by
  classical
  let f : Fin r × Fin d → ℕ := fun p => (T p.1 p.2).den
  let D := ∏ p, f p
  have hD : 0 < D := Finset.prod_pos fun p _ => (T p.1 p.2).den_pos
  have hdvd : ∀ i j, (T i j).den ∣ D := fun i j =>
    Finset.dvd_prod_of_mem f (Finset.mem_univ (i,j))
  choose c hc using hdvd
  refine ⟨D, hD, fun i j => (c i j : ℤ) * (T i j).num, ?_⟩
  intro i j
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [hc i j, Nat.cast_mul, mul_comm ((T i j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

private def shiftedCols {d : ℕ} (G : Matrix (Fin (d+1)) (Fin d) ℤ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun i => Fin.cons 0 (G i)

private theorem shifted_zero_of_le {d : ℕ} {G : Matrix (Fin (d+1)) (Fin d) ℤ}
    (hG : ∀ i j, j.val < i.val → G i j = 0) {i j : Fin (d+1)} (h : j ≤ i) :
    shiftedCols G i j = 0 := by
  cases j using Fin.cases with
  | zero => simp [shiftedCols]
  | succ j =>
    simp only [shiftedCols, Fin.cons_succ]
    apply hG
    change j.val + 1 ≤ i.val at h
    omega

private theorem det_shifted {d : ℕ} {G : Matrix (Fin (d+1)) (Fin d) ℤ}
    (hG : ∀ i j, j.val < i.val → G i j = 0) (k : ℤ) :
    ((1 : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) + k • shiftedCols G).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      shifted_zero_of_le hG (le_refl i), mul_zero, add_zero]
  · intro i j hij
    change j < i at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne (ne_of_gt hij),
      shifted_zero_of_le hG hij.le, mul_zero, add_zero]

private theorem primitiveApprox_of {d : ℕ}
    (tri : ∀ A : Matrix (Fin (d+1)) (Fin d) ℤ,
      ∃ U V : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, U * V = 1 ∧ V * U = 1 ∧
        ∀ i j, j.val < i.val → (U * A) i j = 0)
    (T : Matrix (Fin (d+1)) (Fin d) ℚ) :
    ∃ W : ℕ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
      (∀ l, IsUnit (W l).det) ∧ ∀ i (j : Fin d),
        Tendsto (fun l : ℕ => ((W l i j.castSucc : ℤ) : ℝ) / (2 : ℝ)^l)
          atTop (𝓝 ((T i j : ℚ) : ℝ)) := by
  classical
  obtain ⟨D, hD, A, hA⟩ := commonNumerator T
  obtain ⟨U, V, -, hVU, hG⟩ := tri A
  let G := U * A
  let k : ℕ → ℤ := fun l => (⌊(D : ℝ)⁻¹ * (2 : ℝ)^l⌋₊ : ℕ)
  let H : ℕ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
    fun l => 1 + k l • shiftedCols G
  let W : ℕ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
    fun l => (V * H l).submatrix id (finRotate (d+1))
  have hdet : ∀ l, (H l).det = 1 := fun l => det_shifted hG (k l)
  refine ⟨W, ?_, ?_⟩
  · intro l
    have hV : IsUnit V.det := IsUnit.of_mul_eq_one U.det (by rw [← det_mul, hVU, det_one])
    dsimp only [W]
    rw [det_permute', det_mul, hdet l, mul_one, Int.cast_id]
    exact (Equiv.Perm.sign (finRotate (d+1))).isUnit.mul hV
  · intro i j
    have hVGA : V * G = A := by dsimp [G]; rw [← Matrix.mul_assoc, hVU, Matrix.one_mul]
    have hcol : (V * shiftedCols G) i j.succ = A i j := by
      calc
        _ = (V * G) i j := by simp [Matrix.mul_apply, shiftedCols]
        _ = _ := congrFun (congrFun hVGA i) j
    have hentry (l : ℕ) : W l i j.castSucc = V i j.succ + k l * A i j := by
      change (V * (1 + k l • shiftedCols G)) i ((finRotate (d+1)) j.castSucc) = _
      have hrot : finRotate (d+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [hrot, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
        Matrix.smul_apply, hcol, smul_eq_mul]
    have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
    have hR : (A i j : ℝ) = (D : ℝ) * (T i j : ℝ) := by exact_mod_cast hA i j
    have hpow : Tendsto (fun l : ℕ => (2 : ℝ)^l) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hklim : Tendsto (fun l => (k l : ℝ) / (2 : ℝ)^l) atTop (𝓝 ((D : ℝ)⁻¹)) := by
      simpa [k, Function.comp_def] using
        (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr hD'.le)).comp hpow
    have hI : Tendsto (fun l : ℕ => ((2 : ℝ)^l)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    have hlim := (hI.const_mul (V i j.succ : ℝ)).add (hklim.mul_const (A i j : ℝ))
    convert hlim using 1
    · ext l
      rw [hentry]
      push_cast
      ring
    · rw [hR, mul_zero, zero_add, ← mul_assoc, inv_mul_cancel₀ hD'.ne', one_mul]

/-- The first `d` columns of dyadic rescalings of integral unimodular matrices
approximate any rational `(d+1)`-by-`d` matrix. -/
theorem primitiveApprox {d : ℕ} (T : Matrix (Fin (d+1)) (Fin d) ℚ) :
    ∃ W : ℕ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
      (∀ l, IsUnit (W l).det) ∧ ∀ i (j : Fin d),
        Tendsto (fun l : ℕ => ((W l i j.castSucc : ℤ) : ℝ) / (2 : ℝ)^l)
          atTop (𝓝 ((T i j : ℚ) : ℝ)) :=
  primitiveApprox_of (fun A => triangularize A) T

end CyclicPack
