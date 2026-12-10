import Submission.Erdos571.DualTraceRows

/-! The row bound on `S` also bounds its actual Euclidean operator norm. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
variable {V M : Type} [Fintype V]

/-- Finite symmetric Schur test with nonnegative entries. -/
private lemma schur_l2 {S : Matrix V V ℝ} (hs : S.IsSymm) (hn : ∀ x y, 0 ≤ S x y)
    {C : ℝ} (hC : 0 ≤ C) (hr : ∀ x, ∑ y, S x y ≤ C) : ‖S‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hC; intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simp only [mul_pow, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  let v : V → ℝ := u.ofLp
  have hpt (x : V) : (S *ᵥ v) x ^ 2 ≤ C * ∑ y, S x y * v y^2 := by
    have hsum := sum_nonneg (s := univ) fun y _ ↦ mul_nonneg (hn x y) (sq_nonneg (v y))
    calc _ ≤ (∑ y, S x y) * ∑ y, S x y * v y^2 :=
           sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun y _ ↦ hn x y)
             (fun y _ ↦ mul_nonneg (hn x y) (sq_nonneg _)) (fun y _ ↦ by dsimp; apply le_of_eq; ring)
         _ ≤ _ := mul_le_mul_of_nonneg_right (hr x) hsum
  have hcol (y : V) : ∑ x, S x y ≤ C := by simpa only [hs.apply y _] using hr y
  change (∑ x, (S *ᵥ v) x ^ 2) ≤ C^2 * ∑ y, v y^2
  calc
    _ ≤ ∑ x, C * ∑ y, S x y * v y^2 := sum_le_sum fun x _ ↦ hpt x
    _ = C * ∑ y, (∑ x, S x y) * v y^2 := by rw [← mul_sum, sum_comm]; simp only [sum_mul]
    _ ≤ C * ∑ y, C * v y^2 := mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)) hC
    _ = _ := by rw [← mul_sum, sq, mul_assoc]

/-- The `L²` (not entrywise) operator norm bound of §1. Nonnegativity of the
numerical upper degree bound matters for this statement when `V` is empty. -/
theorem markSquare_opNorm_le [Fintype M] (H : Host V M) {b B : ℕ} {D : ℝ}
    (hb : Bounded H b B) (hD₀ : 0 ≤ D) (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) :
    ‖markSquare H‖ ≤ (b:ℝ)*B*D := schur_l2 (markSquare_isSymm H) (markSquare_nonneg H)
      (by positivity) (markSquare_row_le H hb hD)

end
end E571Work.Dual
