import Submission.Erdos571.DualTraceMatrix
import Submission.Erdos571.DualTraceWalk

/-! The matrix cost of a vertex collision at two distinct cyclic slots. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V]

/-- Pinch at a vertex by using `A Eₓₓ A` as the symmetric insertion in
`trace_gap_le`. This also handles isolated vertices. -/
private lemma diag_product_le {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V)
    {p q k : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : p+q = 2*k) :
    (A^p) x x * (A^q) x x ≤ (A^2) x x * (A^(2*(k-1))) x x := by
  let E : Matrix V V ℝ := Matrix.single x x 1
  have hE : Eᵀ = E := by simp [E]
  let U := A * E * A
  have hU : U.IsSymm := by simp only [Matrix.IsSymm, U, Matrix.transpose_mul, hA.eq, hE, mul_assoc]
  have shift (i j : ℕ) : (U * A^i * U * A^j).trace = (A^(i+2)) x x * (A^(j+2)) x x := by
    calc _ = (A * (E * A * A^i * A * E * A * A^j)).trace := by simp only [U, mul_assoc]
         _ = (E * A^(i+2) * E * A^(j+2)).trace := (Matrix.trace_mul_comm _ _).trans (by
           simp only [show i+2 = 1+i+1 by omega, show j+2 = 1+j+1 by omega,
             pow_add, pow_one, mul_assoc])
         _ = _ := by simp [E, Matrix.single_mul_mul_single, Matrix.trace_single_mul, smul_eq_mul]
  have h := trace_gap_le hA hU (p-2) (q-2) (k-2) (by omega)
  rw [show U^2 = U * A^0 * U by simp [sq], shift, shift] at h
  simpa only [show p-2+2 = p by omega, show q-2+2 = q by omega, Nat.zero_add,
    show 2*(k-2)+2 = 2*(k-1) by omega] using h

variable (H : Host V M)

/-- The vertex-slot analogue of the marked trace estimate. -/
theorem vertex_trace_le {D : ℝ} (hD : ∀ v, (H.G.degree v : ℝ) ≤ D)
    {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : p+q = 2*k) :
    (∑ x, ((adjM H)^p) x x * ((adjM H)^q) x x) ≤ D * W H (k-1) := by
  let A := adjM H
  have hA : A.IsSymm := adjM_isSymm H
  have hdeg (x : V) : (A^2) x x = H.G.degree x := by
    rw [sq]; exact H.G.adjMatrix_mul_self_apply_self x
  have hpos (x : V) : 0 ≤ (A^(2*(k-1))) x x := by
    rw [two_mul, pow_add, Matrix.mul_apply]
    apply sum_nonneg; intro y _; rw [(hA.pow (k-1)).apply x y]; exact mul_self_nonneg _
  calc
    _ ≤ ∑ x, (A^2) x x * (A^(2*(k-1))) x x := by
      apply sum_le_sum; intro x _
      by_cases h : p = 1 ∨ q = 1
      · have h₁ : A x x = 0 := by simp [A, adjM]
        have hn : 0 ≤ (A^2) x x := by rw [hdeg]; positivity
        rcases h with rfl|rfl <;> simpa only [← show A = adjM H from rfl, pow_one, h₁, zero_mul, mul_zero]
          using mul_nonneg hn (hpos x)
      · exact diag_product_le hA x (by omega) (by omega) hs
    _ ≤ ∑ x, D * (A^(2*(k-1))) x x := sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right ((hdeg x).le.trans (hD x)) (hpos x)
    _ = _ := by rw [← mul_sum]; rfl

end
end E571Work.Dual
