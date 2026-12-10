import Submission.Proof66.Research.Multiquad

/-!
# Two-root integer multiplication matrices

After choosing square roots in a coefficient ring, evaluating the image under
a slope matrix `A` amounts to multiplying the old evaluation by `amp*rᵢ*rⱼ`.
The integer matrix itself does not depend on the chosen evaluation.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Research.RootOrder

open scoped Matrix symmDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integer matrix multiplying an array by `amp * rᵢ * rⱼ`, where `rᵢ² = cᵢ`. -/
def slopeMatrix (c : ι → ℤ) (amp : ℤ) (i j : ι) : Matrix (Finset ι) (Finset ι) ℤ :=
  amp • ((mulTab c (basisVec ℤ {i})) * (mulTab c (basisVec ℤ {j})))

omit [DecidableEq ι] in
/-- Evaluation and integer scaling commute. -/
theorem mulEval_zsmul {S : Type*} [CommRing S] (f : ℤ →+* S) (r : ι → S)
    (m : ℤ) (x : Finset ι → ℤ) : mulEval f r (m • x) = f m * mulEval f r x := by
  simp only [mulEval, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, map_mul, Finset.mul_sum, mul_assoc]

/-- Every evaluation at a choice of roots is a left eigenvector of the same integer matrix,
with eigenvalue `amp * r i * r j` under that evaluation. -/
theorem mulEval_slopeMatrix {S : Type*} [CommRing S] (f : ℤ →+* S) (c : ι → ℤ)
    (r : ι → S) (hr : ∀ i, r i ^ 2 = f (c i)) (amp : ℤ) (i j : ι) (x : Finset ι → ℤ) :
    mulEval f r ((slopeMatrix c amp i j).mulVec x) = f amp * r i * r j * mulEval f r x := by
  rw [slopeMatrix, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mulEval_zsmul,
    mulEval_mulVec f c r hr, mulEval_mulVec f c r hr]
  simp [mul_assoc]

end Erdos66Research.RootOrder
