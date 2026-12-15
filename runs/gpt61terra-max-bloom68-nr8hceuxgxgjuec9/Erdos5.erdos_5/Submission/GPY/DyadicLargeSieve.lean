import Submission.GPY.DyadicConvolution
import Submission.GPY.VaughanFinite

/-!
# Dyadic convolution means from the maximal bilinear sieve

A finite convolution character prefix is split exactly into dyadic blocks.
Taking maxima, summing over primitive characters, and applying the verified
maximal product-cutoff large sieve gives an unconditional upper bound by an
explicit sum of block energy expressions.  The coefficient estimates and
optimization are separate.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.DyadicLargeSieve

open GPY.DyadicConvolution GPY.MaximalBilinearSieve GPY.BilinearLargeSieve
open GPY.VaughanFinite GPY.CharacterFamily

/-- Maximum of one dyadic block over all endpoints through `T`. -/
noncomputable def dyadicMax (q T j : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℝ :=
  productCutoffMax q (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1 T
    (fun i => (f (2 ^ j + i.val) : ℂ))
    (fun n => (g (1 + n.val) : ℂ)) χ

theorem dyadicCharacterSum_le_max (q T j y : ℕ) (hy : y ≤ T)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖dyadicCharacterSum q T j y f g χ‖ ≤ dyadicMax q T j f g χ := by
  unfold dyadicCharacterSum dyadicMax productCutoffMax
  exact Finset.le_sup' (fun n => ‖productCutoffSum q (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1 n
    (fun i => (f (2 ^ j + i.val) : ℂ)) (fun k => (g (1 + k.val) : ℂ)) χ‖)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy⟩)

theorem dyadicMax_nonneg (q T j : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : 0 ≤ dyadicMax q T j f g χ := by
  exact (norm_nonneg (dyadicCharacterSum q T j 0 f g χ)).trans
    (dyadicCharacterSum_le_max q T j 0 (Nat.zero_le T) f g χ)

/-- Maximal convolution character sum bounded by the sum of the block
maxima. -/
theorem arithmeticMax_convolution_le_dyadic (T q : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) :
    arithmeticMax T q (f * g) χ ≤
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), dyadicMax q T j f g χ := by
  apply arithmeticMax_le
  intro y hy
  rw [convolution_characterSum_dyadic q T y hy f g χ]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), ‖dyadicCharacterSum q T j y f g χ‖ :=
      norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun j hj => dyadicCharacterSum_le_max q T j y hy f g χ)

/-- Weighted primitive-character mean of one dyadic block. -/
noncomputable def dyadicMean (T Q j : ℕ) (f g : ArithmeticFunction ℝ) : ℝ :=
  ∑ qc ∈ family Q, weight qc * dyadicMax qc.1 T j f g qc.2

/-- Split the full maximal mean into maximal block means. -/
theorem arithmeticMean_convolution_le_dyadic (T Q : ℕ) (f g : ArithmeticFunction ℝ) :
    arithmeticMean T Q (f * g) ≤
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), dyadicMean T Q j f g := by
  unfold arithmeticMean dyadicMean
  calc
    _ ≤ ∑ qc ∈ family Q, weight qc *
        (∑ j ∈ Finset.Icc 0 (Nat.log 2 T), dyadicMax qc.1 T j f g qc.2) := by
      exact Finset.sum_le_sum (fun qc hqc => mul_le_mul_of_nonneg_left
        (arithmeticMax_convolution_le_dyadic T qc.1 f g qc.2) (weight_nonneg qc))
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Explicit large-sieve majorant for a single dyadic block. -/
noncomputable def dyadicSieveBound (T Q j : ℕ) (f g : ArithmeticFunction ℝ) : ℝ :=
  let M := 2 ^ j
  let N := T / M
  (1 + 2 * (1 + Real.log (GPY.LogProductEncoding.period (productBox M N M 1) : ℝ))) *
    (Real.sqrt (sieveConstant Q M * (∑ i : Fin M, ‖(f (M + i.val) : ℂ)‖ ^ 2)) *
      Real.sqrt (sieveConstant Q N * (∑ n : Fin N, ‖(g (1 + n.val) : ℂ)‖ ^ 2)))

/-- The unconditional maximal product-cutoff sieve bounds each dyadic
block mean. -/
theorem dyadicMean_le_sieve (T Q j : ℕ) (hQ : 0 < Q)
    (f g : ArithmeticFunction ℝ) :
    dyadicMean T Q j f g ≤ dyadicSieveBound T Q j f g := by
  unfold dyadicMean dyadicMax dyadicSieveBound
  exact maximal_bilinear_large_sieve Q (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1 T hQ
    (Nat.two_pow_pos j) le_rfl _ _

/-- The primitive-character maximal mean of any convolution is bounded by
an explicit sum of dyadic large-sieve energy expressions. -/
theorem arithmeticMean_convolution_le_sieve (T Q : ℕ) (hQ : 0 < Q)
    (f g : ArithmeticFunction ℝ) :
    arithmeticMean T Q (f * g) ≤
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), dyadicSieveBound T Q j f g := by
  exact (arithmeticMean_convolution_le_dyadic T Q f g).trans
    (Finset.sum_le_sum (fun j hj => dyadicMean_le_sieve T Q j hQ f g))

#print axioms dyadicCharacterSum_le_max
#print axioms arithmeticMax_convolution_le_dyadic
#print axioms arithmeticMean_convolution_le_dyadic
#print axioms dyadicMean_le_sieve
#print axioms arithmeticMean_convolution_le_sieve

end GPY.DyadicLargeSieve
