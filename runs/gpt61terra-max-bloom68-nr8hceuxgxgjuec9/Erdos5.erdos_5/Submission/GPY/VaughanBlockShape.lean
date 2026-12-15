import Submission.GPY.VaughanDyadicBounds

/-!
# Geometric and support bounds for Vaughan blocks

The square-root expression produced by the maximal large sieve is simplified
using only elementary inequalities.  Empty dyadic blocks are identified
exactly from support of either coefficient.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.VaughanBlockShape

open GPY.DyadicConvolution GPY.DyadicLargeSieve GPY.MaximalBilinearSieve
open GPY.BilinearLargeSieve GPY.CharacterFamily

/-- The large-sieve square root for one factor is bounded by a linear
combination of its interval length and the square root of the length. -/
theorem sqrt_length_shape_le (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    Real.sqrt ((x + q ^ 2) * x) ≤ x + q * Real.sqrt x := by
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hx
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [mul_nonneg (mul_nonneg hx hq) hs]

/-- Simplification of the two large-sieve square-root factors on a block
with `M*N ≤ T`, `M ≤ D`, and `U ≤ 2M`. -/
theorem two_sqrt_shape_le (T q U D M N : ℝ)
    (hT : 0 ≤ T) (hq : 0 ≤ q) (hU : 0 < U) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMN : M * N ≤ T)
    (hMD : M ≤ D) (hUM : U ≤ 2 * M) :
    Real.sqrt ((M + q ^ 2) * M) * Real.sqrt ((N + q ^ 2) * N) ≤
      T + q ^ 2 * Real.sqrt T + q * (Real.sqrt T * Real.sqrt D) +
        2 * q * T / Real.sqrt U := by
  have hMs := Real.sqrt_nonneg M
  have hNs := Real.sqrt_nonneg N
  have hTs := Real.sqrt_nonneg T
  have hDs := Real.sqrt_nonneg D
  have hUs : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hMM := Real.mul_self_sqrt hM
  have hNN := Real.mul_self_sqrt hN
  have hMDs : Real.sqrt M ≤ Real.sqrt D := Real.sqrt_le_sqrt hMD
  have hMNroot : Real.sqrt M * Real.sqrt N ≤ Real.sqrt T := by
    rw [← Real.sqrt_mul hM]
    exact Real.sqrt_le_sqrt hMN
  have hterm1 : M * Real.sqrt N ≤ Real.sqrt T * Real.sqrt D := by
    calc
      _ = (Real.sqrt M * Real.sqrt M) * Real.sqrt N := by rw [hMM]
      _ = Real.sqrt M * (Real.sqrt M * Real.sqrt N) := by ring
      _ ≤ Real.sqrt D * Real.sqrt T := mul_le_mul hMDs hMNroot
        (mul_nonneg hMs hNs) hDs
      _ = _ := by ring
  have hUsM : Real.sqrt U ≤ 2 * Real.sqrt M := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hM]
  have hterm2 : N * Real.sqrt M ≤ 2 * T / Real.sqrt U := by
    apply (le_div_iff₀ hUs).2
    have hmul := mul_le_mul_of_nonneg_left hUsM (mul_nonneg hN hMs)
    have h2MN : 2 * (M * N) ≤ 2 * T := by linarith
    have heq : N * Real.sqrt M * (2 * Real.sqrt M) = 2 * (M * N) := by
      calc
        _ = 2 * (Real.sqrt M * Real.sqrt M) * N := by ring
        _ = _ := by rw [hMM]; ring
    nlinarith
  have hsM := sqrt_length_shape_le M q hM hq
  have hsN := sqrt_length_shape_le N q hN hq
  have hprod := mul_le_mul hsM hsN (Real.sqrt_nonneg _) (by positivity : 0 ≤ M + q * Real.sqrt M)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg _
  have hA := mul_le_mul_of_nonneg_left hterm1 hq
  have hB := mul_le_mul_of_nonneg_left hterm2 hq
  have hC := mul_le_mul_of_nonneg_left hMNroot hq2
  calc
    _ ≤ (M + q * Real.sqrt M) * (N + q * Real.sqrt N) := hprod
    _ = M * N + q * (M * Real.sqrt N) + q * (N * Real.sqrt M) +
        q ^ 2 * (Real.sqrt M * Real.sqrt N) := by ring
    _ ≤ T + q * (Real.sqrt T * Real.sqrt D) + q * (2 * T / Real.sqrt U) +
        q ^ 2 * Real.sqrt T := by linarith
    _ = _ := by ring

/-- If every left coefficient in a dyadic interval vanishes, its maximal
block contribution is zero. -/
theorem dyadicMax_eq_zero_of_left (q T j : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q)
    (hf : ∀ i : Fin (2 ^ j), f (2 ^ j + i.val) = 0) :
    dyadicMax q T j f g χ = 0 := by
  have hsum (y : ℕ) : dyadicCharacterSum q T j y f g χ = 0 := by
    unfold dyadicCharacterSum productCutoffSum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro n hn
    simp [hf i]
  apply le_antisymm
  · unfold dyadicMax productCutoffMax
    apply Finset.sup'_le
    intro y hy
    change ‖dyadicCharacterSum q T j y f g χ‖ ≤ 0
    rw [hsum y, norm_zero]
  · exact dyadicMax_nonneg q T j f g χ

/-- The analogous vanishing criterion for the right coefficient. -/
theorem dyadicMax_eq_zero_of_right (q T j : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q)
    (hg : ∀ i : Fin (T / (2 ^ j)), g (1 + i.val) = 0) :
    dyadicMax q T j f g χ = 0 := by
  have hsum (y : ℕ) : dyadicCharacterSum q T j y f g χ = 0 := by
    unfold dyadicCharacterSum productCutoffSum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro n hn
    simp [hg n]
  apply le_antisymm
  · unfold dyadicMax productCutoffMax
    apply Finset.sup'_le
    intro y hy
    change ‖dyadicCharacterSum q T j y f g χ‖ ≤ 0
    rw [hsum y, norm_zero]
  · exact dyadicMax_nonneg q T j f g χ

/-- A left coefficient supported on `[U,∞)` gives zero for a block wholly
below `U`. -/
theorem dyadicMean_eq_zero_of_small_left (T Q j U : ℕ) (f g : ArithmeticFunction ℝ)
    (hsmall : 2 * 2 ^ j ≤ U) (hf : ∀ n, n < U → f n = 0) :
    dyadicMean T Q j f g = 0 := by
  unfold dyadicMean
  apply Finset.sum_eq_zero
  intro qc hqc
  rw [dyadicMax_eq_zero_of_left qc.1 T j f g qc.2]
  · simp
  · intro i
    apply hf
    have := i.isLt
    omega

/-- A left coefficient supported at most `D` gives zero for blocks starting
above `D`. -/
theorem dyadicMean_eq_zero_of_large_left (T Q j D : ℕ) (f g : ArithmeticFunction ℝ)
    (hlarge : D < 2 ^ j) (hf : ∀ n, D < n → f n = 0) :
    dyadicMean T Q j f g = 0 := by
  unfold dyadicMean
  apply Finset.sum_eq_zero
  intro qc hqc
  rw [dyadicMax_eq_zero_of_left qc.1 T j f g qc.2]
  · simp
  · intro i
    apply hf
    omega

/-- A right coefficient supported strictly above `V` gives zero when the
right dyadic interval is contained in `[1,V]`. -/
theorem dyadicMean_eq_zero_of_small_right (T Q j V : ℕ) (f g : ArithmeticFunction ℝ)
    (hsmall : T / (2 ^ j) ≤ V) (hg : ∀ n, n ≤ V → g n = 0) :
    dyadicMean T Q j f g = 0 := by
  unfold dyadicMean
  apply Finset.sum_eq_zero
  intro qc hqc
  rw [dyadicMax_eq_zero_of_right qc.1 T j f g qc.2]
  · simp
  · intro i
    apply hg
    have := i.isLt
    omega

/-- If the block starts above `T/(V+1)`, its right interval has length at
most `V`. -/
theorem div_le_threshold_of_block_large (T j V : ℕ) (hlarge : T / (V + 1) < 2 ^ j) :
    T / (2 ^ j) ≤ V := by
  have hM : 0 < 2 ^ j := Nat.two_pow_pos j
  have hV : 0 < V + 1 := by omega
  by_contra h
  have hVN : V + 1 ≤ T / (2 ^ j) := by omega
  have hprod : (V + 1) * (2 ^ j) ≤ T :=
    (Nat.le_div_iff_mul_le hM).1 hVN
  have hdiv : 2 ^ j ≤ T / (V + 1) :=
    (Nat.le_div_iff_mul_le hV).2 (by simpa [mul_comm] using hprod)
  omega

#print axioms sqrt_length_shape_le
#print axioms two_sqrt_shape_le
#print axioms dyadicMean_eq_zero_of_small_left
#print axioms dyadicMean_eq_zero_of_large_left
#print axioms dyadicMean_eq_zero_of_small_right
#print axioms div_le_threshold_of_block_large

end GPY.VaughanBlockShape
