import FormalConjecturesUtil
import Submission.DivisorBound

/-!
# Binary Quadratic Norm Identities and Basepoint Orthogonal Projections

This file establishes the elementary algebraic and divisibility lemmas for:
1. Uniform binary quadratic norm bounds (`U^2 + D * V^2 = M`) in `ℤ` and `ℕ`.
2. The 4D basepoint orthogonal matrix `H_p` (self-dual and anti-self-dual bivector decomposition)
   and its exact inversion on `S(n)`.
-/

namespace Erdos322

/-- Brahmagupta-Fibonacci identity (difference form) for general `D`. -/
theorem brahmagupta_fibonacci_sub (D u₁ v₁ u₂ v₂ : ℤ) :
    (u₁ * u₂ + D * v₁ * v₂) ^ 2 + D * (u₁ * v₂ - u₂ * v₁) ^ 2 =
      (u₁ ^ 2 + D * v₁ ^ 2) * (u₂ ^ 2 + D * v₂ ^ 2) := by
  ring

/-- Brahmagupta-Fibonacci identity (sum form) for general `D`. -/
theorem brahmagupta_fibonacci_add (D u₁ v₁ u₂ v₂ : ℤ) :
    (u₁ * u₂ - D * v₁ * v₂) ^ 2 + D * (u₁ * v₂ + u₂ * v₁) ^ 2 =
      (u₁ ^ 2 + D * v₁ ^ 2) * (u₂ ^ 2 + D * v₂ ^ 2) := by
  ring

/-- Elimination of `D` between two solutions of `u^2 + D * v^2 = M`. -/
theorem binary_quad_elim_D (D u₁ v₁ u₂ v₂ : ℤ) :
    (u₁ * v₂ - u₂ * v₁) * (u₁ * v₂ + u₂ * v₁) =
      (u₁ ^ 2 + D * v₁ ^ 2) * v₂ ^ 2 - (u₂ ^ 2 + D * v₂ ^ 2) * v₁ ^ 2 := by
  ring

/-- Elimination of `v^2` between two solutions of `u^2 + D * v^2 = M`. -/
theorem binary_quad_elim_v (D u₁ v₁ u₂ v₂ : ℤ) :
    (u₁ * u₂ + D * v₁ * v₂) * (u₁ * u₂ - D * v₁ * v₂) =
      u₁ ^ 2 * (u₂ ^ 2 + D * v₂ ^ 2) - D * v₂ ^ 2 * (u₁ ^ 2 + D * v₁ ^ 2) := by
  ring

/-- If two non-negative solutions `(u₁, v₁)` and `(u₂, v₂)` of `u^2 + D * v^2 = M` (`M > 0`, `D > 0`)
satisfy `u₁ * v₂ - u₂ * v₁ = 0`, then `(u₁, v₁) = (u₂, v₂)`. -/
theorem binary_quad_eq_of_det_zero {D M u₁ v₁ u₂ v₂ : ℤ}
    (_hD : 0 < D) (hM : 0 < M)
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂)
    (h₁ : u₁ ^ 2 + D * v₁ ^ 2 = M) (h₂ : u₂ ^ 2 + D * v₂ ^ 2 = M)
    (hdet : u₁ * v₂ - u₂ * v₁ = 0) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hv_eq : v₁ = v₂ := by
    have h_elim := binary_quad_elim_D D u₁ v₁ u₂ v₂
    rw [hdet, zero_mul, h₁, h₂, ← mul_sub] at h_elim
    have h_sq : v₂ ^ 2 - v₁ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h_elim.symm with hM0 | hsq
      · linarith
      · exact hsq
    have h_fact : (v₂ - v₁) * (v₂ + v₁) = 0 := by linarith [ sq_sub_sq v₂ v₁ ]
    rcases mul_eq_zero.mp h_fact with hsub | hadd
    · linarith
    · linarith
  subst hv_eq
  have hu_eq : u₁ = u₂ := by
    have h_usq : u₁ ^ 2 - u₂ ^ 2 = 0 := by linarith
    have h_fact : (u₁ - u₂) * (u₁ + u₂) = 0 := by linarith [ sq_sub_sq u₁ u₂ ]
    rcases mul_eq_zero.mp h_fact with hsub | hadd
    · linarith
    · linarith
  exact ⟨hu_eq, rfl⟩

/-- Key divisibility-and-positivity collapse lemma: if `M^2 ∣ D * (u₁ * v₂ - u₂ * v₁)^2` and
`u₁ * u₂ + D * v₁ * v₂ > 0`, then `(u₁, v₁) = (u₂, v₂)`. -/
theorem binary_quad_eq_of_sq_dvd {D M u₁ v₁ u₂ v₂ : ℤ}
    (hD : 0 < D) (hM : 0 < M)
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂)
    (h₁ : u₁ ^ 2 + D * v₁ ^ 2 = M) (h₂ : u₂ ^ 2 + D * v₂ ^ 2 = M)
    (hpos : 0 < u₁ * u₂ + D * v₁ * v₂)
    (hdvd : M ^ 2 ∣ D * (u₁ * v₂ - u₂ * v₁) ^ 2) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hbf := brahmagupta_fibonacci_sub D u₁ v₁ u₂ v₂
  rw [h₁, h₂, ← sq] at hbf
  have hpos_sq : 0 < (u₁ * u₂ + D * v₁ * v₂) ^ 2 := sq_pos_of_pos hpos
  have hlt : D * (u₁ * v₂ - u₂ * v₁) ^ 2 < M ^ 2 := by linarith
  have hnonneg : 0 ≤ D * (u₁ * v₂ - u₂ * v₁) ^ 2 := by positivity
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    nlinarith
  rw [hk0, mul_zero] at hk
  have hdet : u₁ * v₂ - u₂ * v₁ = 0 := by
    rcases mul_eq_zero.mp hk with hD0 | hsq0
    · linarith
    · exact sq_eq_zero_iff.mp hsq0
  exact binary_quad_eq_of_det_zero hD hM hu₁ hv₁ hu₂ hv₂ h₁ h₂ hdet

/-- 4D Basepoint Orthogonal Matrix `H_p` norm identity (self-dual bivectors). -/
theorem H_p_norm_sq (p₁ p₂ p₃ p₄ y₁ y₂ y₃ y₄ : ℤ) :
    (p₁ ^ 2 * y₁ + p₂ ^ 2 * y₂ + p₃ ^ 2 * y₃ + p₄ ^ 2 * y₄) ^ 2 +
    ((p₁ ^ 2 * y₂ - p₂ ^ 2 * y₁) - (p₃ ^ 2 * y₄ - p₄ ^ 2 * y₃)) ^ 2 +
    ((p₁ ^ 2 * y₃ - p₃ ^ 2 * y₁) + (p₂ ^ 2 * y₄ - p₄ ^ 2 * y₂)) ^ 2 +
    ((p₁ ^ 2 * y₄ - p₄ ^ 2 * y₁) - (p₂ ^ 2 * y₃ - p₃ ^ 2 * y₂)) ^ 2 =
      (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := by
  ring

/-- 4D Basepoint Orthogonal Matrix `H_p` norm identity (anti-self-dual bivectors). -/
theorem H_p_anti_norm_sq (p₁ p₂ p₃ p₄ y₁ y₂ y₃ y₄ : ℤ) :
    (p₁ ^ 2 * y₁ + p₂ ^ 2 * y₂ + p₃ ^ 2 * y₃ + p₄ ^ 2 * y₄) ^ 2 +
    ((p₁ ^ 2 * y₂ - p₂ ^ 2 * y₁) + (p₃ ^ 2 * y₄ - p₄ ^ 2 * y₃)) ^ 2 +
    ((p₁ ^ 2 * y₃ - p₃ ^ 2 * y₁) - (p₂ ^ 2 * y₄ - p₄ ^ 2 * y₂)) ^ 2 +
    ((p₁ ^ 2 * y₄ - p₄ ^ 2 * y₁) + (p₂ ^ 2 * y₃ - p₃ ^ 2 * y₂)) ^ 2 =
      (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := by
  ring

/-- Plücker identity for `2 × 4` determinants. -/
theorem plucker_identity (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ) :
    (a₁ * b₂ - a₂ * b₁) * (a₃ * b₄ - a₄ * b₃) -
    (a₁ * b₃ - a₃ * b₁) * (a₂ * b₄ - a₄ * b₂) +
    (a₁ * b₄ - a₄ * b₁) * (a₂ * b₃ - a₃ * b₂) = 0 := by
  ring

/-- Exact inversion of `H_p` for the first coordinate `y₁`. -/
theorem H_p_inv_1 (p₁ p₂ p₃ p₄ y₁ y₂ y₃ y₄ : ℤ) :
    let U₀ := p₁ ^ 2 * y₁ + p₂ ^ 2 * y₂ + p₃ ^ 2 * y₃ + p₄ ^ 2 * y₄
    let I₁ := (p₁ ^ 2 * y₂ - p₂ ^ 2 * y₁) - (p₃ ^ 2 * y₄ - p₄ ^ 2 * y₃)
    let I₂ := (p₁ ^ 2 * y₃ - p₃ ^ 2 * y₁) + (p₂ ^ 2 * y₄ - p₄ ^ 2 * y₂)
    let I₃ := (p₁ ^ 2 * y₄ - p₄ ^ 2 * y₁) - (p₂ ^ 2 * y₃ - p₃ ^ 2 * y₂)
    p₁ ^ 2 * U₀ - p₂ ^ 2 * I₁ - p₃ ^ 2 * I₂ - p₄ ^ 2 * I₃ =
      (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * y₁ := by
  dsimp only
  ring

/-- Exact inversion of `H_p` for the second coordinate `y₂`. -/
theorem H_p_inv_2 (p₁ p₂ p₃ p₄ y₁ y₂ y₃ y₄ : ℤ) :
    let U₀ := p₁ ^ 2 * y₁ + p₂ ^ 2 * y₂ + p₃ ^ 2 * y₃ + p₄ ^ 2 * y₄
    let I₁ := (p₁ ^ 2 * y₂ - p₂ ^ 2 * y₁) - (p₃ ^ 2 * y₄ - p₄ ^ 2 * y₃)
    let I₂ := (p₁ ^ 2 * y₃ - p₃ ^ 2 * y₁) + (p₂ ^ 2 * y₄ - p₄ ^ 2 * y₂)
    let I₃ := (p₁ ^ 2 * y₄ - p₄ ^ 2 * y₁) - (p₂ ^ 2 * y₃ - p₃ ^ 2 * y₂)
    p₂ ^ 2 * U₀ + p₁ ^ 2 * I₁ - p₄ ^ 2 * I₂ + p₃ ^ 2 * I₃ =
      (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * y₂ := by
  dsimp only
  ring

/-- Exact inversion of `H_p` for the third coordinate `y₃`. -/
theorem H_p_inv_3 (p₁ p₂ p₃ p₄ y₁ y₂ y₃ y₄ : ℤ) :
    let U₀ := p₁ ^ 2 * y₁ + p₂ ^ 2 * y₂ + p₃ ^ 2 * y₃ + p₄ ^ 2 * y₄
    let I₁ := (p₁ ^ 2 * y₂ - p₂ ^ 2 * y₁) - (p₃ ^ 2 * y₄ - p₄ ^ 2 * y₃)
    let I₂ := (p₁ ^ 2 * y₃ - p₃ ^ 2 * y₁) + (p₂ ^ 2 * y₄ - p₄ ^ 2 * y₂)
    let I₃ := (p₁ ^ 2 * y₄ - p₄ ^ 2 * y₁) - (p₂ ^ 2 * y₃ - p₃ ^ 2 * y₂)
    p₃ ^ 2 * U₀ + p₄ ^ 2 * I₁ + p₁ ^ 2 * I₂ - p₂ ^ 2 * I₃ =
      (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * y₃ := by
  dsimp only
  ring

/-- Exact inversion of `H_p` for the fourth coordinate `y₄`. -/
theorem H_p_inv_4 (p₁ p₂ p₃ p₄ y₁ y₂ y₃ y₄ : ℤ) :
    let U₀ := p₁ ^ 2 * y₁ + p₂ ^ 2 * y₂ + p₃ ^ 2 * y₃ + p₄ ^ 2 * y₄
    let I₁ := (p₁ ^ 2 * y₂ - p₂ ^ 2 * y₁) - (p₃ ^ 2 * y₄ - p₄ ^ 2 * y₃)
    let I₂ := (p₁ ^ 2 * y₃ - p₃ ^ 2 * y₁) + (p₂ ^ 2 * y₄ - p₄ ^ 2 * y₂)
    let I₃ := (p₁ ^ 2 * y₄ - p₄ ^ 2 * y₁) - (p₂ ^ 2 * y₃ - p₃ ^ 2 * y₂)
    p₄ ^ 2 * U₀ - p₃ ^ 2 * I₁ + p₂ ^ 2 * I₂ + p₁ ^ 2 * I₃ =
      (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * y₄ := by
  dsimp only
  ring

/-- Hyperplane collapse identity: on `x₁ + x₂ = x₃`, the sum of four fourth powers reduces
to a binary quadratic norm `(x₄^2)^2 + 2 * (x₁^2 + x₁ * x₂ + x₂^2)^2`. -/
theorem hyperplane_collapse_identity (x₁ x₂ x₄ : ℤ) :
    x₁ ^ 4 + x₂ ^ 4 + (x₁ + x₂) ^ 4 + x₄ ^ 4 =
      (x₄ ^ 2) ^ 2 + 2 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) ^ 2 := by
  ring

/-- Basepoint-free 3-summand `ℤ[√-M]` norm identity:
for `M = x₁^4 + x₂^4 + x₃^4`, `(x₂^2 * x₃^2)^2 + M * (x₁^2)^2 = (x₁^4 + x₂^4) * (x₁^4 + x₃^4)`. -/
theorem three_summand_norm_identity (x₁ x₂ x₃ : ℤ) :
    (x₂ ^ 2 * x₃ ^ 2) ^ 2 + (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) * (x₁ ^ 2) ^ 2 =
      (x₁ ^ 4 + x₂ ^ 4) * (x₁ ^ 4 + x₃ ^ 4) := by
  ring

/-- Factored imaginary part of `conj(γ₁(p)) * γ₁(x)` on `S₃(M)`. -/
theorem gamma_conj_im_factor (p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    p₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2 - p₂ ^ 2 * p₃ ^ 2 * x₁ ^ 2 =
      (p₁ * x₂ * x₃ - p₂ * p₃ * x₁) * (p₁ * x₂ * x₃ + p₂ * p₃ * x₁) := by
  ring

/-- Factored difference of imaginary parts `J₁(x) - J₂(x)` on `S₃(M)`. -/
theorem gamma_conj_im_diff (p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    (p₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2 - p₂ ^ 2 * p₃ ^ 2 * x₁ ^ 2) -
    (p₂ ^ 2 * x₁ ^ 2 * x₃ ^ 2 - p₁ ^ 2 * p₃ ^ 2 * x₂ ^ 2) =
      (x₃ ^ 2 + p₃ ^ 2) * (p₁ * x₂ - p₂ * x₁) * (p₁ * x₂ + p₂ * x₁) := by
  ring

/-- Factored sum of imaginary parts `J₁(x) + J₂(x)` on `S₃(M)`. -/
theorem gamma_conj_im_sum (p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    (p₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2 - p₂ ^ 2 * p₃ ^ 2 * x₁ ^ 2) +
    (p₂ ^ 2 * x₁ ^ 2 * x₃ ^ 2 - p₁ ^ 2 * p₃ ^ 2 * x₂ ^ 2) =
      (x₃ - p₃) * (x₃ + p₃) * (p₁ ^ 2 * x₂ ^ 2 + p₂ ^ 2 * x₁ ^ 2) := by
  ring

/-- Factored difference of real parts `R₁(x) - R₂(x)` on `S₃(M)`. -/
theorem gamma_conj_re_diff (M p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    (p₂ ^ 2 * p₃ ^ 2 * x₂ ^ 2 * x₃ ^ 2 + M * p₁ ^ 2 * x₁ ^ 2) -
    (p₁ ^ 2 * p₃ ^ 2 * x₁ ^ 2 * x₃ ^ 2 + M * p₂ ^ 2 * x₂ ^ 2) =
      (M - p₃ ^ 2 * x₃ ^ 2) * (p₁ * x₁ - p₂ * x₂) * (p₁ * x₁ + p₂ * x₂) := by
  ring

/-- Unified `ℤ[√-M]` catalecticant norm identity on `S₃(M)`:
`N(Γ(x)) = (M * v - w * U₀)^2 + M * (δ₁₂ * δ₂₃ * δ₃₁)^2 = (M * U₀ - w^2) * (M^2 - U₀^2)`. -/
theorem catalecticant_norm_identity (p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    let M := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4
    let w := p₁ ^ 3 * x₁ + p₂ ^ 3 * x₂ + p₃ ^ 3 * x₃
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2
    let v := p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 + p₃ * x₃ ^ 3
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₃₁ := p₃ * x₁ - p₁ * x₃
    (M * v - w * U₀) ^ 2 + M * (δ₁₂ * δ₂₃ * δ₃₁) ^ 2 -
      (M * U₀ - w ^ 2) * (M ^ 2 - U₀ ^ 2) =
      M * (p₁ ^ 2 * p₂ ^ 2 * δ₁₂ ^ 2 + p₂ ^ 2 * p₃ ^ 2 * δ₂₃ ^ 2 + p₃ ^ 2 * p₁ ^ 2 * δ₃₁ ^ 2) *
        ((x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) - M) := by
  dsimp only
  ring

/-- Depressed quartic tangent projection identity on `S₄(n)`. -/
theorem depressed_quartic_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let n := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let w := p₁ ^ 3 * x₁ + p₂ ^ 3 * x₂ + p₃ ^ 3 * x₃ + p₄ ^ 3 * x₄
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let v := p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 + p₃ * x₃ ^ 3 + p₄ * x₄ ^ 3
    let H₀ := n * U₀ - w ^ 2
    let T₀ := n ^ 2 * v - 3 * n * w * U₀ + 2 * w ^ 3
    let Λ₁ := n * x₁ - w * p₁
    let Λ₂ := n * x₂ - w * p₂
    let Λ₃ := n * x₃ - w * p₃
    let Λ₄ := n * x₄ - w * p₄
    n * (w ^ 4 + 6 * H₀ * w ^ 2 + 4 * T₀ * w) + (Λ₁ ^ 4 + Λ₂ ^ 4 + Λ₃ ^ 4 + Λ₄ ^ 4) =
      n ^ 4 * (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4) := by
  dsimp only
  ring

/-- Four-quaternion `Q₁(x)` norm identity on `S₄(n)` (the `ℤ[√-2]²` subfield norm):
`(x₁^2 - x₂^2)^2 + (x₃^2 - x₄^2)^2 + (x₁*x₂ + x₃*x₄)^2 + (x₁*x₂ - x₃*x₄)^2 = x₁^4 + x₂^4 + x₃^4 + x₄^4`. -/
theorem quaternion_Q1_norm_identity (x₁ x₂ x₃ x₄ : ℤ) :
    (x₁ ^ 2 - x₂ ^ 2) ^ 2 + (x₃ ^ 2 - x₄ ^ 2) ^ 2 +
      (x₁ * x₂ + x₃ * x₄) ^ 2 + (x₁ * x₂ - x₃ * x₄) ^ 2 =
      x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4 := by
  ring

/-- Simultaneous 2-summand norm identities over `ℤ[i]`, `ℤ[√-2]`, and `ℤ[√2]`
(the three quadratic subfields of `ℚ(ζ₈)`):
for `u₁₂ = p₁^2 * x₁^2 + p₂^2 * x₂^2`, `δ₁₂ = p₁ * x₂ - p₂ * x₁`, `s₁₂ = p₁ * x₂ + p₂ * x₁`,
`d₁₂ = p₁ * x₁ - p₂ * x₂`, `c₁₂ = p₁ * x₁ + p₂ * x₂`. -/
theorem galois_subfield_norms_identity (p₁ p₂ x₁ x₂ : ℤ) :
    let M₁₂ := p₁ ^ 4 + p₂ ^ 4
    let X₁₂ := x₁ ^ 4 + x₂ ^ 4
    let u₁₂ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let d₁₂ := p₁ * x₁ - p₂ * x₂
    let c₁₂ := p₁ * x₁ + p₂ * x₂
    M₁₂ * X₁₂ = u₁₂ ^ 2 + δ₁₂ ^ 2 * s₁₂ ^ 2 ∧
    M₁₂ * X₁₂ = (u₁₂ - δ₁₂ ^ 2) ^ 2 + 2 * δ₁₂ ^ 2 * c₁₂ ^ 2 ∧
    M₁₂ * X₁₂ = (u₁₂ + δ₁₂ ^ 2) ^ 2 - 2 * δ₁₂ ^ 2 * d₁₂ ^ 2 := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Skew-symmetric `2 × 2` minor row-norm identity on `S₄(n)`:
`2 * (J₁₂^2 + J₁₃^2 + J₁₄^2) = (n + U₀) * (x₁^2 - p₁^2)^2 + (n - U₀) * (x₁^2 + p₁^2)^2`. -/
theorem minors_row_norm_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let n := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let nx := x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let J₁₂ := p₁ ^ 2 * x₂ ^ 2 - p₂ ^ 2 * x₁ ^ 2
    let J₁₃ := p₁ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₁ ^ 2
    let J₁₄ := p₁ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₁ ^ 2
    2 * (J₁₂ ^ 2 + J₁₃ ^ 2 + J₁₄ ^ 2) -
      ((n + U₀) * (x₁ ^ 2 - p₁ ^ 2) ^ 2 + (n - U₀) * (x₁ ^ 2 + p₁ ^ 2) ^ 2) =
      2 * p₁ ^ 4 * (nx - n) := by
  dsimp only
  ring

/-- Quaternion cross-product factorization of the Vandermonde Hodge-star vector
`N(p, x) = (-δ₂₃*δ₃₄*δ₂₄, δ₁₃*δ₃₄*δ₁₄, -δ₁₂*δ₂₄*δ₁₄, δ₁₂*δ₂₃*δ₁₃)`:
`conj(A(p)) * N(p, x) = L(p, x) × I(p, x)`. -/
theorem hodge_star_quaternion_cross_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let N₀ := -δ₂₃ * δ₃₄ * δ₂₄
    let N₁ := δ₁₃ * δ₃₄ * δ₁₄
    let N₂ := -δ₁₂ * δ₂₄ * δ₁₄
    let N₃ := δ₁₂ * δ₂₃ * δ₁₃
    let L₁ := p₁ * p₂ * δ₁₂ - p₃ * p₄ * δ₃₄
    let L₂ := p₁ * p₃ * δ₁₃ + p₂ * p₄ * δ₂₄
    let L₃ := p₁ * p₄ * δ₁₄ - p₂ * p₃ * δ₂₃
    let I₁ := (p₁ ^ 2 * x₂ ^ 2 - p₂ ^ 2 * x₁ ^ 2) - (p₃ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₃ ^ 2)
    let I₂ := (p₁ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₁ ^ 2) + (p₂ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₂ ^ 2)
    let I₃ := (p₁ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₁ ^ 2) - (p₂ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₂ ^ 2)
    (p₁ ^ 2 * N₀ + p₂ ^ 2 * N₁ + p₃ ^ 2 * N₂ + p₄ ^ 2 * N₃ = 0) ∧
    (p₁ ^ 2 * N₁ - p₂ ^ 2 * N₀ - p₃ ^ 2 * N₃ + p₄ ^ 2 * N₂ = L₂ * I₃ - L₃ * I₂) ∧
    (p₁ ^ 2 * N₂ + p₂ ^ 2 * N₃ - p₃ ^ 2 * N₀ - p₄ ^ 2 * N₁ = L₃ * I₁ - L₁ * I₃) ∧
    (p₁ ^ 2 * N₃ - p₂ ^ 2 * N₂ + p₃ ^ 2 * N₁ - p₄ ^ 2 * N₀ = L₁ * I₂ - L₂ * I₁) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Four-summand catalecticant norm identity on `S₄(n)`:
`(n * v - w * U₀)^2 + n * ‖N(p, x)‖^2 = (n * U₀ - w^2) * (n^2 - U₀^2)` modulo `∑ xᵢ^4 - n`. -/
theorem four_summand_catalecticant_norm_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let n := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let nx := x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4
    let w := p₁ ^ 3 * x₁ + p₂ ^ 3 * x₂ + p₃ ^ 3 * x₃ + p₄ ^ 3 * x₄
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let v := p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 + p₃ * x₃ ^ 3 + p₄ * x₄ ^ 3
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let N_sq := (δ₂₃ * δ₃₄ * δ₂₄) ^ 2 + (δ₁₃ * δ₃₄ * δ₁₄) ^ 2 +
      (δ₁₂ * δ₂₄ * δ₁₄) ^ 2 + (δ₁₂ * δ₂₃ * δ₁₃) ^ 2
    (n * v - w * U₀) ^ 2 + n * N_sq - (n * U₀ - w ^ 2) * (n ^ 2 - U₀ ^ 2) =
      n * (p₁ ^ 2 * p₂ ^ 2 * δ₁₂ ^ 2 + p₁ ^ 2 * p₃ ^ 2 * δ₁₃ ^ 2 + p₁ ^ 2 * p₄ ^ 2 * δ₁₄ ^ 2 +
        p₂ ^ 2 * p₃ ^ 2 * δ₂₃ ^ 2 + p₂ ^ 2 * p₄ ^ 2 * δ₂₄ ^ 2 + p₃ ^ 2 * p₄ ^ 2 * δ₃₄ ^ 2) *
        (nx - n) := by
  dsimp only
  ring

/-- Hadamard-Walsh Plücker difference-of-squares identities on `S₄(n)`:
all six products `δᵢⱼ * δₖₗ` and `sᵢⱼ * sₖₗ` are differences of squares of the four Hadamard-Walsh
linear forms `W₀, W₁, W₂, W₃`. -/
theorem hadamard_walsh_plucker_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let P := p₁ * p₂ * p₃ * p₄
    let W₀ := p₂ * p₃ * p₄ * x₁ + p₁ * p₃ * p₄ * x₂ + p₁ * p₂ * p₄ * x₃ + p₁ * p₂ * p₃ * x₄
    let W₁ := -p₂ * p₃ * p₄ * x₁ - p₁ * p₃ * p₄ * x₂ + p₁ * p₂ * p₄ * x₃ + p₁ * p₂ * p₃ * x₄
    let W₂ := -p₂ * p₃ * p₄ * x₁ + p₁ * p₃ * p₄ * x₂ - p₁ * p₂ * p₄ * x₃ + p₁ * p₂ * p₃ * x₄
    let W₃ := -p₂ * p₃ * p₄ * x₁ + p₁ * p₃ * p₄ * x₂ + p₁ * p₂ * p₄ * x₃ - p₁ * p₂ * p₃ * x₄
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let s₁₃ := p₁ * x₃ + p₃ * x₁
    let s₁₄ := p₁ * x₄ + p₄ * x₁
    let s₂₃ := p₂ * x₃ + p₃ * x₂
    let s₂₄ := p₂ * x₄ + p₄ * x₂
    let s₃₄ := p₃ * x₄ + p₄ * x₃
    (W₂ ^ 2 - W₃ ^ 2 = 4 * P * δ₁₂ * δ₃₄) ∧
    (W₁ ^ 2 - W₃ ^ 2 = 4 * P * δ₁₃ * δ₂₄) ∧
    (W₁ ^ 2 - W₂ ^ 2 = 4 * P * δ₁₄ * δ₂₃) ∧
    (W₀ ^ 2 - W₁ ^ 2 = 4 * P * s₁₂ * s₃₄) ∧
    (W₀ ^ 2 - W₂ ^ 2 = 4 * P * s₁₃ * s₂₄) ∧
    (W₀ ^ 2 - W₃ ^ 2 = 4 * P * s₁₄ * s₂₃) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Eisenstein triple-Plücker norm factorization for each coordinate triple `(1, 2, 3)`:
`(p₃^2*δ₁₂^2 + p₁^2*δ₂₃^2 + p₂^2*δ₃₁^2) * (x₃^2*δ₁₂^2 + x₁^2*δ₂₃^2 + x₂^2*δ₃₁^2) =
 (p₃*x₃*δ₁₂^2 + p₁*x₁*δ₂₃^2 + p₂*x₂*δ₃₁^2)^2 + 3 * (δ₁₂ * δ₂₃ * δ₃₁)^2`. -/
theorem eisenstein_triple_delta_identity (p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₃₁ := p₃ * x₁ - p₁ * x₃
    (p₃ ^ 2 * δ₁₂ ^ 2 + p₁ ^ 2 * δ₂₃ ^ 2 + p₂ ^ 2 * δ₃₁ ^ 2) *
      (x₃ ^ 2 * δ₁₂ ^ 2 + x₁ ^ 2 * δ₂₃ ^ 2 + x₂ ^ 2 * δ₃₁ ^ 2) =
      (p₃ * x₃ * δ₁₂ ^ 2 + p₁ * x₁ * δ₂₃ ^ 2 + p₂ * x₂ * δ₃₁ ^ 2) ^ 2 +
        3 * (δ₁₂ * δ₂₃ * δ₃₁) ^ 2 := by
  dsimp only
  ring

/-- Bitangent-defect identity on `S₄(n)`:
`2 * (x₁^2 + x₁*x₂ + x₂^2)^2 + x₄^4 - (x₁^4 + x₂^4 + x₃^4 + x₄^4) = (x₁ + x₂ - x₃) * (x₁ + x₂ + x₃) * ((x₁ + x₂)^2 + x₃^2)`. -/
theorem bitangent_defect_identity (x₁ x₂ x₃ x₄ : ℤ) :
    2 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) ^ 2 + x₄ ^ 4 - (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4) =
      (x₁ + x₂ - x₃) * (x₁ + x₂ + x₃) * ((x₁ + x₂) ^ 2 + x₃ ^ 2) := by
  ring

/-- Inner product identity for `Q₁(p)` and `Q₁(x)`:
`Q₁(p) · Q₁(x) = U₀ - δ₁₂^2 - δ₃₄^2`. -/
theorem quaternion_Q1_inner_product_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    (p₁ ^ 2 - p₂ ^ 2) * (x₁ ^ 2 - x₂ ^ 2) + (p₃ ^ 2 - p₄ ^ 2) * (x₃ ^ 2 - x₄ ^ 2) +
      (p₁ * p₂ + p₃ * p₄) * (x₁ * x₂ + x₃ * x₄) + (p₁ * p₂ - p₃ * p₄) * (x₁ * x₂ - x₃ * x₄) =
      U₀ - δ₁₂ ^ 2 - δ₃₄ ^ 2 := by
  dsimp only
  ring

/-- Two-pair 4D orthogonal frame identity on `S₄(n)`:
`(n + U₀)*(u₃₄ - M₃₄)^2 + (n - U₀)*(u₃₄ + M₃₄)^2 + 2*(M₁₂*J₃₄^2 + M₃₄*J₁₂^2) - 2*M₃₄*(n^2 - U₀^2) = 2*M₁₂*M₃₄*(nx - n)`. -/
theorem two_pair_orthogonal_frame_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let n := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let nx := x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let M₁₂ := p₁ ^ 4 + p₂ ^ 4
    let M₃₄ := p₃ ^ 4 + p₄ ^ 4
    let u₃₄ := p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let J₁₂ := p₁ ^ 2 * x₂ ^ 2 - p₂ ^ 2 * x₁ ^ 2
    let J₃₄ := p₃ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₃ ^ 2
    (n + U₀) * (u₃₄ - M₃₄) ^ 2 + (n - U₀) * (u₃₄ + M₃₄) ^ 2 +
      2 * (M₁₂ * J₃₄ ^ 2 + M₃₄ * J₁₂ ^ 2) - 2 * M₃₄ * (n ^ 2 - U₀ ^ 2) =
      2 * M₁₂ * M₃₄ * (nx - n) := by
  dsimp only
  ring

/-- Action of the Hodge-dual 2-form `*J(p, x)` on the Vandermonde Hodge-star vector `N(p, x)` on `S₄(n)`:
`(*J * N)₀ + (n^2 - U₀^2)*p₁*x₁ - (n*v - w*U₀)*x₁^2 - (n*w - v*U₀)*p₁^2` is a multiple of `nx - n`. -/
theorem hodge_dual_N_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let n := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let nx := x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4
    let w := p₁ ^ 3 * x₁ + p₂ ^ 3 * x₂ + p₃ ^ 3 * x₃ + p₄ ^ 3 * x₄
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let v := p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 + p₃ * x₃ ^ 3 + p₄ * x₄ ^ 3
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let J₂₃ := p₂ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₂ ^ 2
    let J₂₄ := p₂ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₂ ^ 2
    let J₃₄ := p₃ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₃ ^ 2
    let N₁ := δ₁₃ * δ₃₄ * δ₁₄
    let N₂ := -δ₁₂ * δ₂₄ * δ₁₄
    let N₃ := δ₁₂ * δ₂₃ * δ₁₃
    (J₃₄ * N₁ - J₂₄ * N₂ + J₂₃ * N₃) +
      ((n ^ 2 - U₀ ^ 2) * (p₁ * x₁) - (n * v - w * U₀) * x₁ ^ 2 - (n * w - v * U₀) * p₁ ^ 2) =
      p₁ * (p₂ ^ 3 * δ₁₂ + p₃ ^ 3 * δ₁₃ + p₄ ^ 3 * δ₁₄) * (nx - n) := by
  dsimp only
  ring

/-- Sub-catalecticant kernel orthogonality and Gram norm decomposition for
`q₁₂ = (x₁*x₂, -s₁₂, p₁*p₂)` and `q₃₄ = (x₃*x₄, -s₃₄, p₃*p₄)` with respect to `C(p, x)`:
`q₁₂ᵀ C q₃₄ = 0`, `q₁₂ᵀ C q₁₂ = A₁₂`, `q₃₄ᵀ C q₃₄ = A₃₄`, and `‖N‖² = δ₁₂² A₁₂ + δ₃₄² A₃₄`. -/
theorem sub_catalecticant_orthogonality_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let C₀₀ := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let C₀₁ := p₁ ^ 3 * x₁ + p₂ ^ 3 * x₂ + p₃ ^ 3 * x₃ + p₄ ^ 3 * x₄
    let C₀₂ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let C₁₂ := p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 + p₃ * x₃ ^ 3 + p₄ * x₄ ^ 3
    let C₂₂ := x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let s₃₄ := p₃ * x₄ + p₄ * x₃
    let q₁₂₀ := x₁ * x₂
    let q₁₂₁ := -s₁₂
    let q₁₂₂ := p₁ * p₂
    let q₃₄₀ := x₃ * x₄
    let q₃₄₁ := -s₃₄
    let q₃₄₂ := p₃ * p₄
    let Cq₁₂₀ := C₀₀ * q₁₂₀ + C₀₁ * q₁₂₁ + C₀₂ * q₁₂₂
    let Cq₁₂₁ := C₀₁ * q₁₂₀ + C₀₂ * q₁₂₁ + C₁₂ * q₁₂₂
    let Cq₁₂₂ := C₀₂ * q₁₂₀ + C₁₂ * q₁₂₁ + C₂₂ * q₁₂₂
    let Cq₃₄₀ := C₀₀ * q₃₄₀ + C₀₁ * q₃₄₁ + C₀₂ * q₃₄₂
    let Cq₃₄₁ := C₀₁ * q₃₄₀ + C₀₂ * q₃₄₁ + C₁₂ * q₃₄₂
    let Cq₃₄₂ := C₀₂ * q₃₄₀ + C₁₂ * q₃₄₁ + C₂₂ * q₃₄₂
    let A₁₂ := δ₁₃ ^ 2 * δ₂₃ ^ 2 + δ₁₄ ^ 2 * δ₂₄ ^ 2
    let A₃₄ := δ₁₃ ^ 2 * δ₁₄ ^ 2 + δ₂₃ ^ 2 * δ₂₄ ^ 2
    let N_sq := (δ₂₃ * δ₃₄ * δ₂₄) ^ 2 + (δ₁₃ * δ₃₄ * δ₁₄) ^ 2 +
      (δ₁₂ * δ₂₄ * δ₁₄) ^ 2 + (δ₁₂ * δ₂₃ * δ₁₃) ^ 2
    (q₁₂₀ * Cq₃₄₀ + q₁₂₁ * Cq₃₄₁ + q₁₂₂ * Cq₃₄₂ = 0) ∧
    (q₁₂₀ * Cq₁₂₀ + q₁₂₁ * Cq₁₂₁ + q₁₂₂ * Cq₁₂₂ = A₁₂) ∧
    (q₃₄₀ * Cq₃₄₀ + q₃₄₁ * Cq₃₄₁ + q₃₄₂ * Cq₃₄₂ = A₃₄) ∧
    (N_sq = δ₁₂ ^ 2 * A₁₂ + δ₃₄ ^ 2 * A₃₄) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Simultaneous Gaussian integer factorizations for `R₂ = ((C * q₁₂) × (C * q₃₄))₁` and
`δ₁₂ * s₃₄ * A₁₂ ± δ₃₄ * s₁₂ * A₃₄`:
with `u₊ = δ₁₄ * δ₂₃ * (δ₁₃² + δ₂₄²)`, `v₊ = δ₁₃ * δ₂₄ * (δ₁₄² - δ₂₃²)`,
`u₋ = δ₁₄ * δ₂₃ * (δ₁₃² - δ₂₄²)`, `v₋ = δ₁₃ * δ₂₄ * (δ₁₄² + δ₂₃²)`, we have
`u₊² + v₊² = u₋² + v₋² = A₁₂ * A₃₄`,
`R₂ = u₊ * I₂ + v₊ * I₃ = u₋ * Ĩ₂ + v₋ * Ĩ₃`, and
`δ₁₂ * s₃₄ * A₁₂ + δ₃₄ * s₁₂ * A₃₄ = v₊ * I₂ - u₊ * I₃`,
`δ₁₂ * s₃₄ * A₁₂ - δ₃₄ * s₁₂ * A₃₄ = -(v₋ * Ĩ₂ - u₋ * Ĩ₃)`. -/
theorem simultaneous_R2_two_squares_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let s₃₄ := p₃ * x₄ + p₄ * x₃
    let A₁₂ := δ₁₃ ^ 2 * δ₂₃ ^ 2 + δ₁₄ ^ 2 * δ₂₄ ^ 2
    let A₃₄ := δ₁₃ ^ 2 * δ₁₄ ^ 2 + δ₂₃ ^ 2 * δ₂₄ ^ 2
    let Cq₁₂₀ := p₃ ^ 2 * δ₁₃ * δ₂₃ + p₄ ^ 2 * δ₁₄ * δ₂₄
    let Cq₁₂₂ := x₃ ^ 2 * δ₁₃ * δ₂₃ + x₄ ^ 2 * δ₁₄ * δ₂₄
    let Cq₃₄₀ := p₁ ^ 2 * δ₁₃ * δ₁₄ + p₂ ^ 2 * δ₂₃ * δ₂₄
    let Cq₃₄₂ := x₁ ^ 2 * δ₁₃ * δ₁₄ + x₂ ^ 2 * δ₂₃ * δ₂₄
    let R₂ := Cq₁₂₂ * Cq₃₄₀ - Cq₁₂₀ * Cq₃₄₂
    let I₂ := (p₁ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₁ ^ 2) + (p₂ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₂ ^ 2)
    let I₃ := (p₁ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₁ ^ 2) - (p₂ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₂ ^ 2)
    let I₂_tilde := (p₁ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₁ ^ 2) - (p₂ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₂ ^ 2)
    let I₃_tilde := (p₁ ^ 2 * x₄ ^ 2 - p₄ ^ 2 * x₁ ^ 2) + (p₂ ^ 2 * x₃ ^ 2 - p₃ ^ 2 * x₂ ^ 2)
    let u_plus := δ₁₄ * δ₂₃ * (δ₁₃ ^ 2 + δ₂₄ ^ 2)
    let v_plus := δ₁₃ * δ₂₄ * (δ₁₄ ^ 2 - δ₂₃ ^ 2)
    let u_minus := δ₁₄ * δ₂₃ * (δ₁₃ ^ 2 - δ₂₄ ^ 2)
    let v_minus := δ₁₃ * δ₂₄ * (δ₁₄ ^ 2 + δ₂₃ ^ 2)
    (u_plus ^ 2 + v_plus ^ 2 = A₁₂ * A₃₄) ∧
    (u_minus ^ 2 + v_minus ^ 2 = A₁₂ * A₃₄) ∧
    (R₂ = u_plus * I₂ + v_plus * I₃) ∧
    (δ₁₂ * s₃₄ * A₁₂ + δ₃₄ * s₁₂ * A₃₄ = v_plus * I₂ - u_plus * I₃) ∧
    (R₂ = u_minus * I₂_tilde + v_minus * I₃_tilde) ∧
    (δ₁₂ * s₃₄ * A₁₂ - δ₃₄ * s₁₂ * A₃₄ = -(v_minus * I₂_tilde - u_minus * I₃_tilde)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Self-polar diagonal triangle `U = (u₁, u₂, u₃)` and Hadamard-Walsh reconstruction of `Nᵢ * Mᵢ`:
`u₁, u₂, u₃` are pairwise orthogonal under `B(u, v) = u₀*v₂ + u₂*v₀ - 2*u₁*v₁`, and
`2 * N₀ * M₁ = -(θ₁ * u₁ + θ₂ * u₂ + θ₃ * u₃)`. -/
theorem hadamard_walsh_catalecticant_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let s₁₃ := p₁ * x₃ + p₃ * x₁
    let s₁₄ := p₁ * x₄ + p₄ * x₁
    let s₂₃ := p₂ * x₃ + p₃ * x₂
    let s₂₄ := p₂ * x₄ + p₄ * x₂
    let s₃₄ := p₃ * x₄ + p₄ * x₃
    let u₁₀ := (-s₁₂) * (p₃ * p₄) - (p₁ * p₂) * (-s₃₄)
    let u₁₁ := (p₁ * p₂) * (x₃ * x₄) - (x₁ * x₂) * (p₃ * p₄)
    let u₁₂ := (x₁ * x₂) * (-s₃₄) - (-s₁₂) * (x₃ * x₄)
    let u₂₀ := (-s₁₃) * (p₂ * p₄) - (p₁ * p₃) * (-s₂₄)
    let u₂₁ := (p₁ * p₃) * (x₂ * x₄) - (x₁ * x₃) * (p₂ * p₄)
    let u₂₂ := (x₁ * x₃) * (-s₂₄) - (-s₁₃) * (x₂ * x₄)
    let u₃₀ := (-s₁₄) * (p₂ * p₃) - (p₁ * p₄) * (-s₂₃)
    let u₃₁ := (p₁ * p₄) * (x₂ * x₃) - (x₁ * x₄) * (p₂ * p₃)
    let u₃₂ := (x₁ * x₄) * (-s₂₃) - (-s₁₄) * (x₂ * x₃)
    let θ₁ := δ₁₂ * δ₃₄
    let θ₂ := -δ₁₃ * δ₂₄
    let θ₃ := δ₁₄ * δ₂₃
    let N₀ := δ₂₃ * δ₂₄ * δ₃₄
    (u₁₀ * u₂₂ + u₁₂ * u₂₀ - 2 * u₁₁ * u₂₁ = 0) ∧
    (u₁₀ * u₃₂ + u₁₂ * u₃₀ - 2 * u₁₁ * u₃₁ = 0) ∧
    (u₂₀ * u₃₂ + u₂₂ * u₃₀ - 2 * u₂₁ * u₃₁ = 0) ∧
    (2 * N₀ * p₁ ^ 2 = -(θ₁ * u₁₀ + θ₂ * u₂₀ + θ₃ * u₃₀)) ∧
    (2 * N₀ * (p₁ * x₁) = -(θ₁ * u₁₁ + θ₂ * u₂₁ + θ₃ * u₃₁)) ∧
    (2 * N₀ * x₁ ^ 2 = -(θ₁ * u₁₂ + θ₂ * u₂₂ + θ₃ * u₃₂)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Catalecticant cofactor identity `C(p, x) * V(p, x) = cof(V(p, x))` and right quaternion
multiplication decomposition `M(p, x) * V(p, x) = Im(R_ℍ(conj(N(p, x))))` for the matrix `V(p, x)`
with rows `L(x, p)ᵀ, -I(p, x)ᵀ, L(p, x)ᵀ` and columns `v₁, v₂, v₃`. -/
theorem catalecticant_quaternion_multiplication_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let n := p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4
    let w := p₁ ^ 3 * x₁ + p₂ ^ 3 * x₂ + p₃ ^ 3 * x₃ + p₄ ^ 3 * x₄
    let U₀ := p₁ ^ 2 * x₁ ^ 2 + p₂ ^ 2 * x₂ ^ 2 + p₃ ^ 2 * x₃ ^ 2 + p₄ ^ 2 * x₄ ^ 2
    let v := p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 + p₃ * x₃ ^ 3 + p₄ * x₄ ^ 3
    let nx := x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let δ₁₃ := p₁ * x₃ - p₃ * x₁
    let δ₁₄ := p₁ * x₄ - p₄ * x₁
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₂₄ := p₂ * x₄ - p₄ * x₂
    let δ₃₄ := p₃ * x₄ - p₄ * x₃
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let s₁₃ := p₁ * x₃ + p₃ * x₁
    let s₁₄ := p₁ * x₄ + p₄ * x₁
    let s₂₃ := p₂ * x₃ + p₃ * x₂
    let s₂₄ := p₂ * x₄ + p₄ * x₂
    let s₃₄ := p₃ * x₄ + p₄ * x₃
    let Lxp₁ := x₁ * x₂ * δ₁₂ + x₃ * x₄ * δ₃₄
    let Lxp₂ := x₁ * x₃ * δ₁₃ - x₂ * x₄ * δ₂₄
    let Lxp₃ := x₁ * x₄ * δ₁₄ + x₂ * x₃ * δ₂₃
    let I₁ := δ₁₂ * s₁₂ + δ₃₄ * s₃₄
    let I₂ := δ₁₃ * s₁₃ - δ₂₄ * s₂₄
    let I₃ := δ₁₄ * s₁₄ + δ₂₃ * s₂₃
    let Lpx₁ := p₁ * p₂ * δ₁₂ + p₃ * p₄ * δ₃₄
    let Lpx₂ := p₁ * p₃ * δ₁₃ - p₂ * p₄ * δ₂₄
    let Lpx₃ := p₁ * p₄ * δ₁₄ + p₂ * p₃ * δ₂₃
    let N₀ := δ₂₃ * δ₂₄ * δ₃₄
    let N₁ := -δ₁₃ * δ₁₄ * δ₃₄
    let N₂ := δ₁₂ * δ₁₄ * δ₂₄
    let N₃ := -δ₁₂ * δ₁₃ * δ₂₃
    (n * Lxp₁ - w * I₁ + U₀ * Lpx₁ = (-I₂) * Lpx₃ - (-I₃) * Lpx₂) ∧
    (w * Lxp₁ - U₀ * I₁ + v * Lpx₁ = Lpx₂ * Lxp₃ - Lpx₃ * Lxp₂) ∧
    (U₀ * Lxp₁ - v * I₁ + nx * Lpx₁ = Lxp₂ * (-I₃) - Lxp₃ * (-I₂)) ∧
    (p₁ ^ 2 * Lxp₁ - p₁ * x₁ * I₁ + x₁ ^ 2 * Lpx₁ = -N₁) ∧
    (p₂ ^ 2 * Lxp₁ - p₂ * x₂ * I₁ + x₂ ^ 2 * Lpx₁ = N₀) ∧
    (p₃ ^ 2 * Lxp₁ - p₃ * x₃ * I₁ + x₃ ^ 2 * Lpx₁ = -N₃) ∧
    (p₄ ^ 2 * Lxp₁ - p₄ * x₄ * I₁ + x₄ ^ 2 * Lpx₁ = N₂) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Universal 2-square reduction for the Hadamard product of any two zero-sum triples
`a₁ + a₂ + a₃ = 0` and `b₁ + b₂ + b₃ = 0`:
`(a₁*b₁)^2 + (a₂*b₂)^2 + (a₃*b₃)^2 = (a₁*b₁ - a₂*b₃)^2 + (a₂*b₂ - a₁*b₃)^2`,
and its polarized 3-summand Plücker specialization `Γ₄^2 + N₃^2 = 2*(a₁^2*b₁^2 + a₂^2*b₂^2 + a₃^2*b₃^2)`. -/
theorem polarized_three_summand_delta_identity (p₁ p₂ p₃ x₁ x₂ x₃ : ℤ) :
    let δ₂₃ := p₂ * x₃ - p₃ * x₂
    let δ₃₁ := p₃ * x₁ - p₁ * x₃
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let a₁ := p₁ * δ₂₃
    let a₂ := p₂ * δ₃₁
    let a₃ := p₃ * δ₁₂
    let b₁ := x₁ * δ₂₃
    let b₂ := x₂ * δ₃₁
    let b₃ := x₃ * δ₁₂
    let Sp := a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2
    let Γ₄ := a₁ * b₁ + a₂ * b₂ + a₃ * b₃
    let Sx := b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2
    let N₃ := δ₁₂ * δ₂₃ * δ₃₁
    ((a₁ * b₁) ^ 2 + (a₂ * b₂) ^ 2 + (a₃ * b₃) ^ 2 =
      (a₁ * b₁ - a₂ * b₃) ^ 2 + (a₂ * b₂ - a₁ * b₃) ^ 2) ∧
    (Γ₄ ^ 2 + N₃ ^ 2 = 2 * ((a₁ * b₁) ^ 2 + (a₂ * b₂) ^ 2 + (a₃ * b₃) ^ 2)) ∧
    (Sp * Γ₄ = 2 * (a₁ ^ 3 * b₁ + a₂ ^ 3 * b₂ + a₃ ^ 3 * b₃)) ∧
    (Sx * Γ₄ = 2 * (a₁ * b₁ ^ 3 + a₂ * b₂ ^ 3 + a₃ * b₃ ^ 3)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Hadamard-Walsh row-discriminant identities for the rows `(aₖ, bₖ, cₖ)` of `H₀ * M(p, x)`:
`b₁^2 - a₁*c₁ = D₂ + D₃ - D₁`, `b₂^2 - a₂*c₂ = D₁ + D₃ - D₂`, `b₃^2 - a₃*c₃ = D₁ + D₂ - D₃`,
and `a₀*c₀ - b₀^2 = D₁ + D₂ + D₃`. -/
theorem hadamard_row_discriminants_identity (p₁ p₂ p₃ p₄ x₁ x₂ x₃ x₄ : ℤ) :
    let a₀ := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2
    let a₁ := p₁ ^ 2 + p₂ ^ 2 - p₃ ^ 2 - p₄ ^ 2
    let a₂ := p₁ ^ 2 - p₂ ^ 2 + p₃ ^ 2 - p₄ ^ 2
    let a₃ := p₁ ^ 2 - p₂ ^ 2 - p₃ ^ 2 + p₄ ^ 2
    let b₀ := p₁ * x₁ + p₂ * x₂ + p₃ * x₃ + p₄ * x₄
    let b₁ := p₁ * x₁ + p₂ * x₂ - p₃ * x₃ - p₄ * x₄
    let b₂ := p₁ * x₁ - p₂ * x₂ + p₃ * x₃ - p₄ * x₄
    let b₃ := p₁ * x₁ - p₂ * x₂ - p₃ * x₃ + p₄ * x₄
    let c₀ := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2
    let c₁ := x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2
    let c₂ := x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2 - x₄ ^ 2
    let c₃ := x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 + x₄ ^ 2
    let D₁ := (p₁ * x₂ - p₂ * x₁) ^ 2 + (p₃ * x₄ - p₄ * x₃) ^ 2
    let D₂ := (p₁ * x₃ - p₃ * x₁) ^ 2 + (p₂ * x₄ - p₄ * x₂) ^ 2
    let D₃ := (p₁ * x₄ - p₄ * x₁) ^ 2 + (p₂ * x₃ - p₃ * x₂) ^ 2
    (b₁ ^ 2 - a₁ * c₁ = D₂ + D₃ - D₁) ∧
    (b₂ ^ 2 - a₂ * c₂ = D₁ + D₃ - D₂) ∧
    (b₃ ^ 2 - a₃ * c₃ = D₁ + D₂ - D₃) ∧
    (a₀ * c₀ - b₀ ^ 2 = D₁ + D₂ + D₃) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Six simultaneous norm-difference factorizations for `D = (x₁^4 + x₂^4) - (p₁^4 + p₂^4)`
in `ℤ[i]`, `ℤ[√-2]`, and `ℤ[√2]`. -/
theorem six_fold_norm_difference_identity (p₁ p₂ x₁ x₂ : ℤ) :
    let D := (x₁ ^ 4 + x₂ ^ 4) - (p₁ ^ 4 + p₂ ^ 4)
    let δ₁₂ := p₁ * x₂ - p₂ * x₁
    let s₁₂ := p₁ * x₂ + p₂ * x₁
    let c₁₂ := p₁ * x₁ + p₂ * x₂
    let d₁₂ := p₁ * x₁ - p₂ * x₂
    (D ^ 2 + 4 * δ₁₂ ^ 2 * s₁₂ ^ 2 =
      ((x₁ ^ 2 - p₁ ^ 2) ^ 2 + (x₂ ^ 2 - p₂ ^ 2) ^ 2) *
      ((x₁ ^ 2 + p₁ ^ 2) ^ 2 + (x₂ ^ 2 + p₂ ^ 2) ^ 2)) ∧
    (D ^ 2 + 4 * d₁₂ ^ 2 * c₁₂ ^ 2 =
      ((x₁ ^ 2 - p₂ ^ 2) ^ 2 + (x₂ ^ 2 - p₁ ^ 2) ^ 2) *
      ((x₁ ^ 2 + p₂ ^ 2) ^ 2 + (x₂ ^ 2 + p₁ ^ 2) ^ 2)) ∧
    (D ^ 2 + 8 * δ₁₂ ^ 2 * c₁₂ ^ 2 =
      (((x₁ ^ 2 - x₂ ^ 2) - (p₁ ^ 2 - p₂ ^ 2)) ^ 2 + 2 * (x₁ * x₂ - p₁ * p₂) ^ 2) *
      (((x₁ ^ 2 - x₂ ^ 2) + (p₁ ^ 2 - p₂ ^ 2)) ^ 2 + 2 * (x₁ * x₂ + p₁ * p₂) ^ 2)) ∧
    (D ^ 2 + 8 * s₁₂ ^ 2 * d₁₂ ^ 2 =
      (((x₁ ^ 2 - x₂ ^ 2) - (p₁ ^ 2 - p₂ ^ 2)) ^ 2 + 2 * (x₁ * x₂ + p₁ * p₂) ^ 2) *
      (((x₁ ^ 2 - x₂ ^ 2) + (p₁ ^ 2 - p₂ ^ 2)) ^ 2 + 2 * (x₁ * x₂ - p₁ * p₂) ^ 2)) ∧
    (D ^ 2 - 8 * δ₁₂ ^ 2 * d₁₂ ^ 2 =
      (((x₁ ^ 2 + x₂ ^ 2) - (p₁ ^ 2 + p₂ ^ 2)) ^ 2 - 2 * (x₁ * x₂ - p₁ * p₂) ^ 2) *
      (((x₁ ^ 2 + x₂ ^ 2) + (p₁ ^ 2 + p₂ ^ 2)) ^ 2 - 2 * (x₁ * x₂ + p₁ * p₂) ^ 2)) ∧
    (D ^ 2 - 8 * s₁₂ ^ 2 * c₁₂ ^ 2 =
      (((x₁ ^ 2 + x₂ ^ 2) - (p₁ ^ 2 + p₂ ^ 2)) ^ 2 - 2 * (x₁ * x₂ + p₁ * p₂) ^ 2) *
      (((x₁ ^ 2 + x₂ ^ 2) + (p₁ ^ 2 + p₂ ^ 2)) ^ 2 - 2 * (x₁ * x₂ - p₁ * p₂) ^ 2)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Core linear valuation inequality at each prime `p` for the Uniform Binary Quadratic Bound. -/
lemma binary_quad_valuation_ineq (m d x₀ a₁ a₂ b₁ b₂ t z : ℕ)
    (h_d : min m (2 * x₀) ≤ d)
    (h_ab : t + m ≤ a₁ + b₁)
    (h_min : min a₁ b₁ ≤ t + x₀)
    (h_a_eq : min a₁ (t + m) = min a₂ (t + m))
    (h_b_eq : min b₁ (t + m) = min b₂ (t + m))
    (h_z_a : min a₁ a₂ ≤ z)
    (h_z_b : min b₁ b₂ ≤ z) :
    2 * m ≤ d + 2 * z := by
  omega

/-- If `u^2 + D * v^2 = M` and `Coprime u v`, then `Coprime v M`. -/
lemma coprime_v_of_binary_quad {D M u v : ℕ} (h : u ^ 2 + D * v ^ 2 = M) (hcop : Nat.Coprime u v) :
    Nat.Coprime v M := by
  rw [← h, show D * v ^ 2 = (D * v) * v by ring, Nat.coprime_add_mul_right_right]
  exact hcop.symm.pow_right 2

/-- Helper: if `a ∣ b` and `b ≠ 0`, then `a.factorization p ≤ b.factorization p`. -/
lemma factorization_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb h
  exact (Nat.factorization_le_iff_dvd ha hb).mpr h p

/-- Two coprime positive solutions `(u₁, v₁)` and `(u₂, v₂)` of `u^2 + D * v^2 = M` in the same
divisor/parity fiber relative to `(u₀, v₀)` satisfy `(u₁, v₁) = (u₂, v₂)`. -/
theorem binary_quad_eq_of_same_divisors
    {D M u₀ v₀ u₁ v₁ u₂ v₂ : ℕ}
    (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hu₀ : 1 ≤ u₀) (hv₀ : 1 ≤ v₀)
    (hu₁ : 1 ≤ u₁) (hv₁ : 1 ≤ v₁)
    (hu₂ : 1 ≤ u₂) (hv₂ : 1 ≤ v₂)
    (h0 : u₀ ^ 2 + D * v₀ ^ 2 = M)
    (h1 : u₁ ^ 2 + D * v₁ ^ 2 = M)
    (h2 : u₂ ^ 2 + D * v₂ ^ 2 = M)
    (hcop0 : Nat.Coprime u₀ v₀)
    (hcop1 : Nat.Coprime u₁ v₁)
    (hpar1 : v₀ % 2 = v₁ % 2)
    (hd1 : Nat.gcd (u₀ * v₁ - u₁ * v₀ : ℤ).natAbs (2 * M) =
           Nat.gcd (u₀ * v₂ - u₂ * v₀ : ℤ).natAbs (2 * M))
    (hd2 : Nat.gcd (u₀ * v₁ + u₁ * v₀) (2 * M) =
           Nat.gcd (u₀ * v₂ + u₂ * v₀) (2 * M)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h0_int : (u₀ : ℤ) ^ 2 + (D : ℤ) * (v₀ : ℤ) ^ 2 = (M : ℤ) := by exact_mod_cast h0
  have h1_int : (u₁ : ℤ) ^ 2 + (D : ℤ) * (v₁ : ℤ) ^ 2 = (M : ℤ) := by exact_mod_cast h1
  have h2_int : (u₂ : ℤ) ^ 2 + (D : ℤ) * (v₂ : ℤ) ^ 2 = (M : ℤ) := by exact_mod_cast h2
  -- First handle the case where (u₁, v₁) = (u₀, v₀) or (u₂, v₂) = (u₀, v₀)
  by_cases hA1_0 : (u₀ * v₁ - u₁ * v₀ : ℤ) = 0
  · have heq1 := binary_quad_eq_of_det_zero (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) h0_int h1_int hA1_0
    have hA2_dvd : (2 * M : ℤ) ∣ (u₀ * v₂ - u₂ * v₀ : ℤ) := by
      rw [hA1_0, Int.natAbs_zero, Nat.gcd_zero_left] at hd1
      exact Int.natCast_dvd.mpr (hd1 ▸ Nat.gcd_dvd_left _ _)
    have hsq_dvd : (M : ℤ) ^ 2 ∣ (D : ℤ) * (u₁ * v₂ - u₂ * v₁ : ℤ) ^ 2 := by
      rw [← heq1.1, ← heq1.2]
      rcases hA2_dvd with ⟨k, hk⟩
      refine ⟨(D : ℤ) * (4 * k ^ 2), ?_⟩
      rw [hk]
      ring
    have heq12 := binary_quad_eq_of_sq_dvd (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) h1_int h2_int
      (by positivity) hsq_dvd
    exact ⟨by exact_mod_cast heq12.1, by exact_mod_cast heq12.2⟩
  by_cases hA2_0 : (u₀ * v₂ - u₂ * v₀ : ℤ) = 0
  · exfalso
    rw [hA2_0, Int.natAbs_zero, Nat.gcd_zero_left] at hd1
    have hA1_dvd : (2 * M : ℤ) ∣ (u₀ * v₁ - u₁ * v₀ : ℤ) :=
      Int.natCast_dvd.mpr (hd1.symm ▸ Nat.gcd_dvd_left _ _)
    have hsq_dvd : (M : ℤ) ^ 2 ∣ (D : ℤ) * (u₀ * v₁ - u₁ * v₀ : ℤ) ^ 2 := by
      rcases hA1_dvd with ⟨k, hk⟩
      refine ⟨(D : ℤ) * (4 * k ^ 2), ?_⟩
      rw [hk]
      ring
    have heq1 := binary_quad_eq_of_sq_dvd (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) h0_int h1_int
      (by positivity) hsq_dvd
    apply hA1_0
    rw [heq1.1, heq1.2, sub_self]
  by_cases hZ_0 : (u₁ * v₂ - u₂ * v₁ : ℤ) = 0
  · have heq12 := binary_quad_eq_of_det_zero (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) h1_int h2_int hZ_0
    exact ⟨by exact_mod_cast heq12.1, by exact_mod_cast heq12.2⟩
  -- Generic case: A₁, A₂, Z are all nonzero
  let A₁ : ℕ := (u₀ * v₁ - u₁ * v₀ : ℤ).natAbs
  let A₂ : ℕ := (u₀ * v₂ - u₂ * v₀ : ℤ).natAbs
  let B₁ : ℕ := u₀ * v₁ + u₁ * v₀
  let B₂ : ℕ := u₀ * v₂ + u₂ * v₀
  let Z : ℕ := (u₁ * v₂ - u₂ * v₁ : ℤ).natAbs
  have hA₁_ne : A₁ ≠ 0 := Int.natAbs_ne_zero.mpr hA1_0
  have hA₂_ne : A₂ ≠ 0 := Int.natAbs_ne_zero.mpr hA2_0
  have hB₁_ne : B₁ ≠ 0 := by positivity
  have hB₂_ne : B₂ ≠ 0 := by positivity
  have hZ_ne : Z ≠ 0 := Int.natAbs_ne_zero.mpr hZ_0
  have hM_ne : M ≠ 0 := by omega
  have hD_ne : D ≠ 0 := by omega
  have hsq_dvd_nat : M ^ 2 ∣ D * Z ^ 2 := by
    rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity), Finsupp.le_def]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul hD_ne (pow_ne_zero 2 hZ_ne), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (M.factorization p) 0 with hm0 | hm_ne
    · rw [hm0]
      omega
    have hp_prime : p.Prime := by
      by_contra hnp
      exact hm_ne (Nat.factorization_eq_zero_of_not_prime M hnp)
    have hp_dvd_M : p ∣ M := by
      by_contra hnd
      exact hm_ne (Nat.factorization_eq_zero_of_not_dvd hnd)
    have hcop_v0 : Nat.Coprime v₀ M := coprime_v_of_binary_quad h0 hcop0
    have hcop_v1 : Nat.Coprime v₁ M := coprime_v_of_binary_quad h1 hcop1
    have hv0_p : v₀.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hp_prime.not_dvd_one (hcop_v0.gcd_eq_one ▸ Nat.dvd_gcd h hp_dvd_M)
    have hv1_p : v₁.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hp_prime.not_dvd_one (hcop_v1.gcd_eq_one ▸ Nat.dvd_gcd h hp_dvd_M)
    -- Apply binary_quad_valuation_ineq
    refine binary_quad_valuation_ineq
      (M.factorization p) (D.factorization p)
      (u₀.factorization p)
      (A₁.factorization p) (A₂.factorization p)
      (B₁.factorization p) (B₂.factorization p)
      ((2 : ℕ).factorization p) (Z.factorization p)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- h_d: min m (2 * x₀) ≤ d
      have hdvd_Dv0 : Nat.gcd M (u₀ ^ 2) ∣ D * v₀ ^ 2 := by
        have h_eq : D * v₀ ^ 2 = M - u₀ ^ 2 := by omega
        rw [h_eq]
        exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h_le := factorization_le_of_dvd (by positivity) hdvd_Dv0 p
      rw [Nat.factorization_gcd hM_ne (by positivity), Nat.factorization_pow,
        Nat.factorization_mul hD_ne (by positivity), Nat.factorization_pow] at h_le
      simp only [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hv0_p, mul_zero, add_zero] at h_le
      exact h_le
    · -- h_ab: t + m ≤ a₁ + b₁
      have hdvd_AB : (2 * M : ℤ) ∣ (u₀ * v₁ - u₁ * v₀ : ℤ) * (u₀ * v₁ + u₁ * v₀ : ℤ) := by
        have h_elim := binary_quad_elim_D (D : ℤ) u₀ v₀ u₁ v₁
        rw [h0_int, h1_int, ← mul_sub] at h_elim
        rw [h_elim, mul_comm (2 : ℤ) (M : ℤ)]
        refine mul_dvd_mul_left (M : ℤ) ?_
        have h_even : (2 : ℤ) ∣ (v₁ : ℤ) - (v₀ : ℤ) := by omega
        exact dvd_trans h_even ⟨(v₁ : ℤ) + (v₀ : ℤ), by ring⟩
      have hdvd_nat : 2 * M ∣ A₁ * B₁ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_mul] at hdvd_AB
        exact hdvd_AB
      have h_le := factorization_le_of_dvd (mul_ne_zero hA₁_ne hB₁_ne) hdvd_nat p
      rwa [Nat.factorization_mul (by omega) hM_ne, Nat.factorization_mul hA₁_ne hB₁_ne,
        Finsupp.add_apply, Finsupp.add_apply] at h_le
    · -- h_min: min a₁ b₁ ≤ t + x₀
      have hdvd_sum : (Nat.gcd A₁ B₁ : ℤ) ∣ ((2 * u₀ * v₁ : ℕ) : ℤ) := by
        have h_eq : ((2 * u₀ * v₁ : ℕ) : ℤ) = (u₀ * v₁ - u₁ * v₀ : ℤ) + (u₀ * v₁ + u₁ * v₀ : ℤ) := by
          push_cast
          ring
        rw [h_eq]
        refine dvd_add ?_ ?_
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left A₁ B₁)
        · exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A₁ B₁)
      have hdvd_nat : Nat.gcd A₁ B₁ ∣ 2 * u₀ * v₁ := Int.natCast_dvd_natCast.mp hdvd_sum
      have h_le := factorization_le_of_dvd (by positivity) hdvd_nat p
      rw [Nat.factorization_gcd hA₁_ne hB₁_ne,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by omega) (by positivity)] at h_le
      simp only [Finsupp.inf_apply, Finsupp.add_apply, hv1_p, add_zero] at h_le
      exact h_le
    · -- h_a_eq: min a₁ (t + m) = min a₂ (t + m)
      have := congr_arg (fun n : ℕ ↦ n.factorization p) hd1
      rwa [Nat.factorization_gcd hA₁_ne (by positivity),
        Nat.factorization_gcd hA₂_ne (by positivity),
        Nat.factorization_mul (by omega) hM_ne] at this
    · -- h_b_eq: min b₁ (t + m) = min b₂ (t + m)
      have := congr_arg (fun n : ℕ ↦ n.factorization p) hd2
      rwa [Nat.factorization_gcd hB₁_ne (by positivity),
        Nat.factorization_gcd hB₂_ne (by positivity),
        Nat.factorization_mul (by omega) hM_ne] at this
    · -- h_z_a: min a₁ a₂ ≤ z
      have hdvd_v0Z : (Nat.gcd A₁ A₂ : ℤ) ∣ (v₀ : ℤ) * (u₂ * v₁ - u₁ * v₂ : ℤ) := by
        have h_id : (v₀ : ℤ) * (u₂ * v₁ - u₁ * v₂ : ℤ) =
            (u₀ * v₁ - u₁ * v₀ : ℤ) * (v₂ : ℤ) - (u₀ * v₂ - u₂ * v₀ : ℤ) * (v₁ : ℤ) := by ring
        rw [h_id]
        refine dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left ?_ _)
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left A₁ A₂)
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right A₁ A₂)
      have hdvd_nat : Nat.gcd A₁ A₂ ∣ v₀ * Z := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, ← neg_sub (u₁ * v₂ : ℤ), Int.natAbs_neg] at hdvd_v0Z
        exact hdvd_v0Z
      have h_le := factorization_le_of_dvd (mul_ne_zero (by omega) hZ_ne) hdvd_nat p
      rw [Nat.factorization_gcd hA₁_ne hA₂_ne, Nat.factorization_mul (by omega) hZ_ne] at h_le
      simp only [Finsupp.inf_apply, Finsupp.add_apply, hv0_p, zero_add] at h_le
      exact h_le
    · -- h_z_b: min b₁ b₂ ≤ z
      have hdvd_v0Z : (Nat.gcd B₁ B₂ : ℤ) ∣ (v₀ : ℤ) * (u₁ * v₂ - u₂ * v₁ : ℤ) := by
        have h_id : (v₀ : ℤ) * (u₁ * v₂ - u₂ * v₁ : ℤ) =
            (u₀ * v₁ + u₁ * v₀ : ℤ) * (v₂ : ℤ) - (u₀ * v₂ + u₂ * v₀ : ℤ) * (v₁ : ℤ) := by ring
        rw [h_id]
        refine dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left ?_ _)
        · exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left B₁ B₂)
        · exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right B₁ B₂)
      have hdvd_nat : Nat.gcd B₁ B₂ ∣ v₀ * Z := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at hdvd_v0Z
        exact hdvd_v0Z
      have h_le := factorization_le_of_dvd (mul_ne_zero (by omega) hZ_ne) hdvd_nat p
      rw [Nat.factorization_gcd hB₁_ne hB₂_ne, Nat.factorization_mul (by omega) hZ_ne] at h_le
      simp only [Finsupp.inf_apply, Finsupp.add_apply, hv0_p, zero_add] at h_le
      exact h_le
  have hsq_dvd_int : (M : ℤ) ^ 2 ∣ (D : ℤ) * (u₁ * v₂ - u₂ * v₁ : ℤ) ^ 2 := by
    have hZ_sq : (Z : ℤ) ^ 2 = (u₁ * v₂ - u₂ * v₁ : ℤ) ^ 2 := Int.natAbs_sq _
    rw [← hZ_sq]
    exact_mod_cast hsq_dvd_nat
  have heq := binary_quad_eq_of_sq_dvd (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) h1_int h2_int
    (by positivity) hsq_dvd_int
  exact ⟨by exact_mod_cast heq.1, by exact_mod_cast heq.2⟩


/-- Divisibility helper for scaling a binary quadratic equation `u^2 + D * v^2 = M` by `g = gcd(u, v)`. -/
lemma binary_quad_div_gcd {D M u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (h : u ^ 2 + D * v ^ 2 = M) :
    let g := Nat.gcd u v
    1 ≤ g ∧ 1 ≤ u / g ∧ 1 ≤ v / g ∧
    Nat.Coprime (u / g) (v / g) ∧
    g ^ 2 ∣ M ∧ 1 ≤ M / g ^ 2 ∧
    (u / g) ^ 2 + D * (v / g) ^ 2 = M / g ^ 2 := by
  intro g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hu_eq : u = (u / g) * g := (Nat.div_mul_cancel hgu).symm
  have hv_eq : v = (v / g) * g := (Nat.div_mul_cancel hgv).symm
  have hu'_pos : 1 ≤ u / g := Nat.div_pos (Nat.le_of_dvd hu hgu) hg_pos
  have hv'_pos : 1 ≤ v / g := Nat.div_pos (Nat.le_of_dvd hv hgv) hg_pos
  have hcop : Nat.Coprime (u / g) (v / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have h_fact : ((u / g) ^ 2 + D * (v / g) ^ 2) * g ^ 2 = M := by
    calc ((u / g) ^ 2 + D * (v / g) ^ 2) * g ^ 2
      _ = ((u / g) * g) ^ 2 + D * ((v / g) * g) ^ 2 := by ring
      _ = u ^ 2 + D * v ^ 2 := by rw [← hu_eq, ← hv_eq]
      _ = M := h
  have hg2_dvd : g ^ 2 ∣ M := ⟨(u / g) ^ 2 + D * (v / g) ^ 2, by linarith⟩
  have h_div : (u / g) ^ 2 + D * (v / g) ^ 2 = M / g ^ 2 := by
    rw [← h_fact, Nat.mul_div_cancel _ (pow_pos hg_pos 2)]
  have hM'_pos : 1 ≤ M / g ^ 2 := by
    rw [← h_div]
    have : 0 < (u / g) ^ 2 := pow_pos hu'_pos 2
    omega
  exact ⟨hg_pos, hu'_pos, hv'_pos, hcop, hg2_dvd, hM'_pos, h_div⟩

/-- Uniform Binary Quadratic Bound: For any `D ≥ 1` and `M ≥ 1`, any finite set `S` of pairs `(u, v) ∈ ℕ × ℕ`
satisfying `u^2 + D * v^2 = M` has cardinality at most `2 + 2 * ((2 * M).divisors.card) ^ 3`. -/
theorem card_binary_quad_le (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ^ 2 + D * p.2 ^ 2 = M) :
    S.card ≤ 2 + 2 * ((2 * M).divisors.card) ^ 3 := by
  let S₀ := S.filter (fun p ↦ p.1 = 0 ∨ p.2 = 0)
  let S₁ := S.filter (fun p ↦ ¬(p.1 = 0 ∨ p.2 = 0))
  have h_part : S.card ≤ S₀.card + S₁.card := by
    have h_sub : S ⊆ S₀ ∪ S₁ := by
      intro p hp
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      tauto
    exact (Finset.card_le_card h_sub).trans (Finset.card_union_le S₀ S₁)
  -- Bound S₀: at most one point with u = 0 and at most one point with v = 0
  have hS₀_le : S₀.card ≤ 2 := by
    let S₀u := S.filter (fun p ↦ p.1 = 0)
    let S₀v := S.filter (fun p ↦ p.2 = 0)
    have h_sub : S₀ ⊆ S₀u ∪ S₀v := by
      intro p hp
      simp only [S₀, S₀u, S₀v, Finset.mem_union, Finset.mem_filter] at hp ⊢
      tauto
    have hSu_le : S₀u.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      simp only [S₀u, Finset.mem_filter] at ha hb
      have h_eq := binary_quad_eq_of_det_zero (D := D) (M := M) (u₁ := a.1) (v₁ := a.2) (u₂ := b.1) (v₂ := b.2)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast hS a ha.1) (by exact_mod_cast hS b hb.1)
        (by rw [ha.2, hb.2]; ring)
      exact Prod.ext (by exact_mod_cast h_eq.1) (by exact_mod_cast h_eq.2)
    have hSv_le : S₀v.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      simp only [S₀v, Finset.mem_filter] at ha hb
      have h_eq := binary_quad_eq_of_det_zero (D := D) (M := M) (u₁ := a.1) (v₁ := a.2) (u₂ := b.1) (v₂ := b.2)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast hS a ha.1) (by exact_mod_cast hS b hb.1)
        (by rw [ha.2, hb.2]; ring)
      exact Prod.ext (by exact_mod_cast h_eq.1) (by exact_mod_cast h_eq.2)
    calc S₀.card ≤ (S₀u ∪ S₀v).card := Finset.card_le_card h_sub
      _ ≤ S₀u.card + S₀v.card := Finset.card_union_le S₀u S₀v
      _ ≤ 1 + 1 := add_le_add hSu_le hSv_le
      _ = 2 := rfl
  -- Bound S₁ by partitioning according to (gcd(u, v), (v / gcd(u, v)) % 2)
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (Nat.gcd p.1 p.2, (p.2 / Nat.gcd p.1 p.2) % 2)
  have hf_img : S₁.image f ⊆ (2 * M).divisors ×ˢ ({0, 1} : Finset ℕ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    simp only [S₁, Finset.mem_filter, not_or] at hp
    have hu : 1 ≤ p.1 := Nat.one_le_iff_ne_zero.mpr hp.2.1
    have hv : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.mpr hp.2.2
    have h_div := binary_quad_div_gcd hu hv (hS p hp.1)
    rw [Finset.mem_product, Nat.mem_divisors]
    refine ⟨⟨?_, by omega⟩, ?_⟩
    · have hg_dvd_M : Nat.gcd p.1 p.2 ∣ M := dvd_trans (dvd_pow_self _ (by omega)) h_div.2.2.2.2.1
      exact dvd_trans hg_dvd_M (dvd_mul_left M 2)
    · simp only [f, Finset.mem_insert, Finset.mem_singleton]
      omega
  have h_fiber : ∀ y ∈ S₁.image f,
      (S₁.filter (fun p ↦ f p = y)).card ≤ ((2 * M).divisors.card) ^ 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p₀, hp₀, rfl⟩
    let F := S₁.filter (fun p ↦ f p = f p₀)
    let g := Nat.gcd p₀.1 p₀.2
    let u₀ := p₀.1 / g
    let v₀ := p₀.2 / g
    let M' := M / g ^ 2
    simp only [S₁, Finset.mem_filter, not_or] at hp₀
    have hu₀_raw : 1 ≤ p₀.1 := Nat.one_le_iff_ne_zero.mpr hp₀.2.1
    have hv₀_raw : 1 ≤ p₀.2 := Nat.one_le_iff_ne_zero.mpr hp₀.2.2
    obtain ⟨_, hu₀, hv₀, hcop₀, hg2_dvd, hM', h0_eq⟩ :=
      binary_quad_div_gcd hu₀_raw hv₀_raw (hS p₀ hp₀.1)
    let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦
      (Nat.gcd (u₀ * (p.2 / g) - (p.1 / g) * v₀ : ℤ).natAbs (2 * M'),
       Nat.gcd (u₀ * (p.2 / g) + (p.1 / g) * v₀) (2 * M'))
    have hφ_maps : ∀ p ∈ F, φ p ∈ (2 * M).divisors ×ˢ (2 * M).divisors := by
      intro p _
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      have h2M'_dvd : 2 * M' ∣ 2 * M := mul_dvd_mul_left 2 (Nat.div_dvd_of_dvd hg2_dvd)
      exact ⟨⟨dvd_trans (Nat.gcd_dvd_right _ _) h2M'_dvd, by omega⟩,
             ⟨dvd_trans (Nat.gcd_dvd_right _ _) h2M'_dvd, by omega⟩⟩
    have hφ_inj : Set.InjOn φ F := by
      intro p₁ hp₁ p₂ hp₂ hφ_eq
      simp only [Finset.mem_coe, F, S₁, Finset.mem_filter, not_or, f, φ, Prod.mk.injEq] at hp₁ hp₂ hφ_eq
      have hu₁_raw : 1 ≤ p₁.1 := Nat.one_le_iff_ne_zero.mpr hp₁.1.2.1
      have hv₁_raw : 1 ≤ p₁.2 := Nat.one_le_iff_ne_zero.mpr hp₁.1.2.2
      have hu₂_raw : 1 ≤ p₂.1 := Nat.one_le_iff_ne_zero.mpr hp₂.1.2.1
      have hv₂_raw : 1 ≤ p₂.2 := Nat.one_le_iff_ne_zero.mpr hp₂.1.2.2
      obtain ⟨_, hu₁, hv₁, hcop₁, _, _, h1_eq⟩ := binary_quad_div_gcd hu₁_raw hv₁_raw (hS p₁ hp₁.1.1)
      obtain ⟨_, hu₂, hv₂, _, _, _, h2_eq⟩ := binary_quad_div_gcd hu₂_raw hv₂_raw (hS p₂ hp₂.1.1)
      have hg₁ : p₁.1.gcd p₁.2 = g := hp₁.2.1
      have hg₂ : p₂.1.gcd p₂.2 = g := hp₂.2.1
      rw [hg₁] at hu₁ hv₁ hcop₁ h1_eq
      rw [hg₂] at hu₂ hv₂ h2_eq
      have hpar1 : v₀ % 2 = (p₁.2 / g) % 2 := by
        have := hp₁.2.2
        rw [hg₁] at this
        exact this.symm
      have heq := binary_quad_eq_of_same_divisors hD hM' hu₀ hv₀ hu₁ hv₁ hu₂ hv₂
        h0_eq h1_eq h2_eq hcop₀ hcop₁ hpar1 hφ_eq.1 hφ_eq.2
      have hp₁u : p₁.1 = (p₁.1 / g) * g := (Nat.div_mul_cancel (hg₁ ▸ Nat.gcd_dvd_left p₁.1 p₁.2)).symm
      have hp₁v : p₁.2 = (p₁.2 / g) * g := (Nat.div_mul_cancel (hg₁ ▸ Nat.gcd_dvd_right p₁.1 p₁.2)).symm
      have hp₂u : p₂.1 = (p₂.1 / g) * g := (Nat.div_mul_cancel (hg₂ ▸ Nat.gcd_dvd_left p₂.1 p₂.2)).symm
      have hp₂v : p₂.2 = (p₂.2 / g) * g := (Nat.div_mul_cancel (hg₂ ▸ Nat.gcd_dvd_right p₂.1 p₂.2)).symm
      exact Prod.ext (by rw [hp₁u, hp₂u, heq.1]) (by rw [hp₁v, hp₂v, heq.2])
    have h_card_φ := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
    rwa [Finset.card_product, ← sq] at h_card_φ
  have hS₁_le : S₁.card ≤ 2 * ((2 * M).divisors.card) ^ 3 := by
    have h_mul := Finset.card_le_mul_card_image S₁ ((2 * M).divisors.card ^ 2) h_fiber
    have h_img_card : (S₁.image f).card ≤ (2 * M).divisors.card * 2 := by
      calc (S₁.image f).card
        _ ≤ ((2 * M).divisors ×ˢ ({0, 1} : Finset ℕ)).card := Finset.card_le_card hf_img
        _ = (2 * M).divisors.card * ({0, 1} : Finset ℕ).card := Finset.card_product _ _
        _ = (2 * M).divisors.card * 2 := by rfl
    calc S₁.card
      _ ≤ (2 * M).divisors.card ^ 2 * (S₁.image f).card := h_mul
      _ ≤ (2 * M).divisors.card ^ 2 * ((2 * M).divisors.card * 2) := Nat.mul_le_mul_left _ h_img_card
      _ = 2 * ((2 * M).divisors.card) ^ 3 := by ring
  omega


/-- Since `1` and `2` both divide `2 * M` for `M ≥ 1`, `(2 * M).divisors.card ≥ 1`. -/
lemma one_le_card_divisors_two_mul {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ (2 * M).divisors.card := by
  have h1 : 1 ∈ (2 * M).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  exact Finset.card_pos.mpr ⟨1, h1⟩

/-- Signed integer version of the Uniform Binary Quadratic Bound:
For any `D ≥ 1` and `M ≥ 1`, any finite set `S : Finset (ℤ × ℤ)` of pairs `(u, v)`
satisfying `u^2 + D * v^2 = M` has cardinality at most `16 * ((2 * M).divisors.card) ^ 3`. -/
theorem card_binary_quad_int_le (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = (M : ℤ)) :
    S.card ≤ 16 * ((2 * M).divisors.card) ^ 3 := by
  let absMap : ℤ × ℤ → ℕ × ℕ := fun p ↦ (p.1.natAbs, p.2.natAbs)
  let signMap : ℤ × ℤ → (ℕ × ℕ) × (Bool × Bool) :=
    fun p ↦ (absMap p, (decide (0 ≤ p.1), decide (0 ≤ p.2)))
  let S_nat := S.image absMap
  have hS_nat : ∀ q ∈ S_nat, q.1 ^ 2 + D * q.2 ^ 2 = M := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp_eq := hS p hp
    have h_cast : ((p.1.natAbs ^ 2 + D * p.2.natAbs ^ 2 : ℕ) : ℤ) = (M : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
      exact hp_eq
    exact_mod_cast h_cast
  have hS_nat_card := card_binary_quad_le D M hD hM S_nat hS_nat
  have h_maps : ∀ p ∈ S, signMap p ∈ S_nat ×ˢ (Finset.univ : Finset (Bool × Bool)) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem absMap hp, Finset.mem_univ _⟩
  have h_inj : Set.InjOn signMap S := by
    intro p₁ _ p₂ _ heq
    simp only [signMap, absMap, Prod.mk.injEq, decide_eq_decide] at heq
    have h1 : p₁.1 = p₂.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp heq.1.1 with h | h <;> omega
    have h2 : p₁.2 = p₂.2 := by
      rcases Int.natAbs_eq_natAbs_iff.mp heq.1.2 with h | h <;> omega
    exact Prod.ext h1 h2
  have h_card := Finset.card_le_card_of_injOn signMap h_maps h_inj
  rw [Finset.card_product] at h_card
  have h_bool : (Finset.univ : Finset (Bool × Bool)).card = 4 := rfl
  rw [h_bool] at h_card
  have h_div_pos : 0 < ((2 * M).divisors.card) ^ 3 := pow_pos (one_le_card_divisors_two_mul hM) 3
  omega

/-- General Positive-Definite Binary Quadratic Form Bound:
For any integers `A, B, C : ℤ` with discriminant `D = 4 * A * C - B ^ 2 ≥ 1` and any `M₀ ≥ 1`,
any finite set `T : Finset (ℤ × ℤ)` of solutions `(Y, Z)` to `A * Y^2 + B * Y * Z + C * Z^2 = M₀`
has cardinality at most `16 * ((8 * M₀ ^ 2).divisors.card) ^ 3`, completely independent of `A, B, C`. -/
theorem card_pos_def_binary_quad_int_le (A B C : ℤ) (D M₀ : ℕ)
    (hD_eq : 4 * A * C - B ^ 2 = (D : ℤ)) (hD : 1 ≤ D) (hM₀ : 1 ≤ M₀)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ p ∈ T, A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 = (M₀ : ℤ)) :
    T.card ≤ 16 * ((8 * M₀ ^ 2).divisors.card) ^ 3 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  let Y₀ := p₀.1
  let Z₀ := p₀.2
  have hp₀_eq : A * Y₀ ^ 2 + B * Y₀ * Z₀ + C * Z₀ ^ 2 = (M₀ : ℤ) := hT p₀ hp₀
  let ψ : ℤ × ℤ → ℤ × ℤ := fun p ↦
    (2 * A * Y₀ * p.1 + B * (Y₀ * p.2 + Z₀ * p.1) + 2 * C * Z₀ * p.2,
     Y₀ * p.2 - Z₀ * p.1)
  let S := T.image ψ
  have hS : ∀ q ∈ S, q.1 ^ 2 + (D : ℤ) * q.2 ^ 2 = ((4 * M₀ ^ 2 : ℕ) : ℤ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp_eq := hT p hp
    dsimp only [ψ]
    calc (2 * A * Y₀ * p.1 + B * (Y₀ * p.2 + Z₀ * p.1) + 2 * C * Z₀ * p.2) ^ 2 +
           (D : ℤ) * (Y₀ * p.2 - Z₀ * p.1) ^ 2
      _ = (2 * A * Y₀ * p.1 + B * (Y₀ * p.2 + Z₀ * p.1) + 2 * C * Z₀ * p.2) ^ 2 +
           (4 * A * C - B ^ 2) * (Y₀ * p.2 - Z₀ * p.1) ^ 2 := by rw [← hD_eq]
      _ = 4 * (A * Y₀ ^ 2 + B * Y₀ * Z₀ + C * Z₀ ^ 2) *
           (A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2) := by ring
      _ = 4 * (M₀ : ℤ) * (M₀ : ℤ) := by rw [hp₀_eq, hp_eq]
      _ = ((4 * M₀ ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have hψ_inj : Set.InjOn ψ T := by
    intro p₁ _ p₂ _ h_eq
    simp only [ψ, Prod.mk.injEq] at h_eq
    have hY₁ : 2 * (M₀ : ℤ) * p₁.1 =
        -(2 * C * Z₀ + B * Y₀) * (Y₀ * p₁.2 - Z₀ * p₁.1) +
        Y₀ * (2 * A * Y₀ * p₁.1 + B * (Y₀ * p₁.2 + Z₀ * p₁.1) + 2 * C * Z₀ * p₁.2) := by
      rw [← hp₀_eq]; ring
    have hY₂ : 2 * (M₀ : ℤ) * p₂.1 =
        -(2 * C * Z₀ + B * Y₀) * (Y₀ * p₂.2 - Z₀ * p₂.1) +
        Y₀ * (2 * A * Y₀ * p₂.1 + B * (Y₀ * p₂.2 + Z₀ * p₂.1) + 2 * C * Z₀ * p₂.2) := by
      rw [← hp₀_eq]; ring
    have hZ₁ : 2 * (M₀ : ℤ) * p₁.2 =
        (2 * A * Y₀ + B * Z₀) * (Y₀ * p₁.2 - Z₀ * p₁.1) +
        Z₀ * (2 * A * Y₀ * p₁.1 + B * (Y₀ * p₁.2 + Z₀ * p₁.1) + 2 * C * Z₀ * p₁.2) := by
      rw [← hp₀_eq]; ring
    have hZ₂ : 2 * (M₀ : ℤ) * p₂.2 =
        (2 * A * Y₀ + B * Z₀) * (Y₀ * p₂.2 - Z₀ * p₂.1) +
        Z₀ * (2 * A * Y₀ * p₂.1 + B * (Y₀ * p₂.2 + Z₀ * p₂.1) + 2 * C * Z₀ * p₂.2) := by
      rw [← hp₀_eq]; ring
    have hM₀_pos : (0 : ℤ) < 2 * (M₀ : ℤ) := by positivity
    have hp1 : p₁.1 = p₂.1 := by
      have : 2 * (M₀ : ℤ) * p₁.1 = 2 * (M₀ : ℤ) * p₂.1 := by
        rw [hY₁, hY₂, h_eq.1, h_eq.2]
      exact mul_left_cancel₀ hM₀_pos.ne' this
    have hp2 : p₁.2 = p₂.2 := by
      have : 2 * (M₀ : ℤ) * p₁.2 = 2 * (M₀ : ℤ) * p₂.2 := by
        rw [hZ₁, hZ₂, h_eq.1, h_eq.2]
      exact mul_left_cancel₀ hM₀_pos.ne' this
    exact Prod.ext hp1 hp2
  rw [← Finset.card_image_of_injOn hψ_inj]
  have h4M₀ : 1 ≤ 4 * M₀ ^ 2 := by
    have : 0 < M₀ ^ 2 := pow_pos hM₀ 2
    omega
  have h_bound := card_binary_quad_int_le D (4 * M₀ ^ 2) hD h4M₀ S hS
  rwa [show 2 * (4 * M₀ ^ 2) = 8 * M₀ ^ 2 by ring] at h_bound

/-- Given a non-zero integer 3-vector `(b₁, b₂, b₃)`, there exist integers `(a₁, a₂, a₃)` and `(c₁, c₂, c₃)`
such that `1 ≤ a₁^2 + a₂^2 + a₃^2`, `a₁ * c₁ + a₂ * c₂ + a₃ * c₃ = 1`, and for any `(I₁, I₂, I₃)`
collinear with `(b₁, b₂, b₃)` (`Iᵢ * bⱼ = Iⱼ * bᵢ`), setting `v = c₁ * I₁ + c₂ * I₂ + c₃ * I₃`
gives `I₁ = v * a₁`, `I₂ = v * a₂`, `I₃ = v * a₃`. -/
lemma collinear_three_int_factor {b₁ b₂ b₃ : ℤ} (hb : b₁ ≠ 0 ∨ b₂ ≠ 0 ∨ b₃ ≠ 0) :
    ∃ a₁ a₂ a₃ c₁ c₂ c₃ : ℤ,
      1 ≤ a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ∧
      a₁ * c₁ + a₂ * c₂ + a₃ * c₃ = 1 ∧
      ∀ I₁ I₂ I₃ : ℤ,
        I₁ * b₂ = I₂ * b₁ → I₁ * b₃ = I₃ * b₁ → I₂ * b₃ = I₃ * b₂ →
        let v := c₁ * I₁ + c₂ * I₂ + c₃ * I₃
        I₁ = v * a₁ ∧ I₂ = v * a₂ ∧ I₃ = v * a₃ := by
  let g₂₃ : ℕ := Int.gcd b₂ b₃
  let g : ℕ := Int.gcd b₁ (g₂₃ : ℤ)
  have hg_pos : 0 < g := by
    rcases hb with h1 | h2 | h3
    · exact Int.gcd_pos_of_ne_zero_left _ h1
    · have : (g₂₃ : ℤ) ≠ 0 := by exact_mod_cast Int.gcd_pos_of_ne_zero_left b₃ h2 |>.ne'
      exact Int.gcd_pos_of_ne_zero_right _ this
    · have : (g₂₃ : ℤ) ≠ 0 := by exact_mod_cast Int.gcd_pos_of_ne_zero_right b₂ h3 |>.ne'
      exact Int.gcd_pos_of_ne_zero_right _ this
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hg_dvd_b₁ : (g : ℤ) ∣ b₁ := Int.gcd_dvd_left b₁ (g₂₃ : ℤ)
  have hg_dvd_g₂₃ : (g : ℤ) ∣ (g₂₃ : ℤ) := Int.gcd_dvd_right b₁ (g₂₃ : ℤ)
  have hg_dvd_b₂ : (g : ℤ) ∣ b₂ := dvd_trans hg_dvd_g₂₃ (Int.gcd_dvd_left b₂ b₃)
  have hg_dvd_b₃ : (g : ℤ) ∣ b₃ := dvd_trans hg_dvd_g₂₃ (Int.gcd_dvd_right b₂ b₃)
  rcases hg_dvd_b₁ with ⟨a₁, ha₁⟩
  rcases hg_dvd_b₂ with ⟨a₂, ha₂⟩
  rcases hg_dvd_b₃ with ⟨a₃, ha₃⟩
  let c₁ := Int.gcdA b₁ (g₂₃ : ℤ)
  let c₂ := Int.gcdB b₁ (g₂₃ : ℤ) * Int.gcdA b₂ b₃
  let c₃ := Int.gcdB b₁ (g₂₃ : ℤ) * Int.gcdB b₂ b₃
  have h_bezout_g : (g : ℤ) * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) = (g : ℤ) * 1 := by
    have h1 : (g : ℤ) = b₁ * Int.gcdA b₁ (g₂₃ : ℤ) + (g₂₃ : ℤ) * Int.gcdB b₁ (g₂₃ : ℤ) :=
      Int.gcd_eq_gcd_ab b₁ (g₂₃ : ℤ)
    have h2 : (g₂₃ : ℤ) = b₂ * Int.gcdA b₂ b₃ + b₃ * Int.gcdB b₂ b₃ :=
      Int.gcd_eq_gcd_ab b₂ b₃
    calc (g : ℤ) * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃)
      _ = ((g : ℤ) * a₁) * c₁ + ((g : ℤ) * a₂) * c₂ + ((g : ℤ) * a₃) * c₃ := by ring
      _ = b₁ * c₁ + b₂ * c₂ + b₃ * c₃ := by rw [← ha₁, ← ha₂, ← ha₃]
      _ = b₁ * Int.gcdA b₁ (g₂₃ : ℤ) +
            (b₂ * Int.gcdA b₂ b₃ + b₃ * Int.gcdB b₂ b₃) * Int.gcdB b₁ (g₂₃ : ℤ) := by
          dsimp [c₁, c₂, c₃]; ring
      _ = b₁ * Int.gcdA b₁ (g₂₃ : ℤ) + (g₂₃ : ℤ) * Int.gcdB b₁ (g₂₃ : ℤ) := by rw [← h2]
      _ = (g : ℤ) * 1 := by rw [← h1, mul_one]
  have h_bezout : a₁ * c₁ + a₂ * c₂ + a₃ * c₃ = 1 := mul_left_cancel₀ hg_ne h_bezout_g
  have ha_pos : 1 ≤ a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by
    by_contra h_le
    have h_zero : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
       refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
    rw [h_zero.1, h_zero.2.1, h_zero.2.2] at h_bezout
    norm_num at h_bezout
  refine ⟨a₁, a₂, a₃, c₁, c₂, c₃, ha_pos, h_bezout, ?_⟩
  intro I₁ I₂ I₃ h12 h13 h23
  have ha12 : I₁ * a₂ = I₂ * a₁ := by
    apply mul_left_cancel₀ hg_ne
    calc (g : ℤ) * (I₁ * a₂) = I₁ * ((g : ℤ) * a₂) := by ring
      _ = I₁ * b₂ := by rw [← ha₂]
      _ = I₂ * b₁ := h12
      _ = I₂ * ((g : ℤ) * a₁) := by rw [ha₁]
      _ = (g : ℤ) * (I₂ * a₁) := by ring
  have ha13 : I₁ * a₃ = I₃ * a₁ := by
    apply mul_left_cancel₀ hg_ne
    calc (g : ℤ) * (I₁ * a₃) = I₁ * ((g : ℤ) * a₃) := by ring
      _ = I₁ * b₃ := by rw [← ha₃]
      _ = I₃ * b₁ := h13
      _ = I₃ * ((g : ℤ) * a₁) := by rw [ha₁]
      _ = (g : ℤ) * (I₃ * a₁) := by ring
  have ha23 : I₂ * a₃ = I₃ * a₂ := by
    apply mul_left_cancel₀ hg_ne
    calc (g : ℤ) * (I₂ * a₃) = I₂ * ((g : ℤ) * a₃) := by ring
      _ = I₂ * b₃ := by rw [← ha₃]
      _ = I₃ * b₂ := h23
      _ = I₃ * ((g : ℤ) * a₂) := by rw [ha₂]
      _ = (g : ℤ) * (I₃ * a₂) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc I₁ = I₁ * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) := by rw [h_bezout, mul_one]
      _ = c₁ * (I₁ * a₁) + c₂ * (I₁ * a₂) + c₃ * (I₁ * a₃) := by ring
      _ = c₁ * (I₁ * a₁) + c₂ * (I₂ * a₁) + c₃ * (I₃ * a₁) := by rw [ha12, ha13]
      _ = (c₁ * I₁ + c₂ * I₂ + c₃ * I₃) * a₁ := by ring
  · calc I₂ = I₂ * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) := by rw [h_bezout, mul_one]
      _ = c₁ * (I₂ * a₁) + c₂ * (I₂ * a₂) + c₃ * (I₂ * a₃) := by ring
      _ = c₁ * (I₁ * a₂) + c₂ * (I₂ * a₂) + c₃ * (I₃ * a₂) := by rw [← ha12, ha23]
      _ = (c₁ * I₁ + c₂ * I₂ + c₃ * I₃) * a₂ := by ring
  · calc I₃ = I₃ * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) := by rw [h_bezout, mul_one]
      _ = c₁ * (I₃ * a₁) + c₂ * (I₃ * a₂) + c₃ * (I₃ * a₃) := by ring
      _ = c₁ * (I₁ * a₃) + c₂ * (I₂ * a₃) + c₃ * (I₃ * a₃) := by rw [← ha13, ← ha23]
      _ = (c₁ * I₁ + c₂ * I₂ + c₃ * I₃) * a₃ := by ring

/-- Basepoint quaternion inner product `U₀(p, x) = ∑ pᵢ² xᵢ²`. -/
def U0_val (p₁ p₂ p₃ p₄ : ℤ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  p₁ ^ 2 * (x.1 : ℤ) ^ 2 + p₂ ^ 2 * (x.2.1 : ℤ) ^ 2 +
  p₃ ^ 2 * (x.2.2.1 : ℤ) ^ 2 + p₄ ^ 2 * (x.2.2.2 : ℤ) ^ 2

/-- First imaginary component `I₁(p, x)` of `H_p y(x)`. -/
def I1_val (p₁ p₂ p₃ p₄ : ℤ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (p₁ ^ 2 * (x.2.1 : ℤ) ^ 2 - p₂ ^ 2 * (x.1 : ℤ) ^ 2) -
  (p₃ ^ 2 * (x.2.2.2 : ℤ) ^ 2 - p₄ ^ 2 * (x.2.2.1 : ℤ) ^ 2)

/-- Second imaginary component `I₂(p, x)` of `H_p y(x)`. -/
def I2_val (p₁ p₂ p₃ p₄ : ℤ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (p₁ ^ 2 * (x.2.2.1 : ℤ) ^ 2 - p₃ ^ 2 * (x.1 : ℤ) ^ 2) +
  (p₂ ^ 2 * (x.2.2.2 : ℤ) ^ 2 - p₄ ^ 2 * (x.2.1 : ℤ) ^ 2)

/-- Third imaginary component `I₃(p, x)` of `H_p y(x)`. -/
def I3_val (p₁ p₂ p₃ p₄ : ℤ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (p₁ ^ 2 * (x.2.2.2 : ℤ) ^ 2 - p₄ ^ 2 * (x.1 : ℤ) ^ 2) -
  (p₂ ^ 2 * (x.2.2.1 : ℤ) ^ 2 - p₃ ^ 2 * (x.2.1 : ℤ) ^ 2)

/-- Uniform 2-Plane / Projective Ray Collapse Theorem:
For any basepoint `(p₁, p₂, p₃, p₄)` with `∑ pᵢ⁴ = n` (`n ≥ 1`) and any non-zero ray `(b₁, b₂, b₃) ∈ ℤ³ \ {0}`,
the number of 4-tuples `x = (x₁, x₂, x₃, x₄) ∈ ℕ⁴` with `∑ xᵢ⁴ = n` whose `(I₁(p, x), I₂(p, x), I₃(p, x))`
is collinear with `(b₁, b₂, b₃)` is at most `16 * ((2 * n ^ 2).divisors.card) ^ 3`,
completely independent of `(b₁, b₂, b₃)` and `(p₁, p₂, p₃, p₄)`. -/
theorem card_collinear_I_le (n : ℕ) (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ b₁ b₂ b₃ : ℤ)
    (hp : p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4 = (n : ℤ))
    (hb : b₁ ≠ 0 ∨ b₂ ≠ 0 ∨ b₃ ≠ 0)
    (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_sum : ∀ x ∈ T, (x.1 : ℤ) ^ 4 + (x.2.1 : ℤ) ^ 4 + (x.2.2.1 : ℤ) ^ 4 + (x.2.2.2 : ℤ) ^ 4 = (n : ℤ))
    (hT_col : ∀ x ∈ T,
      I1_val p₁ p₂ p₃ p₄ x * b₂ = I2_val p₁ p₂ p₃ p₄ x * b₁ ∧
      I1_val p₁ p₂ p₃ p₄ x * b₃ = I3_val p₁ p₂ p₃ p₄ x * b₁ ∧
      I2_val p₁ p₂ p₃ p₄ x * b₃ = I3_val p₁ p₂ p₃ p₄ x * b₂) :
    T.card ≤ 16 * ((2 * n ^ 2).divisors.card) ^ 3 := by
  rcases collinear_three_int_factor hb with ⟨a₁, a₂, a₃, c₁, c₂, c₃, ha_pos, _, h_fac⟩
  let D : ℕ := (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2).natAbs
  have hD_eq : (D : ℤ) = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := Int.natAbs_of_nonneg (by omega)
  have hD_pos : 1 ≤ D := by omega
  let φ : ℕ × ℕ × ℕ × ℕ → ℤ × ℤ := fun x ↦
    (U0_val p₁ p₂ p₃ p₄ x,
     c₁ * I1_val p₁ p₂ p₃ p₄ x + c₂ * I2_val p₁ p₂ p₃ p₄ x + c₃ * I3_val p₁ p₂ p₃ p₄ x)
  let S := T.image φ
  have hS : ∀ q ∈ S, q.1 ^ 2 + (D : ℤ) * q.2 ^ 2 = ((n ^ 2 : ℕ) : ℤ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have hcol := hT_col x hx
    have hI := h_fac (I1_val p₁ p₂ p₃ p₄ x) (I2_val p₁ p₂ p₃ p₄ x) (I3_val p₁ p₂ p₃ p₄ x)
      hcol.1 hcol.2.1 hcol.2.2
    have hnorm := H_p_norm_sq p₁ p₂ p₃ p₄ ((x.1 : ℤ) ^ 2) ((x.2.1 : ℤ) ^ 2) ((x.2.2.1 : ℤ) ^ 2) ((x.2.2.2 : ℤ) ^ 2)
    dsimp only [φ]
    set v := c₁ * I1_val p₁ p₂ p₃ p₄ x + c₂ * I2_val p₁ p₂ p₃ p₄ x + c₃ * I3_val p₁ p₂ p₃ p₄ x
    have hI1 : I1_val p₁ p₂ p₃ p₄ x = v * a₁ := hI.1
    have hI2 : I2_val p₁ p₂ p₃ p₄ x = v * a₂ := hI.2.1
    have hI3 : I3_val p₁ p₂ p₃ p₄ x = v * a₃ := hI.2.2
    calc (U0_val p₁ p₂ p₃ p₄ x) ^ 2 + (D : ℤ) * v ^ 2
      _ = (U0_val p₁ p₂ p₃ p₄ x) ^ 2 + (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * v ^ 2 := by rw [hD_eq]
      _ = (U0_val p₁ p₂ p₃ p₄ x) ^ 2 + (v * a₁) ^ 2 + (v * a₂) ^ 2 + (v * a₃) ^ 2 := by ring
      _ = (U0_val p₁ p₂ p₃ p₄ x) ^ 2 + (I1_val p₁ p₂ p₃ p₄ x) ^ 2 +
            (I2_val p₁ p₂ p₃ p₄ x) ^ 2 + (I3_val p₁ p₂ p₃ p₄ x) ^ 2 := by rw [← hI1, ← hI2, ← hI3]
      _ = (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) *
            ((x.1 : ℤ) ^ 4 + (x.2.1 : ℤ) ^ 4 + (x.2.2.1 : ℤ) ^ 4 + (x.2.2.2 : ℤ) ^ 4) := by
          dsimp [U0_val, I1_val, I2_val, I3_val]; linear_combination hnorm
      _ = (n : ℤ) * (n : ℤ) := by rw [hp, hT_sum x hx]
      _ = ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have hφ_inj : Set.InjOn φ T := by
    intro x hx y hy h_eq
    simp only [φ, Prod.mk.injEq] at h_eq
    have hx_col := hT_col x hx
    have hy_col := hT_col y hy
    have hx_I := h_fac (I1_val p₁ p₂ p₃ p₄ x) (I2_val p₁ p₂ p₃ p₄ x) (I3_val p₁ p₂ p₃ p₄ x)
      hx_col.1 hx_col.2.1 hx_col.2.2
    have hy_I := h_fac (I1_val p₁ p₂ p₃ p₄ y) (I2_val p₁ p₂ p₃ p₄ y) (I3_val p₁ p₂ p₃ p₄ y)
      hy_col.1 hy_col.2.1 hy_col.2.2
    have hI1_eq : I1_val p₁ p₂ p₃ p₄ x = I1_val p₁ p₂ p₃ p₄ y := by
      rw [hx_I.1, hy_I.1, h_eq.2]
    have hI2_eq : I2_val p₁ p₂ p₃ p₄ x = I2_val p₁ p₂ p₃ p₄ y := by
      rw [hx_I.2.1, hy_I.2.1, h_eq.2]
    have hI3_eq : I3_val p₁ p₂ p₃ p₄ x = I3_val p₁ p₂ p₃ p₄ y := by
      rw [hx_I.2.2, hy_I.2.2, h_eq.2]
    have hn_ne : (n : ℤ) ≠ 0 := by positivity
    have h_sq_eq : ∀ {a b : ℕ}, (n : ℤ) * (a : ℤ) ^ 2 = (n : ℤ) * (b : ℤ) ^ 2 → a = b := by
      intro a b h_ab
      have h_sq : a ^ 2 = b ^ 2 := by exact_mod_cast mul_left_cancel₀ hn_ne h_ab
      nlinarith
    have hx1 : x.1 = y.1 := h_sq_eq <| by
      have h1 : p₁ ^ 2 * U0_val p₁ p₂ p₃ p₄ x - p₂ ^ 2 * I1_val p₁ p₂ p₃ p₄ x -
          p₃ ^ 2 * I2_val p₁ p₂ p₃ p₄ x - p₄ ^ 2 * I3_val p₁ p₂ p₃ p₄ x =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (x.1 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      have h2 : p₁ ^ 2 * U0_val p₁ p₂ p₃ p₄ y - p₂ ^ 2 * I1_val p₁ p₂ p₃ p₄ y -
          p₃ ^ 2 * I2_val p₁ p₂ p₃ p₄ y - p₄ ^ 2 * I3_val p₁ p₂ p₃ p₄ y =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (y.1 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      rw [hp] at h1 h2
      rw [← h1, ← h2, h_eq.1, hI1_eq, hI2_eq, hI3_eq]
    have hx2 : x.2.1 = y.2.1 := h_sq_eq <| by
      have h1 : p₂ ^ 2 * U0_val p₁ p₂ p₃ p₄ x + p₁ ^ 2 * I1_val p₁ p₂ p₃ p₄ x -
          p₄ ^ 2 * I2_val p₁ p₂ p₃ p₄ x + p₃ ^ 2 * I3_val p₁ p₂ p₃ p₄ x =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (x.2.1 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      have h2 : p₂ ^ 2 * U0_val p₁ p₂ p₃ p₄ y + p₁ ^ 2 * I1_val p₁ p₂ p₃ p₄ y -
          p₄ ^ 2 * I2_val p₁ p₂ p₃ p₄ y + p₃ ^ 2 * I3_val p₁ p₂ p₃ p₄ y =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (y.2.1 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      rw [hp] at h1 h2
      rw [← h1, ← h2, h_eq.1, hI1_eq, hI2_eq, hI3_eq]
    have hx3 : x.2.2.1 = y.2.2.1 := h_sq_eq <| by
      have h1 : p₃ ^ 2 * U0_val p₁ p₂ p₃ p₄ x + p₄ ^ 2 * I1_val p₁ p₂ p₃ p₄ x +
          p₁ ^ 2 * I2_val p₁ p₂ p₃ p₄ x - p₂ ^ 2 * I3_val p₁ p₂ p₃ p₄ x =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (x.2.2.1 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      have h2 : p₃ ^ 2 * U0_val p₁ p₂ p₃ p₄ y + p₄ ^ 2 * I1_val p₁ p₂ p₃ p₄ y +
          p₁ ^ 2 * I2_val p₁ p₂ p₃ p₄ y - p₂ ^ 2 * I3_val p₁ p₂ p₃ p₄ y =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (y.2.2.1 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      rw [hp] at h1 h2
      rw [← h1, ← h2, h_eq.1, hI1_eq, hI2_eq, hI3_eq]
    have hx4 : x.2.2.2 = y.2.2.2 := h_sq_eq <| by
      have h1 : p₄ ^ 2 * U0_val p₁ p₂ p₃ p₄ x - p₃ ^ 2 * I1_val p₁ p₂ p₃ p₄ x +
          p₂ ^ 2 * I2_val p₁ p₂ p₃ p₄ x + p₁ ^ 2 * I3_val p₁ p₂ p₃ p₄ x =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (x.2.2.2 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      have h2 : p₄ ^ 2 * U0_val p₁ p₂ p₃ p₄ y - p₃ ^ 2 * I1_val p₁ p₂ p₃ p₄ y +
          p₂ ^ 2 * I2_val p₁ p₂ p₃ p₄ y + p₁ ^ 2 * I3_val p₁ p₂ p₃ p₄ y =
          (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4) * (y.2.2.2 : ℤ) ^ 2 := by
        dsimp [U0_val, I1_val, I2_val, I3_val]; ring
      rw [hp] at h1 h2
      rw [← h1, ← h2, h_eq.1, hI1_eq, hI2_eq, hI3_eq]
    exact Prod.ext hx1 (Prod.ext hx2 (Prod.ext hx3 hx4))
  rw [← Finset.card_image_of_injOn hφ_inj]
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  exact card_binary_quad_int_le D (n ^ 2) hD_pos hn2 S hS

/-- Global Bitangent Hyperplane Collapse Theorem:
On the 3-dimensional hyperplane `x₁ + x₂ = x₃`, for any `v ≥ 1`, the number of pairs `(x₁, x₂) ∈ ℕ²`
with `x₁² + x₁ x₂ + x₂² = v` is at most `2 + 2 * ((8 * v).divisors.card) ^ 3`. -/
theorem card_eisenstein_norm_le (v : ℕ) (hv : 1 ≤ v)
    (F : Finset (ℕ × ℕ))
    (hF : ∀ p ∈ F, p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = v) :
    F.card ≤ 2 + 2 * ((8 * v).divisors.card) ^ 3 := by
  let ψ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1 + p.2, p.2)
  let S := F.image ψ
  have hS : ∀ q ∈ S, q.1 ^ 2 + 3 * q.2 ^ 2 = 4 * v := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp_eq := hF p hp
    dsimp only [ψ]
    calc (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2
      _ = 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) := by ring
      _ = 4 * v := by rw [hp_eq]
  have hψ_inj : Set.InjOn ψ F := by
    intro p₁ _ p₂ _ h_eq
    simp only [ψ, Prod.mk.injEq] at h_eq
    ext <;> omega
  rw [← Finset.card_image_of_injOn hψ_inj]
  have h_eq8 : 2 * (4 * v) = 8 * v := by ring
  rw [← h_eq8]
  exact card_binary_quad_le 3 (4 * v) (by omega) (by omega) S hS

/-- Outer binary quadratic bound on the bitangent hyperplane `x₁ + x₂ = x₃`:
The set of intermediate pairs `(u, v) = (x₄², x₁² + x₁ x₂ + x₂²)` on `x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴ = n`
has cardinality at most `2 + 2 * ((2 * n).divisors.card) ^ 3`, and each fiber over `(u, v)`
has cardinality at most `2 + 2 * ((8 * v).divisors.card) ^ 3`. -/
theorem card_hyperplane_collapse_fiber_le (u v : ℕ) (hv : 1 ≤ v)
    (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_plane : ∀ x ∈ T, x.1 + x.2.1 = x.2.2.1)
    (hT_u : ∀ x ∈ T, x.2.2.2 ^ 2 = u)
    (hT_v : ∀ x ∈ T, x.1 ^ 2 + x.1 * x.2.1 + x.2.1 ^ 2 = v) :
    T.card ≤ 2 + 2 * ((8 * v).divisors.card) ^ 3 := by
  let π : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1, x.2.1)
  let F := T.image π
  have hF : ∀ p ∈ F, p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = v := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    exact hT_v x hx
  have hπ_inj : Set.InjOn π T := by
    intro x hx y hy h_eq
    simp only [π, Prod.mk.injEq] at h_eq
    have hx3 : x.2.2.1 = y.2.2.1 := by
      rw [← hT_plane x hx, ← hT_plane y hy, h_eq.1, h_eq.2]
    have hx4 : x.2.2.2 = y.2.2.2 := by
      have hsq : x.2.2.2 ^ 2 = y.2.2.2 ^ 2 := by rw [hT_u x hx, hT_u y hy]
      nlinarith
    exact Prod.ext h_eq.1 (Prod.ext h_eq.2 (Prod.ext hx3 hx4))
  rw [← Finset.card_image_of_injOn hπ_inj]
  exact card_eisenstein_norm_le v hv F hF

/-- Bound on the number of intermediate pairs `(u, v) = (x₄², x₁² + x₁ x₂ + x₂²)`
for solutions on the bitangent hyperplane `x₁ + x₂ = x₃` to `x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴ = n`. -/
theorem card_hyperplane_collapse_outer_le (n : ℕ) (hn : 1 ≤ n)
    (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_sum : ∀ x ∈ T, x.1 ^ 4 + x.2.1 ^ 4 + x.2.2.1 ^ 4 + x.2.2.2 ^ 4 = n)
    (hT_plane : ∀ x ∈ T, x.1 + x.2.1 = x.2.2.1) :
    (T.image (fun x ↦ (x.2.2.2 ^ 2, x.1 ^ 2 + x.1 * x.2.1 + x.2.1 ^ 2))).card ≤
      2 + 2 * ((2 * n).divisors.card) ^ 3 := by
  let S := T.image (fun x ↦ (x.2.2.2 ^ 2, x.1 ^ 2 + x.1 * x.2.1 + x.2.1 ^ 2))
  have hS : ∀ q ∈ S, q.1 ^ 2 + 2 * q.2 ^ 2 = n := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have h_sum := hT_sum x hx
    have h_pl := hT_plane x hx
    have h_id := hyperplane_collapse_identity (x.1 : ℤ) (x.2.1 : ℤ) (x.2.2.2 : ℤ)
    have h_eq_int : ((x.2.2.2 ^ 2) ^ 2 + 2 * (x.1 ^ 2 + x.1 * x.2.1 + x.2.1 ^ 2) ^ 2 : ℤ) = (n : ℤ) := by
      rw [← h_id]
      have h3 : (x.1 : ℤ) + (x.2.1 : ℤ) = (x.2.2.1 : ℤ) := by exact_mod_cast h_pl
      rw [h3]
      exact_mod_cast h_sum
    exact_mod_cast h_eq_int
  exact card_binary_quad_le 2 n (by omega) hn S hS

/-- Binary quartic equianharmonic transvectant identity:
`(p₁⁴ + p₂⁴ + p₃⁴ + p₄⁴)(x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴) - 4 τ₁ τ₂ + 3 w² = ∑_{i < j} (pᵢ xⱼ - pⱼ xᵢ)⁴`. -/
theorem binary_quartic_equianharmonic_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    (p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4) * (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) -
      4 * (p1 ^ 3 * x1 + p2 ^ 3 * x2 + p3 ^ 3 * x3 + p4 ^ 3 * x4) *
          (p1 * x1 ^ 3 + p2 * x2 ^ 3 + p3 * x3 ^ 3 + p4 * x4 ^ 3) +
      3 * (p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2) ^ 2 =
    (p1 * x2 - p2 * x1) ^ 4 + (p1 * x3 - p3 * x1) ^ 4 + (p1 * x4 - p4 * x1) ^ 4 +
      (p2 * x3 - p3 * x2) ^ 4 + (p2 * x4 - p4 * x2) ^ 4 + (p3 * x4 - p4 * x3) ^ 4 := by
  ring

/-- Degree-2 Hadamard-Walsh catalecticant row-discriminant identity and
`(ℤ/2ℤ)²` convolution-square identity `L(p) * L(x) = m(p, x) * m(p, x)`. -/
theorem hadamard_deg2_row_discriminants_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    let L0p := p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p4 ^ 2
    let L1p := p1 ^ 2 + p2 ^ 2 - p3 ^ 2 - p4 ^ 2
    let L2p := p1 ^ 2 - p2 ^ 2 + p3 ^ 2 - p4 ^ 2
    let L3p := p1 ^ 2 - p2 ^ 2 - p3 ^ 2 + p4 ^ 2
    let L0x := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    let L1x := x1 ^ 2 + x2 ^ 2 - x3 ^ 2 - x4 ^ 2
    let L2x := x1 ^ 2 - x2 ^ 2 + x3 ^ 2 - x4 ^ 2
    let L3x := x1 ^ 2 - x2 ^ 2 - x3 ^ 2 + x4 ^ 2
    let m0 := p1 * x1 + p2 * x2 + p3 * x3 + p4 * x4
    let m1 := p1 * x1 + p2 * x2 - p3 * x3 - p4 * x4
    let m2 := p1 * x1 - p2 * x2 + p3 * x3 - p4 * x4
    let m3 := p1 * x1 - p2 * x2 - p3 * x3 + p4 * x4
    let E1 := (p1 * x2 - p2 * x1) ^ 2 + (p3 * x4 - p4 * x3) ^ 2
    let E2 := (p1 * x3 - p3 * x1) ^ 2 + (p2 * x4 - p4 * x2) ^ 2
    let E3 := (p1 * x4 - p4 * x1) ^ 2 + (p2 * x3 - p3 * x2) ^ 2
    (L0p * L0x - m0 ^ 2 = E1 + E2 + E3) ∧
    (m1 ^ 2 - L1p * L1x = E2 + E3 - E1) ∧
    (m2 ^ 2 - L2p * L2x = E1 + E3 - E2) ∧
    (m3 ^ 2 - L3p * L3x = E1 + E2 - E3) ∧
    (L0p * L0x + L1p * L1x + L2p * L2x + L3p * L3x = m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ∧
    (L0p * L1x + L1p * L0x + L2p * L3x + L3p * L2x = 2 * (m0 * m1 + m2 * m3)) ∧
    (L0p * L2x + L2p * L0x + L1p * L3x + L3p * L1x = 2 * (m0 * m2 + m1 * m3)) ∧
    (L0p * L3x + L3p * L0x + L1p * L2x + L2p * L1x = 2 * (m0 * m3 + m1 * m2)) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- `4 × 4` Catalecticant-Jacobi `ℤ[√(-n M₁₂)]` norm factorization Identities for
`γ₁(x)`, `γ₂(x)`, `α₁₂(x)`, and `α̃₁₂(x)` on `S₄(n)`. -/
theorem catalecticant_jacobi_norm_gamma1_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    let M12 := p1 ^ 4 + p2 ^ 4
    let M34 := p3 ^ 4 + p4 ^ 4
    let n := M12 + M34
    let t1_12 := p1 ^ 3 * x1 + p2 ^ 3 * x2
    let t1_34 := p3 ^ 3 * x3 + p4 ^ 3 * x4
    let t1 := t1_12 + t1_34
    let w := p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2
    let d12 := p1 * x2 - p2 * x1
    let d34 := p3 * x4 - p4 * x3
    M34 * (M12 * (n * w - t1 ^ 2) - n * p1 ^ 2 * p2 ^ 2 * d12 ^ 2) =
      (M34 * t1_12 - M12 * t1_34) ^ 2 + n * M12 * (p3 * p4 * d34) ^ 2 := by
  ring

theorem catalecticant_jacobi_norm_gamma2_identity (p1 p2 p3 p4 x1 x2 x3 x4 n : ℤ)
    (hp : p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4 = n)
    (hx : x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 = n) :
    let M12 := p1 ^ 4 + p2 ^ 4
    let M34 := p3 ^ 4 + p4 ^ 4
    let w12 := p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2
    let w34 := p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2
    let w := w12 + w34
    let d12 := p1 ^ 2 * x2 ^ 2 - p2 ^ 2 * x1 ^ 2
    let d34 := p3 ^ 2 * x4 ^ 2 - p4 ^ 2 * x3 ^ 2
    M34 * (M12 * (n ^ 2 - w ^ 2) - n * d12 ^ 2) =
      (M34 * w12 - M12 * w34) ^ 2 + n * M12 * d34 ^ 2 := by
  intro M12 M34 w12 w34 w d12 d34
  calc M34 * (M12 * (n ^ 2 - w ^ 2) - n * d12 ^ 2)
    _ = M34 * (M12 * ((p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4) * (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) - w ^ 2) -
          (p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4) * d12 ^ 2) := by rw [hp, hx]; ring
    _ = (M34 * w12 - M12 * w34) ^ 2 + (p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4) * M12 * d34 ^ 2 := by
          dsimp [M12, M34, w12, w34, w, d12, d34]; ring
    _ = (M34 * w12 - M12 * w34) ^ 2 + n * M12 * d34 ^ 2 := by rw [hp]

/-- Archimedean positivity bound on `S₄(n)`:
For any two positive solutions `p, x ∈ S₄(n)`, `D₁(p, x) = δ₁₂² + δ₃₄² < n²`.
Moreover, `δ₁₂(p, x)² < (p₁⁴ + p₂⁴)(x₁⁴ + x₂⁴) < n²`. -/
theorem archimedean_delta_bound (p1 p2 p3 p4 x1 x2 x3 x4 n : ℤ)
    (hp_pos : 0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧ 0 < p4)
    (hx_pos : 0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧ 0 < x4)
    (hp : p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4 = n)
    (hx : x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 = n) :
    (p1 ^ 2 * x2 ^ 2 - p2 ^ 2 * x1 ^ 2) ^ 2 +
      (p3 ^ 2 * x4 ^ 2 - p4 ^ 2 * x3 ^ 2) ^ 2 +
      (p1 ^ 2 * x3 ^ 2 - p3 ^ 2 * x1 ^ 2) ^ 2 +
      (p2 ^ 2 * x4 ^ 2 - p4 ^ 2 * x2 ^ 2) ^ 2 +
      (p1 ^ 2 * x4 ^ 2 - p4 ^ 2 * x1 ^ 2) ^ 2 +
      (p2 ^ 2 * x3 ^ 2 - p3 ^ 2 * x2 ^ 2) ^ 2 < n ^ 2 := by
  rcases hp_pos with ⟨hp1, hp2, hp3, hp4⟩
  rcases hx_pos with ⟨hx1, hx2, hx3, hx4⟩
  have h_id : (p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2) ^ 2 +
      ((p1 ^ 2 * x2 ^ 2 - p2 ^ 2 * x1 ^ 2) ^ 2 +
       (p3 ^ 2 * x4 ^ 2 - p4 ^ 2 * x3 ^ 2) ^ 2 +
       (p1 ^ 2 * x3 ^ 2 - p3 ^ 2 * x1 ^ 2) ^ 2 +
       (p2 ^ 2 * x4 ^ 2 - p4 ^ 2 * x2 ^ 2) ^ 2 +
       (p1 ^ 2 * x4 ^ 2 - p4 ^ 2 * x1 ^ 2) ^ 2 +
       (p2 ^ 2 * x3 ^ 2 - p3 ^ 2 * x2 ^ 2) ^ 2) = n ^ 2 := by
    calc (p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2) ^ 2 +
        ((p1 ^ 2 * x2 ^ 2 - p2 ^ 2 * x1 ^ 2) ^ 2 +
         (p3 ^ 2 * x4 ^ 2 - p4 ^ 2 * x3 ^ 2) ^ 2 +
         (p1 ^ 2 * x3 ^ 2 - p3 ^ 2 * x1 ^ 2) ^ 2 +
         (p2 ^ 2 * x4 ^ 2 - p4 ^ 2 * x2 ^ 2) ^ 2 +
         (p1 ^ 2 * x4 ^ 2 - p4 ^ 2 * x1 ^ 2) ^ 2 +
         (p2 ^ 2 * x3 ^ 2 - p3 ^ 2 * x2 ^ 2) ^ 2)
      _ = (p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4) * (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) := by ring
      _ = n ^ 2 := by rw [hp, hx]; ring
  have hw_pos : 0 < p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2 := by
    positivity
  nlinarith

/-- Unconditional Pair-Determinant Fiber Bound:
For any fixed `p₁, p₂ ≥ 1` and any non-zero integer `m ≠ 0`, the number of pairs `(x₁, x₂) ∈ ℕ × ℕ`
satisfying `p₁² x₂² - p₂² x₁² = m` is at most `(m.natAbs).divisors.card`. -/
theorem card_delta_pair_fiber_le (p1 p2 : ℕ) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (m : ℤ) (hm : m ≠ 0) (F : Finset (ℕ × ℕ))
    (hF : ∀ x ∈ F, (p1 : ℤ) ^ 2 * (x.2 : ℤ) ^ 2 - (p2 : ℤ) ^ 2 * (x.1 : ℤ) ^ 2 = m) :
    F.card ≤ m.natAbs.divisors.card := by
  let φ : ℕ × ℕ → ℕ := fun x ↦ p1 * x.2 + p2 * x.1
  have hφ_maps : ∀ x ∈ F, φ x ∈ m.natAbs.divisors := by
    intro x hx
    rw [Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hm⟩
    have h_eq := hF x hx
    have h_fac : ((p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ)) *
        ((p1 : ℤ) * (x.2 : ℤ) - (p2 : ℤ) * (x.1 : ℤ)) = m := by
      linarith [show ((p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ)) *
        ((p1 : ℤ) * (x.2 : ℤ) - (p2 : ℤ) * (x.1 : ℤ)) =
        (p1 : ℤ) ^ 2 * (x.2 : ℤ) ^ 2 - (p2 : ℤ) ^ 2 * (x.1 : ℤ) ^ 2 by ring]
    have h_dvd_int : ((φ x : ℕ) : ℤ) ∣ m := by
      refine ⟨(p1 : ℤ) * (x.2 : ℤ) - (p2 : ℤ) * (x.1 : ℤ), ?_⟩
      dsimp [φ]
      exact h_fac.symm
    exact Int.ofNat_dvd_left.mp h_dvd_int
  have hφ_inj : Set.InjOn φ F := by
    intro x hx y hy h_eq
    have hx_m := hF x hx
    have hy_m := hF y hy
    have h_sum : (p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ) =
        (p1 : ℤ) * (y.2 : ℤ) + (p2 : ℤ) * (y.1 : ℤ) := by
      exact_mod_cast h_eq
    have h_pos : (p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ) ≠ 0 := by
      intro h0
      have : m = 0 := by
        calc m = ((p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ)) *
            ((p1 : ℤ) * (x.2 : ℤ) - (p2 : ℤ) * (x.1 : ℤ)) := by
              rw [← hx_m]; ring
          _ = 0 := by rw [h0, zero_mul]
      exact hm this
    have h_diff : (p1 : ℤ) * (x.2 : ℤ) - (p2 : ℤ) * (x.1 : ℤ) =
        (p1 : ℤ) * (y.2 : ℤ) - (p2 : ℤ) * (y.1 : ℤ) := by
      apply mul_left_cancel₀ h_pos
      calc ((p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ)) *
          ((p1 : ℤ) * (x.2 : ℤ) - (p2 : ℤ) * (x.1 : ℤ))
        _ = m := by rw [← hx_m]; ring
        _ = ((p1 : ℤ) * (y.2 : ℤ) + (p2 : ℤ) * (y.1 : ℤ)) *
            ((p1 : ℤ) * (y.2 : ℤ) - (p2 : ℤ) * (y.1 : ℤ)) := by rw [← hy_m]; ring
        _ = ((p1 : ℤ) * (x.2 : ℤ) + (p2 : ℤ) * (x.1 : ℤ)) *
            ((p1 : ℤ) * (y.2 : ℤ) - (p2 : ℤ) * (y.1 : ℤ)) := by rw [h_sum]
    have hp1_z : (0 : ℤ) < p1 := by omega
    have hp2_z : (0 : ℤ) < p2 := by omega
    have hx2_eq : (x.2 : ℤ) = (y.2 : ℤ) := by nlinarith
    have hx1_eq : (x.1 : ℤ) = (y.1 : ℤ) := by nlinarith
    ext <;> omega
  calc F.card = (F.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ m.natAbs.divisors.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_maps)

/-- The cross product `q_{12} × q_{34}` of the degree-2 row-cross vectors satisfies the exact
monomial discriminant identity `(q_{12} × q_{34})_1^2 - (q_{12} × q_{34})_0 (q_{12} × q_{34})_2
= d_{13} d_{14} d_{23} d_{24}`. -/
theorem q_cross_discriminant_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    let s12 := p1 * x2 + p2 * x1
    let s34 := p3 * x4 + p4 * x3
    let q0 := p1 * p2 * s34 - p3 * p4 * s12
    let q1 := p1 * p2 * x3 * x4 - p3 * p4 * x1 * x2
    let q2 := x3 * x4 * s12 - x1 * x2 * s34
    q1 ^ 2 - q0 * q2 =
      (p1 * x3 - p3 * x1) * (p1 * x4 - p4 * x1) *
        (p2 * x3 - p3 * x2) * (p2 * x4 - p4 * x2) := by
  ring

/-- The degree-2 Catalecticant determinant `J(p, x) = det C_2(p, x)` equals the sum of the
four squared `3 × 3` Vandermonde-pair minors `c_k(p, x)^2`, and decomposes as
`B_{12} d_{12}^2 + B_{34} d_{34}^2`. -/
theorem catalecticant_det_j_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    let n_p := p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4
    let n_x := x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    let t1 := p1 ^ 3 * x1 + p2 ^ 3 * x2 + p3 ^ 3 * x3 + p4 ^ 3 * x4
    let w := p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2
    let t2 := p1 * x1 ^ 3 + p2 * x2 ^ 3 + p3 * x3 ^ 3 + p4 * x4 ^ 3
    let d12 := p1 * x2 - p2 * x1
    let d13 := p1 * x3 - p3 * x1
    let d14 := p1 * x4 - p4 * x1
    let d23 := p2 * x3 - p3 * x2
    let d24 := p2 * x4 - p4 * x2
    let d34 := p3 * x4 - p4 * x3
    n_p * w * n_x + 2 * t1 * w * t2 - n_p * t2 ^ 2 - n_x * t1 ^ 2 - w ^ 3 =
      d12 ^ 2 * (d13 ^ 2 * d23 ^ 2 + d14 ^ 2 * d24 ^ 2) +
        d34 ^ 2 * (d13 ^ 2 * d14 ^ 2 + d23 ^ 2 * d24 ^ 2) := by
  ring

/-- Quaternion-frame decomposition of the degree-2 Catalecticant minor `n_p * w - t_1^2`
into three squares of linear forms in `x`. -/
theorem psi_norm_decomposition_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    let n_p := p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4
    let t1 := p1 ^ 3 * x1 + p2 ^ 3 * x2 + p3 ^ 3 * x3 + p4 ^ 3 * x4
    let w := p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2
    let d12 := p1 * x2 - p2 * x1
    let d13 := p1 * x3 - p3 * x1
    let d14 := p1 * x4 - p4 * x1
    let d23 := p2 * x3 - p3 * x2
    let d24 := p2 * x4 - p4 * x2
    let d34 := p3 * x4 - p4 * x3
    n_p * w - t1 ^ 2 =
      (p1 * p2 * d12 + p3 * p4 * d34) ^ 2 +
        (p1 * p3 * d13 - p2 * p4 * d24) ^ 2 +
        (p1 * p4 * d14 + p2 * p3 * d23) ^ 2 := by
  ring

/-- For any `M ≥ 1`, any finite set `S : Finset (ℕ × ℕ)` of pairs `(x₁, x₂)` satisfying
`x₁^4 + x₂^4 = M` has cardinality at most `4 * ((2 * M).divisors.card) ^ 3`. -/
theorem card_biquadrate_pair_le (M : ℕ) (hM : 1 ≤ M)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ^ 4 + p.2 ^ 4 = M) :
    S.card ≤ 4 * ((2 * M).divisors.card) ^ 3 := by
  let sqMap : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 ^ 2, p.2 ^ 2)
  let S_sq := S.image sqMap
  have hS_sq : ∀ q ∈ S_sq, q.1 ^ 2 + 1 * q.2 ^ 2 = M := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp_eq := hS p hp
    dsimp only [sqMap]
    linarith [show (p.1 ^ 2) ^ 2 + 1 * (p.2 ^ 2) ^ 2 = p.1 ^ 4 + p.2 ^ 4 by ring]
  have h_inj : Set.InjOn sqMap S := by
    intro p₁ _ p₂ _ heq
    simp only [sqMap, Prod.mk.injEq] at heq
    have h1 : p₁.1 = p₂.1 := by nlinarith
    have h2 : p₁.2 = p₂.2 := by nlinarith
    exact Prod.ext h1 h2
  have h_card : S.card = S_sq.card := (Finset.card_image_of_injOn h_inj).symm
  have h_bound := card_binary_quad_le 1 M le_rfl hM S_sq hS_sq
  have h_div_pos : 1 ≤ ((2 * M).divisors.card) ^ 3 :=
    one_le_pow₀ (one_le_card_divisors_two_mul hM)
  omega

/-- Unconditional single-pair biquadrate fiber bound on `S₄(n)`:
For any `n` and `1 ≤ M ≤ n - 1`, any finite set `F : Finset ((ℕ × ℕ) × (ℕ × ℕ))` of
4-tuples `((x₁, x₂), (x₃, x₄))` satisfying `x₁^4 + x₂^4 + x₃^4 + x₄^4 = n` and
`x₁^4 + x₂^4 = M` has cardinality at most
`16 * ((2 * M).divisors.card) ^ 3 * ((2 * (n - M)).divisors.card) ^ 3`. -/
theorem card_biquadrate_fiber_le (n M : ℕ) (hM : 1 ≤ M) (hMn : M + 1 ≤ n)
    (F : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hF_sum : ∀ x ∈ F, x.1.1 ^ 4 + x.1.2 ^ 4 + x.2.1 ^ 4 + x.2.2 ^ 4 = n)
    (hF_M : ∀ x ∈ F, x.1.1 ^ 4 + x.1.2 ^ 4 = M) :
    F.card ≤ 16 * ((2 * M).divisors.card) ^ 3 * ((2 * (n - M)).divisors.card) ^ 3 := by
  let F₁ := F.image Prod.fst
  let F₂ := F.image Prod.snd
  have hF₁ : ∀ p ∈ F₁, p.1 ^ 4 + p.2 ^ 4 = M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    exact hF_M x hx
  have hF₂ : ∀ q ∈ F₂, q.1 ^ 4 + q.2 ^ 4 = n - M := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have h1 := hF_sum x hx
    have h2 := hF_M x hx
    omega
  have h_sub : F ⊆ F₁ ×ˢ F₂ := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  have h1_bound := card_biquadrate_pair_le M hM F₁ hF₁
  have h2_bound := card_biquadrate_pair_le (n - M) (by omega) F₂ hF₂
  calc F.card ≤ (F₁ ×ˢ F₂).card := Finset.card_le_card h_sub
    _ = F₁.card * F₂.card := Finset.card_product F₁ F₂
    _ ≤ (4 * ((2 * M).divisors.card) ^ 3) * (4 * ((2 * (n - M)).divisors.card) ^ 3) :=
        Nat.mul_le_mul h1_bound h2_bound
    _ = 16 * ((2 * M).divisors.card) ^ 3 * ((2 * (n - M)).divisors.card) ^ 3 := by ring

/-- Sub-polynomial `O_ε(n^ε)` bound for every biquadrate-pair fiber `x₁^4 + x₂^4 = M` on `S₄(n)`. -/
theorem card_biquadrate_fiber_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n M : ℕ, 1 ≤ M → M + 1 ≤ n →
      ∀ F : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
        (∀ x ∈ F, x.1.1 ^ 4 + x.1.2 ^ 4 + x.2.1 ^ 4 + x.2.2 ^ 4 = n) →
        (∀ x ∈ F, x.1.1 ^ 4 + x.1.2 ^ 4 = M) →
        (F.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hε6 : 0 < ε / 6 := by linarith
  rcases card_divisors_le_rpow_of_le (ε / 6) hε6 with ⟨C₀, hC₀, hdiv⟩
  let C : ℝ := 16 * C₀ ^ 6 * (2 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n M hM hMn F hF_sum hF_M ↦ ?_⟩
  have h_nat := card_biquadrate_fiber_le n M hM hMn F hF_sum hF_M
  have h_cast : (F.card : ℝ) ≤
      16 * ((2 * M).divisors.card : ℝ) ^ 3 * ((2 * (n - M)).divisors.card : ℝ) ^ 3 := by
    exact_mod_cast h_nat
  have h1 : ((2 * M).divisors.card : ℝ) ≤ C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6) :=
    hdiv (2 * M) (2 * n) (by omega) (by omega)
  have h2 : ((2 * (n - M)).divisors.card : ℝ) ≤ C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6) :=
    hdiv (2 * (n - M)) (2 * n) (by omega) (by omega)
  have h1_pow : ((2 * M).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h2_pow : ((2 * (n - M)).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2 3
  have h_prod : ((2 * M).divisors.card : ℝ) ^ 3 * ((2 * (n - M)).divisors.card : ℝ) ^ 3 ≤
      (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 * (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
    mul_le_mul h1_pow h2_pow (by positivity) (by positivity)
  have h_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 6) = (2 : ℝ) ^ (ε / 6) * (n : ℝ) ^ (ε / 6) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have h_simp : 16 * ((C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 *
      (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3) = C * (n : ℝ) ^ ε := by
    have h6 : (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 *
        (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 =
        C₀ ^ 6 * (((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ (6 : ℕ) := by ring
    rw [h6, ← Real.rpow_natCast (((2 * n : ℕ) : ℝ) ^ (ε / 6)) 6,
      ← Real.rpow_mul (by positivity)]
    have hexp : ε / 6 * (6 : ℕ) = ε := by push_cast; ring
    rw [hexp, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [C]
    ring
  calc (F.card : ℝ)
    _ ≤ 16 * (((2 * M).divisors.card : ℝ) ^ 3 * ((2 * (n - M)).divisors.card : ℝ) ^ 3) := by
        linarith
    _ ≤ 16 * ((C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 *
          (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3) :=
        mul_le_mul_of_nonneg_left h_prod (by positivity)
    _ = C * (n : ℝ) ^ ε := h_simp

/-- Any finite set `S : Finset (Fin 4 → Fin (n + 1))` of representations of `n` as a sum of four
positive fourth powers has cardinality bounded by `C * n^ε` times the number of distinct values of
`(a 0)^4 + (a 1)^4` on `S`. -/
theorem card_four_fourth_powers_le_mul_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i : Fin 4, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤
          C * (n : ℝ) ^ ε *
            ((S.image (fun a : Fin 4 → Fin (n + 1) ↦ (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4)).card : ℝ) := by
  rcases card_biquadrate_fiber_le_rpow ε hε with ⟨C, hC, hfiber⟩
  refine ⟨C, hC, fun n _ S hS ↦ ?_⟩
  let μ : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4
  let tupleMap : (Fin 4 → Fin (n + 1)) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun a ↦ (((a 0 : ℕ), (a 1 : ℕ)), ((a 2 : ℕ), (a 3 : ℕ)))
  have htuple_inj : Function.Injective tupleMap := by
    intro a b hab
    simp only [tupleMap, Prod.mk.injEq] at hab
    funext i
    fin_cases i
    · exact Fin.ext hab.1.1
    · exact Fin.ext hab.1.2
    · exact Fin.ext hab.2.1
    · exact Fin.ext hab.2.2
  have h_each : ∀ M ∈ S.image μ,
      ((S.filter (fun a ↦ μ a = M)).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
    intro M hM_mem
    rcases Finset.mem_image.mp hM_mem with ⟨a₀, ha₀_mem, rfl⟩
    obtain ⟨ha₀_pos, ha₀_sum⟩ := hS a₀ ha₀_mem
    have h_sum4 : ∀ b : Fin 4 → Fin (n + 1),
        ∑ i : Fin 4, (b i : ℕ) ^ 4 =
          (b 0 : ℕ) ^ 4 + (b 1 : ℕ) ^ 4 + (b 2 : ℕ) ^ 4 + (b 3 : ℕ) ^ 4 := by
      intro b
      rw [Fin.sum_univ_four]
    have ha₀_0 : 1 ≤ (a₀ 0 : ℕ) ^ 4 := Nat.one_le_pow 4 _ (ha₀_pos 0)
    have ha₀_1 : 1 ≤ (a₀ 1 : ℕ) ^ 4 := Nat.one_le_pow 4 _ (ha₀_pos 1)
    have ha₀_2 : 1 ≤ (a₀ 2 : ℕ) ^ 4 := Nat.one_le_pow 4 _ (ha₀_pos 2)
    have ha₀_3 : 1 ≤ (a₀ 3 : ℕ) ^ 4 := Nat.one_le_pow 4 _ (ha₀_pos 3)
    have ha₀_eq := h_sum4 a₀
    have hM_ge : 1 ≤ μ a₀ := by dsimp [μ]; omega
    have hMn : μ a₀ + 1 ≤ n := by dsimp [μ]; omega
    let F₀ := S.filter (fun a ↦ μ a = μ a₀)
    let F := F₀.image tupleMap
    have hF_card : F₀.card = F.card :=
      (Finset.card_image_of_injective F₀ htuple_inj).symm
    have hF_sum : ∀ x ∈ F, x.1.1 ^ 4 + x.1.2 ^ 4 + x.2.1 ^ 4 + x.2.2 ^ 4 = n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha_S := (Finset.mem_filter.mp ha).1
      have h_eq := (hS a ha_S).2
      rw [h_sum4 a] at h_eq
      exact h_eq
    have hF_M : ∀ x ∈ F, x.1.1 ^ 4 + x.1.2 ^ 4 = μ a₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
    rw [hF_card]
    exact hfiber n (μ a₀) hM_ge hMn F hF_sum hF_M
  have h_sum_eq : S.card = ∑ M ∈ S.image μ, (S.filter (fun a ↦ μ a = M)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a ha ↦ Finset.mem_image_of_mem μ ha)
  calc (S.card : ℝ)
    _ = ∑ M ∈ S.image μ, ((S.filter (fun a ↦ μ a = M)).card : ℝ) := by
        exact_mod_cast h_sum_eq
    _ ≤ ∑ _M ∈ S.image μ, (C * (n : ℝ) ^ ε) :=
        Finset.sum_le_sum h_each
    _ = ((S.image μ).card : ℝ) * (C * (n : ℝ) ^ ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * (n : ℝ) ^ ε * ((S.image μ).card : ℝ) := by ring

/-- Unitary reduction of the `2 × 3` Gaussian Catalecticant matrix `M(p, x)`:
`U(p) M(p, x) = [[n_p, K₀₁, S₀₂], [0, Δ₀₁, Δ₀₂]]`, giving `|K₀₁|² + |Δ₀₁|² = n_p * w`,
`K₀₁ Δ₀₂ - S₀₂ Δ₀₁ = n_p Δ₁₂`, and the `ℤ[i]` factorization of `Δ₀₂² - 4 Δ₀₁ Δ₁₂`. -/
theorem gaussian_unitary_minor_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    let n_p := p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4
    let w := p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2 + p4 ^ 2 * x4 ^ 2
    let d12 := p1 * x2 - p2 * x1
    let d13 := p1 * x3 - p3 * x1
    let d14 := p1 * x4 - p4 * x1
    let d23 := p2 * x3 - p3 * x2
    let d24 := p2 * x4 - p4 * x2
    let d34 := p3 * x4 - p4 * x3
    let K01_re := p1 ^ 3 * x1 + p2 ^ 3 * x2 + p3 ^ 3 * x3 + p4 ^ 3 * x4
    let K01_im := p1 * p2 * d12 + p3 * p4 * d34
    let S02_re := w
    let S02_im := (p1 ^ 2 * x2 ^ 2 - p2 ^ 2 * x1 ^ 2) + (p3 ^ 2 * x4 ^ 2 - p4 ^ 2 * x3 ^ 2)
    let D01_re := p1 ^ 2 * p3 * x3 - p2 ^ 2 * p4 * x4 - p3 ^ 2 * p1 * x1 + p4 ^ 2 * p2 * x2
    let D01_im := p1 ^ 2 * p4 * x4 + p2 ^ 2 * p3 * x3 - p3 ^ 2 * p2 * x2 - p4 ^ 2 * p1 * x1
    let D02_re := p1 ^ 2 * x3 ^ 2 - p2 ^ 2 * x4 ^ 2 - p3 ^ 2 * x1 ^ 2 + p4 ^ 2 * x2 ^ 2
    let D02_im := p1 ^ 2 * x4 ^ 2 + p2 ^ 2 * x3 ^ 2 - p3 ^ 2 * x2 ^ 2 - p4 ^ 2 * x1 ^ 2
    let D12_re := p1 * x1 * x3 ^ 2 - p2 * x2 * x4 ^ 2 - p3 * x3 * x1 ^ 2 + p4 * x4 * x2 ^ 2
    let D12_im := p1 * x1 * x4 ^ 2 + p2 * x2 * x3 ^ 2 - p3 * x3 * x2 ^ 2 - p4 * x4 * x1 ^ 2
    let F1_re := d13 ^ 2 - d24 ^ 2
    let F1_im := (d14 + d23) ^ 2 - 2 * d13 * d24
    let F2_re := d13 ^ 2 - d24 ^ 2
    let F2_im := (d14 - d23) ^ 2 + 2 * d13 * d24
    (K01_re ^ 2 + K01_im ^ 2 + D01_re ^ 2 + D01_im ^ 2 = n_p * w) ∧
    (K01_re * D02_re - K01_im * D02_im - (S02_re * D01_re - S02_im * D01_im) = n_p * D12_re) ∧
    (K01_re * D02_im + K01_im * D02_re - (S02_re * D01_im + S02_im * D01_re) = n_p * D12_im) ∧
    ((D02_re ^ 2 - D02_im ^ 2) - 4 * (D01_re * D12_re - D01_im * D12_im) =
      F1_re * F2_re - F1_im * F2_im) ∧
    (2 * D02_re * D02_im - 4 * (D01_re * D12_im + D01_im * D12_re) =
      F1_re * F2_im + F1_im * F2_re) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Simultaneous three-quadratic-subfield norm representations (`ℚ(i)`, `ℚ(√-2)`, `ℚ(√2)`)
for the cyclotomic linear factor `Ω₁ = (a - i b) + ω (c + d)` of `Δ₀₂² - 4 Δ₀₁ Δ₁₂`. -/
theorem cyclotomic_omega_three_subfield_norms_identity (a b c d : ℤ) :
    ((a ^ 2 - b ^ 2) ^ 2 + ((c + d) ^ 2 - 2 * a * b) ^ 2 =
      (a ^ 2 + b ^ 2 - (c + d) ^ 2) ^ 2 + 2 * ((a - b) * (c + d)) ^ 2) ∧
    ((a ^ 2 - b ^ 2) ^ 2 + ((c + d) ^ 2 - 2 * a * b) ^ 2 =
      (a ^ 2 + b ^ 2 + (c + d) ^ 2) ^ 2 - 2 * ((a + b) * (c + d)) ^ 2) := by
  refine ⟨by ring, by ring⟩

/-- Exact orthogonal rotation between `(I₂(p, x), I₃(p, x))` and the pair invariants
`(M₃₄ δ₁₂ + M₁₂ δ₃₄, M₁₂ w₃₄ - M₃₄ w₁₂)`. -/
theorem quaternion_I2_I3_pair_decomposition_identity (p₁ p₂ p₃ p₄ : ℤ) (x : ℕ × ℕ × ℕ × ℕ) :
    let A₀ := p₁ ^ 2 * p₃ ^ 2 + p₂ ^ 2 * p₄ ^ 2
    let B₀ := p₁ ^ 2 * p₄ ^ 2 - p₂ ^ 2 * p₃ ^ 2
    let M₁₂ := p₁ ^ 4 + p₂ ^ 4
    let M₃₄ := p₃ ^ 4 + p₄ ^ 4
    let δ₁₂ := p₁ ^ 2 * (x.2.1 : ℤ) ^ 2 - p₂ ^ 2 * (x.1 : ℤ) ^ 2
    let δ₃₄ := p₃ ^ 2 * (x.2.2.2 : ℤ) ^ 2 - p₄ ^ 2 * (x.2.2.1 : ℤ) ^ 2
    let w₁₂ := p₁ ^ 2 * (x.1 : ℤ) ^ 2 + p₂ ^ 2 * (x.2.1 : ℤ) ^ 2
    let w₃₄ := p₃ ^ 2 * (x.2.2.1 : ℤ) ^ 2 + p₄ ^ 2 * (x.2.2.2 : ℤ) ^ 2
    (A₀ * I3_val p₁ p₂ p₃ p₄ x - B₀ * I2_val p₁ p₂ p₃ p₄ x = M₃₄ * δ₁₂ + M₁₂ * δ₃₄) ∧
    (A₀ * I2_val p₁ p₂ p₃ p₄ x + B₀ * I3_val p₁ p₂ p₃ p₄ x = M₁₂ * w₃₄ - M₃₄ * w₁₂) := by
  dsimp only [I2_val, I3_val]
  refine ⟨by ring, by ring⟩

/-- Unconditional bound on the degenerate zero-determinant fiber `δ₁₂(p, x) = 0 ∧ δ₃₄(p, x) = 0`
(i.e. `D₁(p, x) = 0`) on `S₄(n)` via `card_collinear_I_le`. -/
theorem card_zero_delta_pair_fiber_le (n : ℕ) (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : ℤ)
    (hp₁ : 1 ≤ p₁) (hp₃ : 1 ≤ p₃)
    (hp : p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 + p₄ ^ 4 = (n : ℤ))
    (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_sum : ∀ x ∈ T, (x.1 : ℤ) ^ 4 + (x.2.1 : ℤ) ^ 4 + (x.2.2.1 : ℤ) ^ 4 + (x.2.2.2 : ℤ) ^ 4 = (n : ℤ))
    (hT_zero : ∀ x ∈ T,
      p₁ ^ 2 * (x.2.1 : ℤ) ^ 2 - p₂ ^ 2 * (x.1 : ℤ) ^ 2 = 0 ∧
      p₃ ^ 2 * (x.2.2.2 : ℤ) ^ 2 - p₄ ^ 2 * (x.2.2.1 : ℤ) ^ 2 = 0) :
    T.card ≤ 16 * ((2 * n ^ 2).divisors.card) ^ 3 := by
  let A₀ := p₁ ^ 2 * p₃ ^ 2 + p₂ ^ 2 * p₄ ^ 2
  let B₀ := p₁ ^ 2 * p₄ ^ 2 - p₂ ^ 2 * p₃ ^ 2
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    positivity
  have hb : (0 : ℤ) ≠ 0 ∨ A₀ ≠ 0 ∨ B₀ ≠ 0 := Or.inr (Or.inl (ne_of_gt hA₀_pos))
  apply card_collinear_I_le n hn p₁ p₂ p₃ p₄ 0 A₀ B₀ hp hb T hT_sum
  intro x hx
  obtain ⟨h12, h34⟩ := hT_zero x hx
  have hI1 : I1_val p₁ p₂ p₃ p₄ x = 0 := by
    dsimp [I1_val]
    linarith
  have hI23 : A₀ * I3_val p₁ p₂ p₃ p₄ x - B₀ * I2_val p₁ p₂ p₃ p₄ x =
      (p₃ ^ 4 + p₄ ^ 4) * (p₁ ^ 2 * (x.2.1 : ℤ) ^ 2 - p₂ ^ 2 * (x.1 : ℤ) ^ 2) +
      (p₁ ^ 4 + p₂ ^ 4) * (p₃ ^ 2 * (x.2.2.2 : ℤ) ^ 2 - p₄ ^ 2 * (x.2.2.1 : ℤ) ^ 2) :=
    (quaternion_I2_I3_pair_decomposition_identity p₁ p₂ p₃ p₄ x).1
  rw [h12, h34] at hI23
  refine ⟨by rw [hI1]; ring, by rw [hI1]; ring, ?_⟩
  linarith

/-- Exact sum-of-squares decomposition for `n_p + n_x - 2(d₁₂² + d₃₄²)`. -/
theorem deg1_det_sum_of_squares_identity (p1 p2 p3 p4 x1 x2 x3 x4 : ℤ) :
    (p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4) + (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) -
      2 * ((p1 * x2 - p2 * x1) ^ 2 + (p3 * x4 - p4 * x3) ^ 2) =
    (p1 ^ 2 - x2 ^ 2) ^ 2 + (p2 ^ 2 - x1 ^ 2) ^ 2 +
      (p3 ^ 2 - x4 ^ 2) ^ 2 + (p4 ^ 2 - x3 ^ 2) ^ 2 +
      4 * p1 * p2 * x1 * x2 + 4 * p3 * p4 * x3 * x4 := by
  ring

/-- Archimedean positivity bound for the degree-1 determinants on `S₄(n)`:
For any two positive solutions `p, x ∈ S₄(n)`, `(p₁ x₂ - p₂ x₁)² + (p₃ x₄ - p₄ x₃)² < n`. -/
theorem archimedean_deg1_det_bound (p1 p2 p3 p4 x1 x2 x3 x4 n : ℤ)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hp : p1 ^ 4 + p2 ^ 4 + p3 ^ 4 + p4 ^ 4 = n)
    (hx : x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 = n) :
    (p1 * x2 - p2 * x1) ^ 2 + (p3 * x4 - p4 * x3) ^ 2 < n := by
  have hid := deg1_det_sum_of_squares_identity p1 p2 p3 p4 x1 x2 x3 x4
  rw [hp, hx] at hid
  have hpos1 : 0 < p1 * p2 * x1 * x2 := by positivity
  have hpos2 : 0 < p3 * p4 * x3 * x4 := by positivity
  have hsq1 : 0 ≤ (p1 ^ 2 - x2 ^ 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (p2 ^ 2 - x1 ^ 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (p3 ^ 2 - x4 ^ 2) ^ 2 := sq_nonneg _
  have hsq4 : 0 ≤ (p4 ^ 2 - x3 ^ 2) ^ 2 := sq_nonneg _
  linarith

/-- For any `P ≥ 1`, any finite set `S : Finset (ℕ × ℕ)` of pairs `(x₁, x₂)` satisfying
`x₁ * x₂ = P` has cardinality at most `P.divisors.card`. -/
theorem card_pair_product_le (P : ℕ) (hP : 1 ≤ P)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 * p.2 = P) :
    S.card ≤ P.divisors.card := by
  have h_maps : ∀ p ∈ S, p.1 ∈ P.divisors := by
    intro p hp
    rw [Nat.mem_divisors]
    exact ⟨⟨p.2, (hS p hp).symm⟩, by omega⟩
  have h_inj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hS p₁ hp₁
    have h2 := hS p₂ hp₂
    have hp₁_pos : 0 < p₁.1 := by
      by_contra h0
      have h0' : p₁.1 = 0 := by omega
      rw [h0', zero_mul] at h1
      omega
    have heq2 : p₁.2 = p₂.2 := by
      apply Nat.eq_of_mul_eq_mul_left hp₁_pos
      rw [h1, ← h2, heq]
    exact Prod.ext heq heq2
  calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn h_inj).symm
    _ ≤ P.divisors.card := Finset.card_le_card (Finset.image_subset_iff.mpr h_maps)

/-- Any finite set `S : Finset (Fin 4 → Fin (n + 1))` of representations of `n` as a sum of four
positive fourth powers has cardinality bounded by `C * n^ε` times the number of distinct first-pair
projections `((a 0 : ℕ), (a 1 : ℕ))` on `S`. -/
theorem card_four_fourth_powers_le_mul_pair_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i : Fin 4, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤
          C * (n : ℝ) ^ ε *
            ((S.image (fun a : Fin 4 → Fin (n + 1) ↦ ((a 0 : ℕ), (a 1 : ℕ)))).card : ℝ) := by
  rcases card_four_fourth_powers_le_mul_image ε hε with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  have h1 := hbound n hn S hS
  let π : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let sq4 : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 4 + p.2 ^ 4
  have h_img : S.image (fun a : Fin 4 → Fin (n + 1) ↦ (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4) =
      (S.image π).image sq4 := by
    rw [Finset.image_image]
    rfl
  have h_card_le :
      ((S.image (fun a : Fin 4 → Fin (n + 1) ↦ (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4)).card : ℝ) ≤
        ((S.image π).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε *
          ((S.image (fun a : Fin 4 → Fin (n + 1) ↦ (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4)).card : ℝ) := h1
    _ ≤ C * (n : ℝ) ^ ε * ((S.image π).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card_le (by positivity)

/-- Any finite set `S : Finset (Fin 4 → Fin (n + 1))` of representations of `n` as a sum of four
positive fourth powers has cardinality bounded by `C * n^ε` times the number of distinct values of
the pair product `(a 0 : ℕ) * (a 1 : ℕ)` on `S`. -/
theorem card_four_fourth_powers_le_mul_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i : Fin 4, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤
          C * (n : ℝ) ^ ε *
            ((S.image (fun a : Fin 4 → Fin (n + 1) ↦ (a 0 : ℕ) * (a 1 : ℕ))).card : ℝ) := by
  have hε2 : 0 < ε / 2 := by linarith
  rcases card_four_fourth_powers_le_mul_pair_image (ε / 2) hε2 with ⟨C₁, hC₁, hpair⟩
  rcases card_divisors_le_rpow_of_le (ε / 2) hε2 with ⟨C₂, hC₂, hdiv⟩
  refine ⟨C₁ * C₂, by positivity, fun n hn S hS ↦ ?_⟩
  let π : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let mulMap : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  let P_set := S.image π
  have h_img_eq : S.image (fun a : Fin 4 → Fin (n + 1) ↦ (a 0 : ℕ) * (a 1 : ℕ)) =
      P_set.image mulMap := by
    rw [Finset.image_image]
    rfl
  have h_each : ∀ P ∈ P_set.image mulMap,
      ((P_set.filter (fun p ↦ mulMap p = P)).card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 2) := by
    intro P hP_mem
    rcases Finset.mem_image.mp hP_mem with ⟨p₀, hp₀_mem, rfl⟩
    rcases Finset.mem_image.mp hp₀_mem with ⟨a₀, ha₀_mem, rfl⟩
    obtain ⟨ha₀_pos, ha₀_sum⟩ := hS a₀ ha₀_mem
    have h_sum4 : ∑ i : Fin 4, (a₀ i : ℕ) ^ 4 =
        (a₀ 0 : ℕ) ^ 4 + (a₀ 1 : ℕ) ^ 4 + (a₀ 2 : ℕ) ^ 4 + (a₀ 3 : ℕ) ^ 4 :=
      Fin.sum_univ_four _
    rw [h_sum4] at ha₀_sum
    have ha0_pos := ha₀_pos 0
    have ha1_pos := ha₀_pos 1
    have hP_ge : 1 ≤ mulMap (π a₀) := by
      dsimp [mulMap, π]
      exact Nat.mul_pos ha0_pos ha1_pos
    have hP_le : mulMap (π a₀) ≤ n := by
      dsimp [mulMap, π]
      have h_z : ((a₀ 0 : ℕ) : ℤ) * ((a₀ 1 : ℕ) : ℤ) ≤ (n : ℤ) := by
        have hsum_z : ((a₀ 0 : ℕ) : ℤ) ^ 4 + ((a₀ 1 : ℕ) : ℤ) ^ 4 +
            ((a₀ 2 : ℕ) : ℤ) ^ 4 + ((a₀ 3 : ℕ) : ℤ) ^ 4 = (n : ℤ) := by
          exact_mod_cast ha₀_sum
        have hsq : 0 ≤ (((a₀ 0 : ℕ) : ℤ) ^ 2 - ((a₀ 1 : ℕ) : ℤ) ^ 2) ^ 2 := sq_nonneg _
        have h0_ge : (1 : ℤ) ≤ (a₀ 0 : ℕ) := by omega
        have h1_ge : (1 : ℤ) ≤ (a₀ 1 : ℕ) := by omega
        have h0_sq : ((a₀ 0 : ℕ) : ℤ) ≤ ((a₀ 0 : ℕ) : ℤ) ^ 2 := by nlinarith
        have h1_sq : ((a₀ 1 : ℕ) : ℤ) ≤ ((a₀ 1 : ℕ) : ℤ) ^ 2 := by nlinarith
        have h_mul : ((a₀ 0 : ℕ) : ℤ) * ((a₀ 1 : ℕ) : ℤ) ≤
            ((a₀ 0 : ℕ) : ℤ) ^ 2 * ((a₀ 1 : ℕ) : ℤ) ^ 2 := by nlinarith
        have h24_nonneg : 0 ≤ ((a₀ 2 : ℕ) : ℤ) ^ 4 + ((a₀ 3 : ℕ) : ℤ) ^ 4 := by positivity
        nlinarith
      exact_mod_cast h_z
    let F := P_set.filter (fun p ↦ mulMap p = mulMap (π a₀))
    have hF : ∀ p ∈ F, p.1 * p.2 = mulMap (π a₀) :=
      fun p hp ↦ (Finset.mem_filter.mp hp).2
    have h_card_nat := card_pair_product_le (mulMap (π a₀)) hP_ge F hF
    have h_card_real : (F.card : ℝ) ≤ ((mulMap (π a₀)).divisors.card : ℝ) := by
      exact_mod_cast h_card_nat
    exact le_trans h_card_real (hdiv (mulMap (π a₀)) n hP_ge hP_le)
  have h_sum_eq : P_set.card =
      ∑ P ∈ P_set.image mulMap, (P_set.filter (fun p ↦ mulMap p = P)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp ↦ Finset.mem_image_of_mem mulMap hp)
  have hP_set_bound : (P_set.card : ℝ) ≤
      C₂ * (n : ℝ) ^ (ε / 2) * ((P_set.image mulMap).card : ℝ) := by
    calc (P_set.card : ℝ)
      _ = ∑ P ∈ P_set.image mulMap, ((P_set.filter (fun p ↦ mulMap p = P)).card : ℝ) := by
          exact_mod_cast h_sum_eq
      _ ≤ ∑ _P ∈ P_set.image mulMap, (C₂ * (n : ℝ) ^ (ε / 2)) :=
          Finset.sum_le_sum h_each
      _ = ((P_set.image mulMap).card : ℝ) * (C₂ * (n : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₂ * (n : ℝ) ^ (ε / 2) * ((P_set.image mulMap).card : ℝ) := by ring
  have h1 := hpair n hn S hS
  have h_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  rw [h_img_eq]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (P_set.card : ℝ) := h1
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (C₂ * (n : ℝ) ^ (ε / 2) * ((P_set.image mulMap).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hP_set_bound (by positivity)
    _ = C₁ * C₂ * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((P_set.image mulMap).card : ℝ) := by
        ring
    _ = C₁ * C₂ * (n : ℝ) ^ ε * ((P_set.image mulMap).card : ℝ) := by rw [h_rpow]

/-- Any finite set `S : Finset (Fin 4 → Fin (n + 1))` of representations of `n` as a sum of four
positive fourth powers has cardinality bounded by `C * n^ε` times the number of distinct values of
the four-variable product `(a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)` on `S`. -/
theorem card_four_fourth_powers_le_mul_four_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i : Fin 4, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤
          C * (n : ℝ) ^ ε *
            ((S.image (fun a : Fin 4 → Fin (n + 1) ↦
              (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ))).card : ℝ) := by
  have hε2 : 0 < ε / 2 := by linarith
  rcases card_four_fourth_powers_le_mul_prod_image (ε / 2) hε2 with ⟨C₁, hC₁, hprod2⟩
  rcases card_divisors_le_rpow_of_le (ε / 2) hε2 with ⟨C₂, hC₂, hdiv⟩
  refine ⟨C₁ * C₂, by positivity, fun n hn S hS ↦ ?_⟩
  let f2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) * (a 1 : ℕ)
  let f4 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)
  have h_f2_le :
      ((S.image f2).card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 2) * ((S.image f4).card : ℝ) := by
    have h_sub : S.image f2 ⊆ (S.image f4).biUnion Nat.divisors := by
      intro P₁ hP₁
      rcases Finset.mem_image.mp hP₁ with ⟨a, ha, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨f4 a, Finset.mem_image_of_mem f4 ha, ?_⟩
      rw [Nat.mem_divisors]
      have ha_pos := (hS a ha).1
      have hm_pos : 0 < f4 a := by
        dsimp [f4]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (ha_pos 0) (ha_pos 1)) (ha_pos 2)) (ha_pos 3)
      refine ⟨⟨(a 2 : ℕ) * (a 3 : ℕ), by dsimp [f4, f2]; ring⟩, by omega⟩
    have h_card_biUnion : ((S.image f2).card : ℝ) ≤
        ∑ m ∈ S.image f4, (m.divisors.card : ℝ) := by
      have h_nat : (S.image f2).card ≤ ∑ m ∈ S.image f4, m.divisors.card :=
        le_trans (Finset.card_le_card h_sub) Finset.card_biUnion_le
      exact_mod_cast h_nat
    have h_div_bound : ∀ m ∈ S.image f4, (m.divisors.card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      have ha_pos := (hS a ha).1
      have hm_ge : 1 ≤ f4 a := by
        dsimp [f4]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (ha_pos 0) (ha_pos 1)) (ha_pos 2)) (ha_pos 3)
      have h_sum4 : ∑ i : Fin 4, (a i : ℕ) ^ 4 =
          (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4 + (a 2 : ℕ) ^ 4 + (a 3 : ℕ) ^ 4 :=
        Fin.sum_univ_four _
      have hsum := (hS a ha).2
      rw [h_sum4] at hsum
      have hm_le_n : f4 a ≤ n := by
        have h_z : (f4 a : ℤ) ≤ (n : ℤ) := by
          have hsum_z : ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 +
              ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 = (n : ℤ) := by
            exact_mod_cast hsum
          have hf4_z : (f4 a : ℤ) =
              ((a 0 : ℕ) : ℤ) * ((a 1 : ℕ) : ℤ) * ((a 2 : ℕ) : ℤ) * ((a 3 : ℕ) : ℤ) := by
            push_cast [f4]; rfl
          have h_id : ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 +
              ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 - 4 * (f4 a : ℤ) =
              (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 +
              (((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2) ^ 2 +
              2 * (((a 0 : ℕ) : ℤ) * ((a 1 : ℕ) : ℤ) - ((a 2 : ℕ) : ℤ) * ((a 3 : ℕ) : ℤ)) ^ 2 := by
            rw [hf4_z]; ring
          have hsq1 : 0 ≤ (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 := sq_nonneg _
          have hsq2 : 0 ≤ (((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2) ^ 2 := sq_nonneg _
          have hsq3 : 0 ≤ (((a 0 : ℕ) : ℤ) * ((a 1 : ℕ) : ℤ) -
              ((a 2 : ℕ) : ℤ) * ((a 3 : ℕ) : ℤ)) ^ 2 := sq_nonneg _
          have hf4_nonneg : 0 ≤ (f4 a : ℤ) := by positivity
          linarith
        exact_mod_cast h_z
      exact hdiv (f4 a) n hm_ge hm_le_n
    calc ((S.image f2).card : ℝ)
      _ ≤ ∑ m ∈ S.image f4, (m.divisors.card : ℝ) := h_card_biUnion
      _ ≤ ∑ _m ∈ S.image f4, (C₂ * (n : ℝ) ^ (ε / 2)) := Finset.sum_le_sum h_div_bound
      _ = ((S.image f4).card : ℝ) * (C₂ * (n : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₂ * (n : ℝ) ^ (ε / 2) * ((S.image f4).card : ℝ) := by ring
  have h1 := hprod2 n hn S hS
  have h_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image f2).card : ℝ) := h1
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (C₂ * (n : ℝ) ^ (ε / 2) * ((S.image f4).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h_f2_le (by positivity)
    _ = C₁ * C₂ * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f4).card : ℝ) := by ring
    _ = C₁ * C₂ * (n : ℝ) ^ ε * ((S.image f4).card : ℝ) := by rw [h_rpow]

/-- Six quadratic-subfield norm identities for `(x₁⁴ + x₃⁴)(x₂⁴ + x₄⁴)` across
`ℚ(i)`, `ℚ(√-2)`, and `ℚ(√2)`. -/
theorem biquadrate_pair_product_six_identities (x1 x2 x3 x4 : ℤ) :
    let M13 := x1 ^ 4 + x3 ^ 4
    let M24 := x2 ^ 4 + x4 ^ 4
    let u1 := x1 * x2 - x3 * x4
    let v1 := x1 * x2 + x3 * x4
    let u3 := x1 * x4 - x2 * x3
    let v3 := x1 * x4 + x2 * x3
    let theta1 := x1 ^ 2 * x2 ^ 2 + x3 ^ 2 * x4 ^ 2
    let theta3 := x1 ^ 2 * x4 ^ 2 + x2 ^ 2 * x3 ^ 2
    let e4 := x1 * x2 * x3 * x4
    (M13 * M24 = theta1 ^ 2 + u3 ^ 2 * v3 ^ 2) ∧
    (M13 * M24 = theta3 ^ 2 + u1 ^ 2 * v1 ^ 2) ∧
    (M13 * M24 = theta1 ^ 2 + theta3 ^ 2 - 4 * e4 ^ 2) ∧
    (M13 * M24 = (theta1 - u3 ^ 2) ^ 2 + 2 * v1 ^ 2 * u3 ^ 2) ∧
    (M13 * M24 = (theta1 - v3 ^ 2) ^ 2 + 2 * u1 ^ 2 * v3 ^ 2) ∧
    (M13 * M24 = (theta1 + u3 ^ 2) ^ 2 - 2 * u1 ^ 2 * u3 ^ 2) ∧
    (M13 * M24 = (theta1 + v3 ^ 2) ^ 2 - 2 * v1 ^ 2 * v3 ^ 2) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Quaternion difference-norm identity for `Φ₂(x)` and `Φ₃(x)` on `S₄(n)`. -/
theorem phi2_phi3_quaternion_norm_identity (x1 x2 x3 x4 : ℤ) :
    let n := x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    let W34 := x1 ^ 2 + x2 ^ 2 + (x3 + x4) ^ 2
    let U := x1 ^ 2 + x1 * x2 + x2 ^ 2 + x3 * x4
    let V := x3 ^ 2 + x3 * x4 + x4 ^ 2 - x1 * x2
    2 * n * W34 =
      (x3 - x4) ^ 2 * W34 ^ 2 +
      (x3 + x4) ^ 2 * (U - V) ^ 2 +
      2 * (x1 - x2) ^ 2 * U ^ 2 +
      2 * (x1 + x2) ^ 2 * V ^ 2 := by
  ring

/-- Swapped `ℤ[√-2]` norm decomposition of `x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴`:
`((x₁² - x₂²)² + 2 x₃² x₄²) + ((x₃² - x₄²)² + 2 x₁² x₂²) = x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴`. -/
theorem swapped_zsqrt2_norm_sum_identity (x1 x2 x3 x4 : ℤ) :
    ((x1 ^ 2 - x2 ^ 2) ^ 2 + 2 * (x3 * x4) ^ 2) +
    ((x3 ^ 2 - x4 ^ 2) ^ 2 + 2 * (x1 * x2) ^ 2) =
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 := by
  ring

/-- Unconditional Swapped `ℤ[√-2]` Norm Image Reduction on `S₄(n)`:
For every `ε > 0`, there exists `C > 0` such that for all `n ≥ 1` and every subset
`S` of representations of `n` as a sum of four positive fourth powers,
`(S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image K₁₂).card : ℝ)` where
`K₁₂(a) = ((a 0)² - (a 1)²)² + 2 (a 2)² (a 3)²`. -/
theorem card_four_fourth_powers_le_mul_swapped_norm_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∀ (S : Finset (Fin 4 → Fin (n + 1))),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε *
          ((S.image (fun a ↦ (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2).natAbs ^ 2 +
            2 * ((a 2 : ℕ) * (a 3 : ℕ)) ^ 2)).card : ℝ) := by
  rcases card_four_fourth_powers_le_mul_four_prod_image (ε / 2) (by linarith) with ⟨C₁, hC₁, hprod4⟩
  rcases card_divisors_le_rpow_of_le (ε / 12) (by linarith) with ⟨C₀, hC₀, hdiv₀⟩
  let C₂ := C₀ * (2 : ℝ) ^ (ε / 12)
  have hC₂ : 0 < C₂ := by positivity
  have hdiv : ∀ m n : ℕ, 1 ≤ m → m ≤ 2 * n → (m.divisors.card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 12) := by
    intro m n hm1 hm2
    have h0 := hdiv₀ m (2 * n) hm1 hm2
    have h_mul : ((2 * n : ℕ) : ℝ) ^ (ε / 12) = (2 : ℝ) ^ (ε / 12) * (n : ℝ) ^ (ε / 12) := by
      push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    rw [h_mul] at h0
    dsimp [C₂]
    linarith
  let C_f := 4 * (1 + C₂ ^ 3) ^ 2
  have hCf_pos : 0 < C_f := by positivity
  refine ⟨C₁ * C_f, mul_pos hC₁ hCf_pos, fun n hn S hS ↦ ?_⟩
  let f4 : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)
  let K12 : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2).natAbs ^ 2 +
      2 * ((a 2 : ℕ) * (a 3 : ℕ)) ^ 2
  have h_f4_le : ((S.image f4).card : ℝ) ≤
      C_f * (n : ℝ) ^ (ε / 2) * ((S.image K12).card : ℝ) := by
    let fiberK : ℕ → Finset ℕ := fun K ↦ (S.image f4).filter (fun P ↦
      ∃ a ∈ S, K12 a = K ∧ f4 a = P)
    have h_sub : S.image f4 ⊆ (S.image K12).biUnion fiberK := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨a, ha, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨K12 a, Finset.mem_image_of_mem _ ha, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hP, a, ha, rfl, rfl⟩
    have h_card_biUnion : ((S.image f4).card : ℝ) ≤
        ∑ K ∈ S.image K12, ((fiberK K).card : ℝ) := by
      have h_nat : (S.image f4).card ≤ ∑ K ∈ S.image K12, (fiberK K).card :=
        le_trans (Finset.card_le_card h_sub) Finset.card_biUnion_le
      exact_mod_cast h_nat
    have h_fiber_bound : ∀ K ∈ S.image K12,
        ((fiberK K).card : ℝ) ≤ C_f * (n : ℝ) ^ (ε / 2) := by
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨a₀, ha₀, rfl⟩
      have ha₀_pos := (hS a₀ ha₀).1
      have h_sum4 : ∀ a : Fin 4 → Fin (n + 1), ∑ i : Fin 4, (a i : ℕ) ^ 4 =
          (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4 + (a 2 : ℕ) ^ 4 + (a 3 : ℕ) ^ 4 :=
        fun _ ↦ Fin.sum_univ_four _
      have hK_eq_z : ∀ a : Fin 4 → Fin (n + 1),
          (K12 a : ℤ) = (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 +
            2 * (((a 2 : ℕ) : ℤ) * ((a 3 : ℕ) : ℤ)) ^ 2 := by
        intro a
        have h_abs : (((((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2).natAbs : ℤ)) ^ 2 =
            (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
        dsimp [K12]
        rw [h_abs]
      have hK_sum : ∀ a ∈ S, K12 a +
          ((((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2).natAbs ^ 2 +
            2 * ((a 0 : ℕ) * (a 1 : ℕ)) ^ 2) = n := by
        intro a ha
        have hsum_a := (hS a ha).2
        rw [h_sum4 a] at hsum_a
        apply Int.ofNat.inj
        have h_abs2 : (((((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2).natAbs : ℤ)) ^ 2 =
            (((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
        have hsum_z : ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 +
            ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 = (n : ℤ) := by
          exact_mod_cast hsum_a
        calc ((K12 a + ((((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2).natAbs ^ 2 +
            2 * ((a 0 : ℕ) * (a 1 : ℕ)) ^ 2) : ℕ) : ℤ)
          _ = (K12 a : ℤ) + (((((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2).natAbs : ℤ) ^ 2 +
              2 * (((a 0 : ℕ) : ℤ) * ((a 1 : ℕ) : ℤ)) ^ 2) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
            rfl
          _ = (n : ℤ) := by
            rw [hK_eq_z a, h_abs2]
            linarith [swapped_zsqrt2_norm_sum_identity ((a 0 : ℕ) : ℤ) ((a 1 : ℕ) : ℤ)
              ((a 2 : ℕ) : ℤ) ((a 3 : ℕ) : ℤ)]
      have hK_ge : 1 ≤ K12 a₀ := by
        have h2 : 0 < (a₀ 2 : ℕ) := ha₀_pos 2
        have h3 : 0 < (a₀ 3 : ℕ) := ha₀_pos 3
        have h23 : 1 ≤ (a₀ 2 : ℕ) * (a₀ 3 : ℕ) := Nat.mul_pos h2 h3
        dsimp [K12]
        nlinarith
      have hK_le : K12 a₀ ≤ n - 1 := by
        have h_s := hK_sum a₀ ha₀
        have h0 : 0 < (a₀ 0 : ℕ) := ha₀_pos 0
        have h1 : 0 < (a₀ 1 : ℕ) := ha₀_pos 1
        have h01 : 1 ≤ (a₀ 0 : ℕ) * (a₀ 1 : ℕ) := Nat.mul_pos h0 h1
        have h01_sq : 1 ≤ ((a₀ 0 : ℕ) * (a₀ 1 : ℕ)) ^ 2 := by nlinarith
        omega
      let S1 : Finset (ℕ × ℕ) := S.image (fun a ↦
        ((((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2).natAbs, (a 2 : ℕ) * (a 3 : ℕ)))
      let S2 : Finset (ℕ × ℕ) := S.image (fun a ↦
        ((((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2).natAbs, (a 0 : ℕ) * (a 1 : ℕ)))
      let S1_f := S1.filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = K12 a₀)
      let S2_f := S2.filter (fun q ↦ q.1 ^ 2 + 2 * q.2 ^ 2 = n - K12 a₀)
      have hS1_card : S1_f.card ≤ 2 + 2 * ((2 * K12 a₀).divisors.card) ^ 3 := by
        apply card_binary_quad_le 2 (K12 a₀) (by omega) hK_ge S1_f
        intro p hp
        exact (Finset.mem_filter.mp hp).2
      have hS2_card : S2_f.card ≤ 2 + 2 * ((2 * (n - K12 a₀)).divisors.card) ^ 3 := by
        apply card_binary_quad_le 2 (n - K12 a₀) (by omega) (by omega) S2_f
        intro q hq
        exact (Finset.mem_filter.mp hq).2
      have h_prod_map : fiberK (K12 a₀) ⊆
          (S1_f ×ˢ S2_f).image (fun pq ↦ pq.2.2 * pq.1.2) := by
        intro P hP
        rcases (Finset.mem_filter.mp hP).2 with ⟨a, ha, haK, rfl⟩
        rw [Finset.mem_image]
        refine ⟨(((((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2).natAbs, (a 2 : ℕ) * (a 3 : ℕ)),
                 ((((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2).natAbs, (a 0 : ℕ) * (a 1 : ℕ))), ?_, ?_⟩
        · rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha, haK⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha, ?_⟩⟩
          have hs := hK_sum a ha
          dsimp only
          omega
        · dsimp [f4]; ring
      have h_card_fib_nat : (fiberK (K12 a₀)).card ≤
          (2 + 2 * ((2 * K12 a₀).divisors.card) ^ 3) *
          (2 + 2 * ((2 * (n - K12 a₀)).divisors.card) ^ 3) := by
        calc (fiberK (K12 a₀)).card
          _ ≤ ((S1_f ×ˢ S2_f).image (fun pq ↦ pq.2.2 * pq.1.2)).card := Finset.card_le_card h_prod_map
          _ ≤ (S1_f ×ˢ S2_f).card := Finset.card_image_le
          _ = S1_f.card * S2_f.card := Finset.card_product S1_f S2_f
          _ ≤ (2 + 2 * ((2 * K12 a₀).divisors.card) ^ 3) *
              (2 + 2 * ((2 * (n - K12 a₀)).divisors.card) ^ 3) :=
                Nat.mul_le_mul hS1_card hS2_card
      have h_div1 : ((2 * K12 a₀).divisors.card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 12) :=
        hdiv (2 * K12 a₀) n (by omega) (by omega)
      have h_div2 : ((2 * (n - K12 a₀)).divisors.card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 12) :=
        hdiv (2 * (n - K12 a₀)) n (by omega) (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 12) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact Real.one_le_rpow this (by linarith)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h_r3 : ((n : ℝ) ^ (ε / 12)) ^ 3 = (n : ℝ) ^ (ε / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 4) := by
        rw [← h_r3]; exact one_le_pow₀ hn_ge1
      have h_f1 : (2 : ℝ) + 2 * ((2 * K12 a₀).divisors.card : ℝ) ^ 3 ≤
          2 * (1 + C₂ ^ 3) * (n : ℝ) ^ (ε / 4) := by
        have h_pow : ((2 * K12 a₀).divisors.card : ℝ) ^ 3 ≤
            C₂ ^ 3 * (n : ℝ) ^ (ε / 4) := by
          rw [← h_r3]
          calc ((2 * K12 a₀).divisors.card : ℝ) ^ 3
            _ ≤ (C₂ * (n : ℝ) ^ (ε / 12)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) h_div1 3
            _ = C₂ ^ 3 * ((n : ℝ) ^ (ε / 12)) ^ 3 := by ring
        linarith
      have h_f2 : (2 : ℝ) + 2 * ((2 * (n - K12 a₀)).divisors.card : ℝ) ^ 3 ≤
          2 * (1 + C₂ ^ 3) * (n : ℝ) ^ (ε / 4) := by
        have h_pow : ((2 * (n - K12 a₀)).divisors.card : ℝ) ^ 3 ≤
            C₂ ^ 3 * (n : ℝ) ^ (ε / 4) := by
          rw [← h_r3]
          calc ((2 * (n - K12 a₀)).divisors.card : ℝ) ^ 3
            _ ≤ (C₂ * (n : ℝ) ^ (ε / 12)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) h_div2 3
            _ = C₂ ^ 3 * ((n : ℝ) ^ (ε / 12)) ^ 3 := by ring
        linarith
      have h_card_fib_real : ((fiberK (K12 a₀)).card : ℝ) ≤
          ((2 : ℝ) + 2 * ((2 * K12 a₀).divisors.card : ℝ) ^ 3) *
          ((2 : ℝ) + 2 * ((2 * (n - K12 a₀)).divisors.card : ℝ) ^ 3) := by
        have h_le : ((fiberK (K12 a₀)).card : ℝ) ≤
            (((2 + 2 * ((2 * K12 a₀).divisors.card) ^ 3) *
              (2 + 2 * ((2 * (n - K12 a₀)).divisors.card) ^ 3) : ℕ) : ℝ) :=
          Nat.cast_le.mpr h_card_fib_nat
        push_cast at h_le
        exact h_le
      have h_rpow_add : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) = (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      calc ((fiberK (K12 a₀)).card : ℝ)
        _ ≤ ((2 : ℝ) + 2 * ((2 * K12 a₀).divisors.card : ℝ) ^ 3) *
            ((2 : ℝ) + 2 * ((2 * (n - K12 a₀)).divisors.card : ℝ) ^ 3) := h_card_fib_real
        _ ≤ (2 * (1 + C₂ ^ 3) * (n : ℝ) ^ (ε / 4)) *
            (2 * (1 + C₂ ^ 3) * (n : ℝ) ^ (ε / 4)) :=
              mul_le_mul h_f1 h_f2 (by positivity) (by positivity)
        _ = C_f * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4)) := by dsimp [C_f]; ring
        _ = C_f * (n : ℝ) ^ (ε / 2) := by rw [h_rpow_add]
    calc ((S.image f4).card : ℝ)
      _ ≤ ∑ K ∈ S.image K12, ((fiberK K).card : ℝ) := h_card_biUnion
      _ ≤ ∑ _K ∈ S.image K12, (C_f * (n : ℝ) ^ (ε / 2)) := Finset.sum_le_sum h_fiber_bound
      _ = ((S.image K12).card : ℝ) * (C_f * (n : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C_f * (n : ℝ) ^ (ε / 2) * ((S.image K12).card : ℝ) := by ring
  have h1 := hprod4 n hn S hS
  have h_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image f4).card : ℝ) := h1
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (C_f * (n : ℝ) ^ (ε / 2) * ((S.image K12).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h_f4_le (by positivity)
    _ = C₁ * C_f * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image K12).card : ℝ) := by ring
    _ = C₁ * C_f * (n : ℝ) ^ ε * ((S.image K12).card : ℝ) := by rw [h_rpow]

/-- Unconditional `O_ε(n^{1/2 + ε})` upper bound on representations of `n` as a sum of
four positive fourth powers, deduced from `card_four_fourth_powers_le_mul_prod_image` and
`2 (a₀ a₁)² ≤ a₀⁴ + a₁⁴ ≤ n`. -/
theorem card_four_fourth_powers_le_rpow_half_add (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∀ (S : Finset (Fin 4 → Fin (n + 1))),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rcases card_four_fourth_powers_le_mul_prod_image ε hε with ⟨C, hC, hprod⟩
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  let f2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) * (a 1 : ℕ)
  have h_sub : S.image f2 ⊆ Finset.Icc 1 (Nat.sqrt n) := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc]
    have ha_pos := (hS a ha).1
    have h_sum4 : ∑ i : Fin 4, (a i : ℕ) ^ 4 =
        (a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4 + (a 2 : ℕ) ^ 4 + (a 3 : ℕ) ^ 4 :=
      Fin.sum_univ_four _
    have hsum := (hS a ha).2
    rw [h_sum4] at hsum
    refine ⟨Nat.mul_pos (ha_pos 0) (ha_pos 1), ?_⟩
    apply Nat.le_sqrt.mpr
    have h_sq : (f2 a) ^ 2 ≤ n := by
      have h_z : ((f2 a : ℤ)) ^ 2 ≤ (n : ℤ) := by
        have hsum_z : ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 +
            ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 = (n : ℤ) := by
          exact_mod_cast hsum
        have hf2_z : (f2 a : ℤ) = ((a 0 : ℕ) : ℤ) * ((a 1 : ℕ) : ℤ) := by
          push_cast [f2]; rfl
        have h_id : ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 - 2 * (f2 a : ℤ) ^ 2 =
            (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 := by
          rw [hf2_z]; ring
        have hsq : 0 ≤ (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 := sq_nonneg _
        have h23 : 0 ≤ ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 := by positivity
        have hf2_sq : 0 ≤ (f2 a : ℤ) ^ 2 := sq_nonneg _
        linarith
      exact_mod_cast h_z
    nlinarith
  have h_img_nat : (S.image f2).card ≤ Nat.sqrt n := by
    calc (S.image f2).card
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card h_sub
      _ = Nat.sqrt n := by simp
  have h_img_real : ((S.image f2).card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ((S.image f2).card : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h_img_nat
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h3 : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f2).card : ℝ) := hprod n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * (n : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h_img_real (by positivity)
    _ = C * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ε) := by ring
    _ = C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by rw [← Real.rpow_add hn_pos]

/-- Exact 4-variable power-sum factorization identity:
`8 (x₁ + x₂ + x₃)(x₁ + x₂ + x₄)(x₁ + x₃ + x₄)(x₂ + x₃ + x₄) = (s₂ - s₁²)² + 2 s₁⁴ - 2 s₄`,
eliminating both `s₃` and `e₄`. -/
theorem three_sum_four_product_identity (x1 x2 x3 x4 : ℤ) :
    let s1 := x1 + x2 + x3 + x4
    let s2 := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    let s4 := x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    8 * (x1 + x2 + x3) * (x1 + x2 + x4) * (x1 + x3 + x4) * (x2 + x3 + x4) =
      (s2 - s1 ^ 2) ^ 2 + 2 * s1 ^ 4 - 2 * s4 := by
  ring

/-- Global `ℤ[√-2]` norm identity generalizing `hyperplane_collapse_identity`:
`(3 s₁² - s₂)² + 2 s₂² = 6 s₄ + 24 (x₁ + x₂ + x₃)(x₁ + x₂ + x₄)(x₁ + x₃ + x₄)(x₂ + x₃ + x₄)`. -/
theorem zsqrt2_norm_three_sum_product_identity (x1 x2 x3 x4 : ℤ) :
    let s1 := x1 + x2 + x3 + x4
    let s2 := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    let s4 := x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    (3 * s1 ^ 2 - s2) ^ 2 + 2 * s2 ^ 2 =
      6 * s4 + 24 * (x1 + x2 + x3) * (x1 + x2 + x4) * (x1 + x3 + x4) * (x2 + x3 + x4) := by
  ring

/-- Any finite set `S : Finset (Fin 4 → Fin (n + 1))` of representations of `n` as a sum of four
positive fourth powers has cardinality bounded by `C * n^ε` times the number of distinct pairs of
symmetric power sums `(∑ i, a i, ∑ i, (a i)^2)` on `S`. -/
theorem card_four_fourth_powers_le_mul_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∀ (S : Finset (Fin 4 → Fin (n + 1))),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε *
          ((S.image (fun a ↦ (∑ i : Fin 4, (a i : ℕ), ∑ i : Fin 4, (a i : ℕ) ^ 2))).card : ℝ) := by
  have hε2 : 0 < ε / 2 := by linarith
  have hε16 : 0 < ε / 16 := by linarith
  rcases card_four_fourth_powers_le_mul_pair_image (ε / 2) hε2 with ⟨C₁, hC₁, hpair⟩
  rcases card_divisors_le_rpow_of_le (ε / 16) hε16 with ⟨C₀, hC₀, hdiv₀⟩
  let C₂ : ℝ := C₀ * (648 : ℝ) ^ (ε / 16)
  have hC₂_pos : 0 < C₂ := by positivity
  have hdiv : ∀ m N : ℕ, 1 ≤ m → m ≤ 648 * N ^ 4 →
      (m.divisors.card : ℝ) ≤ C₂ * (N : ℝ) ^ (ε / 4) := by
    intro m N hm hmn
    have hN1 : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hmn
      omega
    have h1 := hdiv₀ m (648 * N ^ 4) hm hmn
    have h_rpow : ((648 * N ^ 4 : ℕ) : ℝ) ^ (ε / 16) =
        (648 : ℝ) ^ (ε / 16) * (N : ℝ) ^ (ε / 4) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    calc (m.divisors.card : ℝ)
      _ ≤ C₀ * ((648 * N ^ 4 : ℕ) : ℝ) ^ (ε / 16) := h1
      _ = C₂ * (N : ℝ) ^ (ε / 4) := by dsimp [C₂]; rw [h_rpow]; ring
  refine ⟨C₁ * C₂ ^ 2, by positivity, fun n hn S hS ↦ ?_⟩
  let π01 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let fs12 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ (∑ i : Fin 4, (a i : ℕ), ∑ i : Fin 4, (a i : ℕ) ^ 2)
  have h_π_le : ((S.image π01).card : ℝ) ≤
      C₂ ^ 2 * (n : ℝ) ^ (ε / 2) * ((S.image fs12).card : ℝ) := by
    let fiberP : ℕ × ℕ → Finset (ℕ × ℕ) :=
      fun p ↦ (S.filter (fun a ↦ fs12 a = p)).image π01
    have h_sub_biUnion : S.image π01 ⊆ (S.image fs12).biUnion fiberP := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨fs12 a, Finset.mem_image_of_mem fs12 ha, ?_⟩
      exact Finset.mem_image_of_mem π01 (Finset.mem_filter.mpr ⟨ha, rfl⟩)
    have h_card_biUnion : ((S.image π01).card : ℝ) ≤
        ∑ p ∈ S.image fs12, ((fiberP p).card : ℝ) := by
      have h_nat : (S.image π01).card ≤ ∑ p ∈ S.image fs12, (fiberP p).card :=
        le_trans (Finset.card_le_card h_sub_biUnion) Finset.card_biUnion_le
      exact_mod_cast h_nat
    have h_fiber_bound : ∀ p ∈ S.image fs12,
        ((fiberP p).card : ℝ) ≤ C₂ ^ 2 * (n : ℝ) ^ (ε / 2) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a₀, ha₀, rfl⟩
      let M_fn : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦
        8 * ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) *
          ((a 0 : ℕ) + (a 1 : ℕ) + (a 3 : ℕ)) *
          ((a 0 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)) *
          ((a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ))
      let M₀ := M_fn a₀
      have ha₀_pos := (hS a₀ ha₀).1
      have hM₀_ge : 1 ≤ M₀ := by
        have hM₀_pos : 0 < M₀ := by
          dsimp [M₀, M_fn]
          have h0 := ha₀_pos 0
          have h1 := ha₀_pos 1
          have h2 := ha₀_pos 2
          have h3 := ha₀_pos 3
          positivity
        omega
      have hM₀_le : M₀ ≤ 648 * n ^ 4 := by
        dsimp [M₀, M_fn]
        have h0 : (a₀ 0 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 0).isLt
        have h1 : (a₀ 1 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 1).isLt
        have h2 : (a₀ 2 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 2).isLt
        have h3 : (a₀ 3 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 3).isLt
        have f1 : (a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 2 : ℕ) ≤ 3 * n := by omega
        have f2 : (a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 3 : ℕ) ≤ 3 * n := by omega
        have f3 : (a₀ 0 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ) ≤ 3 * n := by omega
        have f4 : (a₀ 1 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ) ≤ 3 * n := by omega
        calc 8 * ((a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 2 : ℕ)) *
              ((a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 3 : ℕ)) *
              ((a₀ 0 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ)) *
              ((a₀ 1 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ))
          _ ≤ 8 * (3 * n) * (3 * n) * (3 * n) * (3 * n) := by
              gcongr
          _ = 648 * n ^ 4 := by ring
      have hM_eq : ∀ a ∈ S, fs12 a = fs12 a₀ → M_fn a = M₀ := by
        intro a ha hfs
        simp only [fs12, Prod.mk.injEq, Fin.sum_univ_four] at hfs
        have hsum_a := (hS a ha).2
        have hsum_a₀ := (hS a₀ ha₀).2
        rw [Fin.sum_univ_four] at hsum_a hsum_a₀
        have hid_a := three_sum_four_product_identity (a 0 : ℕ) (a 1 : ℕ) (a 2 : ℕ) (a 3 : ℕ)
        have hid_a₀ := three_sum_four_product_identity (a₀ 0 : ℕ) (a₀ 1 : ℕ) (a₀ 2 : ℕ) (a₀ 3 : ℕ)
        have h1_z : ((a 0 : ℕ) : ℤ) + (a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ) =
            ((a₀ 0 : ℕ) : ℤ) + (a₀ 1 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ) := by exact_mod_cast hfs.1
        have h2_z : ((a 0 : ℕ) : ℤ) ^ 2 + ((a 1 : ℕ) : ℤ) ^ 2 + ((a 2 : ℕ) : ℤ) ^ 2 + ((a 3 : ℕ) : ℤ) ^ 2 =
            ((a₀ 0 : ℕ) : ℤ) ^ 2 + ((a₀ 1 : ℕ) : ℤ) ^ 2 + ((a₀ 2 : ℕ) : ℤ) ^ 2 + ((a₀ 3 : ℕ) : ℤ) ^ 2 := by
          exact_mod_cast hfs.2
        have h4_z : ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 + ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 =
            ((a₀ 0 : ℕ) : ℤ) ^ 4 + ((a₀ 1 : ℕ) : ℤ) ^ 4 + ((a₀ 2 : ℕ) : ℤ) ^ 4 + ((a₀ 3 : ℕ) : ℤ) ^ 4 := by
          exact_mod_cast hsum_a.trans hsum_a₀.symm
        have hM_z : (M_fn a : ℤ) = (M₀ : ℤ) := by
          dsimp [M₀, M_fn]
          dsimp only at hid_a hid_a₀
          rw [hid_a, hid_a₀, h1_z, h2_z, h4_z]
        exact_mod_cast hM_z
      let s1₀ := (fs12 a₀).1
      have h_sub_div : fiberP (fs12 a₀) ⊆
          (M₀.divisors ×ˢ M₀.divisors).image (fun dw ↦ (s1₀ - dw.1, s1₀ - dw.2)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, ha_filt, rfl⟩
        rcases Finset.mem_filter.mp ha_filt with ⟨ha, hfs⟩
        have hM_a := hM_eq a ha hfs
        rw [Finset.mem_image]
        let w0 := (a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)
        let w1 := (a 0 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)
        refine ⟨(w0, w1), ?_, ?_⟩
        · rw [Finset.mem_product]
          refine ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩
          · refine ⟨8 * ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) *
              ((a 0 : ℕ) + (a 1 : ℕ) + (a 3 : ℕ)) *
              ((a 0 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)), ?_⟩
            rw [← hM_a]; dsimp [M_fn, w0]; ring
          · refine ⟨8 * ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) *
              ((a 0 : ℕ) + (a 1 : ℕ) + (a 3 : ℕ)) *
              ((a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)), ?_⟩
            rw [← hM_a]; dsimp [M_fn, w1]; ring
        · have hs1 : s1₀ = (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ) := by
            have h1 := (Prod.mk.injEq _ _ _ _).mp hfs.symm
            dsimp [s1₀, fs12]
            rw [h1.1, Fin.sum_univ_four]
          dsimp [π01, w0, w1]
          ext <;> omega
      have h_card_nat : (fiberP (fs12 a₀)).card ≤ (M₀.divisors.card) ^ 2 := by
        calc (fiberP (fs12 a₀)).card
          _ ≤ ((M₀.divisors ×ˢ M₀.divisors).image (fun dw ↦ (s1₀ - dw.1, s1₀ - dw.2))).card :=
              Finset.card_le_card h_sub_div
          _ ≤ (M₀.divisors ×ˢ M₀.divisors).card := Finset.card_image_le
          _ = M₀.divisors.card * M₀.divisors.card := Finset.card_product _ _
          _ = (M₀.divisors.card) ^ 2 := (sq _).symm
      have h_div_M₀ : (M₀.divisors.card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 4) :=
        hdiv M₀ n hM₀_ge hM₀_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h_rpow2 : ((n : ℝ) ^ (ε / 4)) ^ 2 = (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      have h_card_real : ((fiberP (fs12 a₀)).card : ℝ) ≤ ((M₀.divisors.card : ℝ)) ^ 2 := by
        exact_mod_cast h_card_nat
      calc ((fiberP (fs12 a₀)).card : ℝ)
        _ ≤ (M₀.divisors.card : ℝ) ^ 2 := h_card_real
        _ ≤ (C₂ * (n : ℝ) ^ (ε / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h_div_M₀ 2
        _ = C₂ ^ 2 * ((n : ℝ) ^ (ε / 4)) ^ 2 := by ring
        _ = C₂ ^ 2 * (n : ℝ) ^ (ε / 2) := by rw [h_rpow2]
    calc ((S.image π01).card : ℝ)
      _ ≤ ∑ p ∈ S.image fs12, ((fiberP p).card : ℝ) := h_card_biUnion
      _ ≤ ∑ _p ∈ S.image fs12, (C₂ ^ 2 * (n : ℝ) ^ (ε / 2)) := Finset.sum_le_sum h_fiber_bound
      _ = ((S.image fs12).card : ℝ) * (C₂ ^ 2 * (n : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₂ ^ 2 * (n : ℝ) ^ (ε / 2) * ((S.image fs12).card : ℝ) := by ring
  have h1 := hpair n hn S hS
  have h_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image π01).card : ℝ) := h1
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (C₂ ^ 2 * (n : ℝ) ^ (ε / 2) * ((S.image fs12).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h_π_le (by positivity)
    _ = C₁ * C₂ ^ 2 * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image fs12).card : ℝ) := by ring
    _ = C₁ * C₂ ^ 2 * (n : ℝ) ^ ε * ((S.image fs12).card : ℝ) := by rw [h_rpow]

/-- Exact 4-variable Heron/Hadamard product identity for the four even-sign sums
`Z₀, Z₁, Z₂, Z₃`:
`Z₀ Z₁ Z₂ Z₃ = 2 (x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴) - (x₁² + x₂² + x₃² + x₄²)² + 8 x₁ x₂ x₃ x₄`. -/
theorem hadamard_heron_even_product_identity (x1 x2 x3 x4 : ℤ) :
    let Z0 := x1 + x2 + x3 + x4
    let Z1 := x1 + x2 - x3 - x4
    let Z2 := x1 - x2 + x3 - x4
    let Z3 := x1 - x2 - x3 + x4
    let L0 := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    let s4 := x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    Z0 * Z1 * Z2 * Z3 = 2 * s4 - L0 ^ 2 + 8 * x1 * x2 * x3 * x4 := by
  ring

/-- Exact 4-variable Heron/Hadamard product identity for the four odd-sign sums
`Y₀, Y₁, Y₂, Y₃`:
`Y₀ Y₁ Y₂ Y₃ = (x₁² + x₂² + x₃² + x₄²)² - 2 (x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴) + 8 x₁ x₂ x₃ x₄`. -/
theorem hadamard_heron_odd_product_identity (x1 x2 x3 x4 : ℤ) :
    let Y0 := -x1 + x2 + x3 + x4
    let Y1 := x1 - x2 + x3 + x4
    let Y2 := x1 + x2 - x3 + x4
    let Y3 := x1 + x2 + x3 - x4
    let L0 := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    let s4 := x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    Y0 * Y1 * Y2 * Y3 = L0 ^ 2 - 2 * s4 + 8 * x1 * x2 * x3 * x4 := by
  ring

/-- Exact 4-variable Hadamard fourth-power dual identity for `Z₀, Z₁, Z₂, Z₃` and `Y₀, Y₁, Y₂, Y₃`:
`Z₀⁴ + Z₁⁴ + Z₂⁴ + Z₃⁴ - 12 Y₀ Y₁ Y₂ Y₃ = 16 (x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴)`. -/
theorem hadamard_fourth_power_sum_even_identity (x1 x2 x3 x4 : ℤ) :
    let Z0 := x1 + x2 + x3 + x4
    let Z1 := x1 + x2 - x3 - x4
    let Z2 := x1 - x2 + x3 - x4
    let Z3 := x1 - x2 - x3 + x4
    let Y0 := -x1 + x2 + x3 + x4
    let Y1 := x1 - x2 + x3 + x4
    let Y2 := x1 + x2 - x3 + x4
    let Y3 := x1 + x2 + x3 - x4
    Z0 ^ 4 + Z1 ^ 4 + Z2 ^ 4 + Z3 ^ 4 - 12 * Y0 * Y1 * Y2 * Y3 =
      16 * (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) := by
  ring

/-- Exact 4-variable Hadamard fourth-power dual identity for `Y₀, Y₁, Y₂, Y₃` and `Z₀, Z₁, Z₂, Z₃`:
`Y₀⁴ + Y₁⁴ + Y₂⁴ + Y₃⁴ + 12 Z₀ Z₁ Z₂ Z₃ = 16 (x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴)`. -/
theorem hadamard_fourth_power_sum_odd_identity (x1 x2 x3 x4 : ℤ) :
    let Z0 := x1 + x2 + x3 + x4
    let Z1 := x1 + x2 - x3 - x4
    let Z2 := x1 - x2 + x3 - x4
    let Z3 := x1 - x2 - x3 + x4
    let Y0 := -x1 + x2 + x3 + x4
    let Y1 := x1 - x2 + x3 + x4
    let Y2 := x1 + x2 - x3 + x4
    let Y3 := x1 + x2 + x3 - x4
    Y0 ^ 4 + Y1 ^ 4 + Y2 ^ 4 + Y3 ^ 4 + 12 * Z0 * Z1 * Z2 * Z3 =
      16 * (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) := by
  ring

/-- Double Eisenstein-norm / sum-of-squares collapse identity for the sum of two fourth powers of
differences `(x₁ - x₂)⁴ + (x₃ - x₄)⁴`:
`((x₁ + x₂)² + 3(x₁ - x₂)²)² + ((x₃ + x₄)² + 3(x₃ - x₄)²)² = 8(x₁⁴ + x₂⁴ + x₃⁴ + x₄⁴) + 8((x₁ - x₂)⁴ + (x₃ - x₄)⁴)`. -/
theorem single_diff_fourth_powers_collapse_identity (x1 x2 x3 x4 : ℤ) :
    ((x1 + x2) ^ 2 + 3 * (x1 - x2) ^ 2) ^ 2 + ((x3 + x4) ^ 2 + 3 * (x3 - x4) ^ 2) ^ 2 =
      8 * (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) + 8 * ((x1 - x2) ^ 4 + (x3 - x4) ^ 4) := by
  ring

/-- Any finite set `S : Finset (Fin 4 → Fin (n + 1))` of representations of `n` as a sum of four
positive fourth powers has cardinality bounded by `C * n^ε` times the number of distinct values of
the single symmetric 3-sum product
`((a 0) + (a 1) + (a 2))((a 0) + (a 1) + (a 3))((a 0) + (a 2) + (a 3))((a 1) + (a 2) + (a 3))` on `S`. -/
theorem card_four_fourth_powers_le_mul_three_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∀ (S : Finset (Fin 4 → Fin (n + 1))),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε *
          ((S.image (fun a ↦
            ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) *
            ((a 0 : ℕ) + (a 1 : ℕ) + (a 3 : ℕ)) *
            ((a 0 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)) *
            ((a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)))).card : ℝ) := by
  have hε2 : 0 < ε / 2 := by linarith
  have hε32 : 0 < ε / 32 := by linarith
  rcases card_four_fourth_powers_le_mul_pair_image (ε / 2) hε2 with ⟨C₁, hC₁, hpair⟩
  rcases card_divisors_le_rpow_of_le (ε / 32) hε32 with ⟨C₀, hC₀, hdiv₀⟩
  let C₂ : ℝ := C₀ * (81 : ℝ) ^ (ε / 32)
  have hC₂_pos : 0 < C₂ := by positivity
  have hdiv : ∀ m N : ℕ, 1 ≤ m → m ≤ 81 * N ^ 4 →
      (m.divisors.card : ℝ) ≤ C₂ * (N : ℝ) ^ (ε / 8) := by
    intro m N hm hmn
    have hN1 : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hmn
      omega
    have h1 := hdiv₀ m (81 * N ^ 4) hm hmn
    have h_rpow : ((81 * N ^ 4 : ℕ) : ℝ) ^ (ε / 32) =
        (81 : ℝ) ^ (ε / 32) * (N : ℝ) ^ (ε / 8) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    calc (m.divisors.card : ℝ)
      _ ≤ C₀ * ((81 * N ^ 4 : ℕ) : ℝ) ^ (ε / 32) := h1
      _ = C₂ * (N : ℝ) ^ (ε / 8) := by dsimp [C₂]; rw [h_rpow]; ring
  refine ⟨C₁ * C₂ ^ 4, by positivity, fun n hn S hS ↦ ?_⟩
  let π01 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let fM3 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦
    ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) *
    ((a 0 : ℕ) + (a 1 : ℕ) + (a 3 : ℕ)) *
    ((a 0 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)) *
    ((a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ))
  have h_π_le : ((S.image π01).card : ℝ) ≤
      C₂ ^ 4 * (n : ℝ) ^ (ε / 2) * ((S.image fM3).card : ℝ) := by
    let fiberM : ℕ → Finset (ℕ × ℕ) :=
      fun M ↦ (S.filter (fun a ↦ fM3 a = M)).image π01
    have h_sub_biUnion : S.image π01 ⊆ (S.image fM3).biUnion fiberM := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨fM3 a, Finset.mem_image_of_mem fM3 ha, ?_⟩
      exact Finset.mem_image_of_mem π01 (Finset.mem_filter.mpr ⟨ha, rfl⟩)
    have h_card_biUnion : ((S.image π01).card : ℝ) ≤
        ∑ M ∈ S.image fM3, ((fiberM M).card : ℝ) := by
      have h_nat : (S.image π01).card ≤ ∑ M ∈ S.image fM3, (fiberM M).card :=
        le_trans (Finset.card_le_card h_sub_biUnion) Finset.card_biUnion_le
      exact_mod_cast h_nat
    have h_fiber_bound : ∀ M ∈ S.image fM3,
        ((fiberM M).card : ℝ) ≤ C₂ ^ 4 * (n : ℝ) ^ (ε / 2) := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨a₀, ha₀, rfl⟩
      let M₀ := fM3 a₀
      have ha₀_pos := (hS a₀ ha₀).1
      have hM₀_ge : 1 ≤ M₀ := by
        have hM₀_pos : 0 < M₀ := by
          dsimp [M₀, fM3]
          have h0 := ha₀_pos 0
          have h1 := ha₀_pos 1
          have h2 := ha₀_pos 2
          have h3 := ha₀_pos 3
          positivity
        omega
      have hM₀_le : M₀ ≤ 81 * n ^ 4 := by
        dsimp [M₀, fM3]
        have h0 : (a₀ 0 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 0).isLt
        have h1 : (a₀ 1 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 1).isLt
        have h2 : (a₀ 2 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 2).isLt
        have h3 : (a₀ 3 : ℕ) ≤ n := Nat.lt_succ_iff.mp (a₀ 3).isLt
        have f1 : (a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 2 : ℕ) ≤ 3 * n := by omega
        have f2 : (a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 3 : ℕ) ≤ 3 * n := by omega
        have f3 : (a₀ 0 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ) ≤ 3 * n := by omega
        have f4 : (a₀ 1 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ) ≤ 3 * n := by omega
        calc ((a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 2 : ℕ)) *
              ((a₀ 0 : ℕ) + (a₀ 1 : ℕ) + (a₀ 3 : ℕ)) *
              ((a₀ 0 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ)) *
              ((a₀ 1 : ℕ) + (a₀ 2 : ℕ) + (a₀ 3 : ℕ))
          _ ≤ (3 * n) * (3 * n) * (3 * n) * (3 * n) := by gcongr
          _ = 81 * n ^ 4 := by ring
      let D4 := (M₀.divisors ×ˢ M₀.divisors) ×ˢ (M₀.divisors ×ˢ M₀.divisors)
      have h_sub_div : fiberM M₀ ⊆
          D4.image (fun w ↦
            ((w.1.2 + w.2.1 + w.2.2 - 2 * w.1.1) / 3,
             (w.1.1 + w.2.1 + w.2.2 - 2 * w.1.2) / 3)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, ha_filt, rfl⟩
        rcases Finset.mem_filter.mp ha_filt with ⟨_ha, hM_a⟩
        rw [Finset.mem_image]
        let w0 := (a 1 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)
        let w1 := (a 0 : ℕ) + (a 2 : ℕ) + (a 3 : ℕ)
        let w2 := (a 0 : ℕ) + (a 1 : ℕ) + (a 3 : ℕ)
        let w3 := (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)
        refine ⟨((w0, w1), (w2, w3)), ?_, ?_⟩
        · dsimp [D4]
          rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
          refine ⟨⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩,
                  ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩⟩
          · refine ⟨w3 * w2 * w1, ?_⟩
            rw [← hM_a]; dsimp [fM3, w0, w1, w2, w3]; ring
          · refine ⟨w3 * w2 * w0, ?_⟩
            rw [← hM_a]; dsimp [fM3, w0, w1, w2, w3]; ring
          · refine ⟨w3 * w1 * w0, ?_⟩
            rw [← hM_a]; dsimp [fM3, w0, w1, w2, w3]; ring
          · refine ⟨w2 * w1 * w0, ?_⟩
            rw [← hM_a]; dsimp [fM3, w0, w1, w2, w3]; ring
        · dsimp [π01, w0, w1, w2, w3]
          ext <;> omega
      have h_card_nat : (fiberM M₀).card ≤ (M₀.divisors.card) ^ 4 := by
        calc (fiberM M₀).card
          _ ≤ (D4.image (fun w ↦
                ((w.1.2 + w.2.1 + w.2.2 - 2 * w.1.1) / 3,
                 (w.1.1 + w.2.1 + w.2.2 - 2 * w.1.2) / 3))).card :=
              Finset.card_le_card h_sub_div
          _ ≤ D4.card := Finset.card_image_le
          _ = (M₀.divisors.card * M₀.divisors.card) *
              (M₀.divisors.card * M₀.divisors.card) := by
              dsimp [D4]; rw [Finset.card_product, Finset.card_product]
          _ = (M₀.divisors.card) ^ 4 := by ring
      have h_div_M₀ : (M₀.divisors.card : ℝ) ≤ C₂ * (n : ℝ) ^ (ε / 8) :=
        hdiv M₀ n hM₀_ge hM₀_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h_rpow4 : ((n : ℝ) ^ (ε / 8)) ^ 4 = (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      have h_card_real : ((fiberM M₀).card : ℝ) ≤ ((M₀.divisors.card : ℝ)) ^ 4 := by
        exact_mod_cast h_card_nat
      calc ((fiberM M₀).card : ℝ)
        _ ≤ (M₀.divisors.card : ℝ) ^ 4 := h_card_real
        _ ≤ (C₂ * (n : ℝ) ^ (ε / 8)) ^ 4 := pow_le_pow_left₀ (by positivity) h_div_M₀ 4
        _ = C₂ ^ 4 * ((n : ℝ) ^ (ε / 8)) ^ 4 := by ring
        _ = C₂ ^ 4 * (n : ℝ) ^ (ε / 2) := by rw [h_rpow4]
    calc ((S.image π01).card : ℝ)
      _ ≤ ∑ M ∈ S.image fM3, ((fiberM M).card : ℝ) := h_card_biUnion
      _ ≤ ∑ _M ∈ S.image fM3, (C₂ ^ 4 * (n : ℝ) ^ (ε / 2)) := Finset.sum_le_sum h_fiber_bound
      _ = ((S.image fM3).card : ℝ) * (C₂ ^ 4 * (n : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₂ ^ 4 * (n : ℝ) ^ (ε / 2) * ((S.image fM3).card : ℝ) := by ring
  have h1 := hpair n hn S hS
  have h_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image π01).card : ℝ) := h1
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (C₂ ^ 4 * (n : ℝ) ^ (ε / 2) * ((S.image fM3).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h_π_le (by positivity)
    _ = C₁ * C₂ ^ 4 * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image fM3).card : ℝ) := by ring
    _ = C₁ * C₂ ^ 4 * (n : ℝ) ^ ε * ((S.image fM3).card : ℝ) := by rw [h_rpow]

/-- Exact 4-variable Heron / `ℤ[√-2]` norm identity:
`(x₁² + x₂² + x₃²)² + 2 (x₀²)² = 2 (x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴) + (x₁ + x₂ + x₃)(x₁ + x₂ - x₃)(x₁ - x₂ + x₃)(-x₁ + x₂ + x₃)`.
When `x₁ + x₂ = x₃`, the Heron product vanishes and `(x₁² + x₂² + x₃²)² + 2 (x₀²)² = 2 n`. -/
theorem heron_three_square_fourth_power_identity (x0 x1 x2 x3 : ℤ) :
    (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 + 2 * (x0 ^ 2) ^ 2 =
      2 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) +
        (x1 + x2 + x3) * (x1 + x2 - x3) * (x1 - x2 + x3) * (-x1 + x2 + x3) := by
  ring

/-- Master triality product identity for `P(t) = (L₀ - t²)² + 2 t⁴ - 2 s₄` across the coordinates
`(x₀, x₁, x₂, x₃)`, the even Hadamard sums `(Z₀, Z₁, Z₂, Z₃)`, and the odd Hadamard sums `(Y₀, Y₁, Y₂, Y₃)`:
`4096 ∏ P(xᵢ) = ∏ P(Zᵢ) = ∏ P(Yᵢ)`. -/
theorem three_sum_heron_master_product_identity (x0 x1 x2 x3 : ℤ) :
    let L0 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let s4 := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4
    let Z0 := x0 + x1 + x2 + x3
    let Z1 := x0 + x1 - x2 - x3
    let Z2 := x0 - x1 + x2 - x3
    let Z3 := x0 - x1 - x2 + x3
    let Y0 := -x0 + x1 + x2 + x3
    let Y1 := x0 - x1 + x2 + x3
    let Y2 := x0 + x1 - x2 + x3
    let Y3 := x0 + x1 + x2 - x3
    let P := fun t : ℤ ↦ (L0 - t ^ 2) ^ 2 + 2 * t ^ 4 - 2 * s4
    (4096 * (P x0 * P x1 * P x2 * P x3) = P Z0 * P Z1 * P Z2 * P Z3) ∧
    (4096 * (P x0 * P x1 * P x2 * P x3) = P Y0 * P Y1 * P Y2 * P Y3) := by
  dsimp only
  refine ⟨by ring, by ring⟩

/-- Universal Hadamard quartic polynomial identities for `Q_X(u) = ∏ (u - xᵢ²)`,
`Q_Z(u) = ∏ (u - Zᵢ²)`, and `Q_Y(u) = ∏ (u - Yᵢ²)`:
1. `Q_Z(u) - Q_Y(u) = -32 x₀ x₁ x₂ x₃ ((L₀ - u)² + 2 u² - 2 s₄)` (eliminating `E₃`), and
2. `Q_Z(u) + Q_Y(u) - 128 Q_X(u) = 2 (-63 u⁴ + 60 L₀ u³ + (36 s₄ - 30 L₀²) u² + 4 L₀ (L₀² - 2 s₄) u + (L₀² - 2 s₄)²)`
   (eliminating both `E₃` and `e₄`). -/
theorem hadamard_quartic_difference_identity (x0 x1 x2 x3 u : ℤ) :
    let L0 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let s4 := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4
    let Z0 := x0 + x1 + x2 + x3
    let Z1 := x0 + x1 - x2 - x3
    let Z2 := x0 - x1 + x2 - x3
    let Z3 := x0 - x1 - x2 + x3
    let Y0 := -x0 + x1 + x2 + x3
    let Y1 := x0 - x1 + x2 + x3
    let Y2 := x0 + x1 - x2 + x3
    let Y3 := x0 + x1 + x2 - x3
    let QX := (u - x0 ^ 2) * (u - x1 ^ 2) * (u - x2 ^ 2) * (u - x3 ^ 2)
    let QZ := (u - Z0 ^ 2) * (u - Z1 ^ 2) * (u - Z2 ^ 2) * (u - Z3 ^ 2)
    let QY := (u - Y0 ^ 2) * (u - Y1 ^ 2) * (u - Y2 ^ 2) * (u - Y3 ^ 2)
    (QZ - QY = -32 * x0 * x1 * x2 * x3 * ((L0 - u) ^ 2 + 2 * u ^ 2 - 2 * s4)) ∧
    (QZ + QY - 128 * QX =
      2 * (-63 * u ^ 4 + 60 * L0 * u ^ 3 + (36 * s4 - 30 * L0 ^ 2) * u ^ 2 +
        4 * L0 * (L0 ^ 2 - 2 * s4) * u + (L0 ^ 2 - 2 * s4) ^ 2)) := by
  dsimp only
  refine ⟨by ring, by ring⟩

/-- Mahler's 1936 identity for `k = 3`:
`(9 u⁴)³ + (3 u v³ - 9 u⁴)³ + (v⁴ - 9 u³ v)³ = v¹²`, disproving Hypothesis K for `k = 3`. -/
theorem mahler_three_cubes_identity (u v : ℤ) :
    (9 * u ^ 4) ^ 3 + (3 * u * v ^ 3 - 9 * u ^ 4) ^ 3 + (v ^ 4 - 9 * u ^ 3 * v) ^ 3 = v ^ 12 := by
  ring

/-- Euler-Rodrigues `SO(3)` rotation matrix row-norm and diagonal cofactor identities for
`L₀ = x₀² + x₁² + x₂² + x₃²` and `L₁, L₂, L₃`:
1. `L₁² + 4(x₁ x₂ - x₀ x₃)² + 4(x₁ x₃ + x₀ x₂)² = L₀²`,
2. `L₂² + 4(x₁ x₂ + x₀ x₃)² + 4(x₂ x₃ - x₀ x₁)² = L₀²`,
3. `L₃² + 4(x₁ x₃ - x₀ x₂)² + 4(x₂ x₃ + x₀ x₁)² = L₀²`,
4. `L₂ L₃ - L₀ L₁ = 4(x₂² x₃² - x₀² x₁²)`,
5. `L₁ L₃ - L₀ L₂ = 4(x₁² x₃² - x₀² x₂²)`,
6. `L₁ L₂ - L₀ L₃ = 4(x₁² x₂² - x₀² x₃²)`. -/
theorem euler_rodrigues_hadamard_identities (x0 x1 x2 x3 : ℤ) :
    let L0 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let L1 := x0 ^ 2 + x1 ^ 2 - x2 ^ 2 - x3 ^ 2
    let L2 := x0 ^ 2 - x1 ^ 2 + x2 ^ 2 - x3 ^ 2
    let L3 := x0 ^ 2 - x1 ^ 2 - x2 ^ 2 + x3 ^ 2
    (L1 ^ 2 + 4 * (x1 * x2 - x0 * x3) ^ 2 + 4 * (x1 * x3 + x0 * x2) ^ 2 = L0 ^ 2) ∧
    (L2 ^ 2 + 4 * (x1 * x2 + x0 * x3) ^ 2 + 4 * (x2 * x3 - x0 * x1) ^ 2 = L0 ^ 2) ∧
    (L3 ^ 2 + 4 * (x1 * x3 - x0 * x2) ^ 2 + 4 * (x2 * x3 + x0 * x1) ^ 2 = L0 ^ 2) ∧
    (L2 * L3 - L0 * L1 = 4 * (x2 ^ 2 * x3 ^ 2 - x0 ^ 2 * x1 ^ 2)) ∧
    (L1 * L3 - L0 * L2 = 4 * (x1 ^ 2 * x3 ^ 2 - x0 ^ 2 * x2 ^ 2)) ∧
    (L1 * L2 - L0 * L3 = 4 * (x1 ^ 2 * x2 ^ 2 - x0 ^ 2 * x3 ^ 2)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Lipschitz/Hurwitz quaternion pure-imaginary factorization of `4 (n_p * n_x - I₀²)` via
`U = P - X` and `V = P + X`: when `n_p = n_x`, `conj(U) * V` has real part `n_p - n_x = 0` and
imaginary part `2 (I₁ i + I₂ j + I₃ k)`. -/
theorem hurwitz_quaternion_im_product_identity (p0 p1 p2 p3 x0 x1 x2 x3 : ℤ) :
    let np := p0 ^ 4 + p1 ^ 4 + p2 ^ 4 + p3 ^ 4
    let nx := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4
    let I0 := p0 ^ 2 * x0 ^ 2 + p1 ^ 2 * x1 ^ 2 + p2 ^ 2 * x2 ^ 2 + p3 ^ 2 * x3 ^ 2
    let I1 := (p0 ^ 2 * x1 ^ 2 - p1 ^ 2 * x0 ^ 2) + (p2 ^ 2 * x3 ^ 2 - p3 ^ 2 * x2 ^ 2)
    let I2 := (p0 ^ 2 * x2 ^ 2 - p2 ^ 2 * x0 ^ 2) - (p1 ^ 2 * x3 ^ 2 - p3 ^ 2 * x1 ^ 2)
    let I3 := (p0 ^ 2 * x3 ^ 2 - p3 ^ 2 * x0 ^ 2) + (p1 ^ 2 * x2 ^ 2 - p2 ^ 2 * x1 ^ 2)
    let u0 := p0 ^ 2 - x0 ^ 2
    let u1 := p1 ^ 2 - x1 ^ 2
    let u2 := p2 ^ 2 - x2 ^ 2
    let u3 := p3 ^ 2 - x3 ^ 2
    let v0 := p0 ^ 2 + x0 ^ 2
    let v1 := p1 ^ 2 + x1 ^ 2
    let v2 := p2 ^ 2 + x2 ^ 2
    let v3 := p3 ^ 2 + x3 ^ 2
    (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = np + nx - 2 * I0) ∧
    (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = np + nx + 2 * I0) ∧
    (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 = np - nx) ∧
    (u0 * v1 - u1 * v0 + u2 * v3 - u3 * v2 = 2 * I1) ∧
    (u0 * v2 - u1 * v3 - u2 * v0 + u3 * v1 = 2 * I2) ∧
    (u0 * v3 + u1 * v2 - u2 * v1 - u3 * v0 = 2 * I3) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Sum of the three swapped `ℤ[√-2]` norms `K₁₂^{(1)}, K₁₂^{(2)}, K₁₂^{(3)}` is itself a single
`ℤ[√-2]` norm `(-x₀² + x₁² + x₂² + x₃²)² + 2 (x₀²)²`, and each difference `2(K₁₂ - K₃₄)` is
given by the Euler-Rodrigues expression `3 L_j L_k - L₀ L_i`. -/
theorem three_swapped_zsqrt2_norms_sum_identity (x0 x1 x2 x3 : ℤ) :
    let L0 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let L1 := x0 ^ 2 + x1 ^ 2 - x2 ^ 2 - x3 ^ 2
    let L2 := x0 ^ 2 - x1 ^ 2 + x2 ^ 2 - x3 ^ 2
    let L3 := x0 ^ 2 - x1 ^ 2 - x2 ^ 2 + x3 ^ 2
    let K12_1 := (x0 ^ 2 - x1 ^ 2) ^ 2 + 2 * (x2 * x3) ^ 2
    let K34_1 := (x2 ^ 2 - x3 ^ 2) ^ 2 + 2 * (x0 * x1) ^ 2
    let K12_2 := (x0 ^ 2 - x2 ^ 2) ^ 2 + 2 * (x1 * x3) ^ 2
    let K12_3 := (x0 ^ 2 - x3 ^ 2) ^ 2 + 2 * (x1 * x2) ^ 2
    (K12_1 + K12_2 + K12_3 = (-x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 + 2 * (x0 ^ 2) ^ 2) ∧
    (2 * (K12_1 - K34_1) = 3 * L2 * L3 - L0 * L1) := by
  dsimp only
  refine ⟨by ring, by ring⟩

end Erdos322
