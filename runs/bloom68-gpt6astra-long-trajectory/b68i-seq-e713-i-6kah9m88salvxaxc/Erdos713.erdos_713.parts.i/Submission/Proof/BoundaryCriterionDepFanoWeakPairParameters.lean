import Submission.Proof.BoundaryCriterionDepFanoWeakPairMoments

/-! Numerical W parameters, with an exact cubic equation instead of committing
to a particular library notation for a cube root. No graph count is postulated. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Numerical data in Theorem W. `q` is the positive square root of the original
host order and `τ` is the nonnegative cube root of the displayed error. -/
structure Parameters (n : ℕ) where
  q : ℝ
  τ : ℝ
  δ : ℝ
  ρ : ℝ
  q_pos : 0 < q
  q_sq : q^2 = n
  tau_nonneg : 0 ≤ τ
  delta_nonneg : 0 ≤ δ
  rho_nonneg : 0 ≤ ρ
  cube : τ^3 = 4*δ + ρ + 1/q
  small : τ ≤ 1/20

namespace Parameters
variable {n : ℕ} (p : Parameters n)

lemma tau_pos : 0 < p.τ := by
  have h : 0 < 1/p.q := one_div_pos.mpr p.q_pos
  have hcube := p.cube
  have hd := p.delta_nonneg
  have hr := p.rho_nonneg
  by_contra! ht
  have hz : p.τ = 0 := le_antisymm ht p.tau_nonneg
  rw [hz] at hcube
  simp only [zero_pow (by decide : (3 : ℕ) ≠ 0)] at hcube
  linarith

lemma inv_q_le : 1/p.q ≤ p.τ^3 := by
  have := p.cube
  linarith [p.delta_nonneg,p.rho_nonneg]

lemma rho_le : p.ρ ≤ p.τ^3 := by
  have hi : 0 ≤ 1/p.q := le_of_lt (one_div_pos.mpr p.q_pos)
  linarith [p.cube,p.delta_nonneg]

lemma delta_le : 4*p.δ ≤ p.τ^3 := by
  have hi : 0 ≤ 1/p.q := le_of_lt (one_div_pos.mpr p.q_pos)
  linarith [p.cube,p.rho_nonneg]

lemma cube_le : p.τ^3 ≤ 1/8000 := by
  calc
    p.τ^3 ≤ (1/20 : ℝ)^3 := pow_le_pow_left₀ p.tau_nonneg p.small 3
    _ = 1/8000 := by norm_num

lemma q_large : 8000 ≤ p.q := by
  have h := (div_le_iff₀ p.q_pos).mp (p.inv_q_le.trans p.cube_le)
  linarith

lemma tau_le_one : p.τ ≤ 1 := le_trans p.small (by norm_num)

lemma two_cube_le_tau : 2*p.τ^3 ≤ p.τ := by
  have hsq : p.τ^2 ≤ (1/20 : ℝ)^2 := pow_le_pow_left₀ p.tau_nonneg p.small 2
  have h := mul_le_mul_of_nonneg_left hsq p.tau_nonneg
  nlinarith [p.tau_nonneg]

lemma two_le_tau_mul_q : 2 ≤ p.τ*p.q := by
  have h : 1 ≤ p.τ^3*p.q := (div_le_iff₀ p.q_pos).mp p.inv_q_le
  have hh := mul_le_mul_of_nonneg_right p.two_cube_le_tau p.q_pos.le
  nlinarith

lemma q_eq_sqrt : p.q = Real.sqrt (n : ℝ) := by
  rw [← p.q_sq,Real.sqrt_sq p.q_pos.le]

lemma cube_mul_four : p.τ^3*p.q^4 = (4*p.δ+p.ρ)*p.q^4+p.q^3 := by
  rw [p.cube]
  field_simp [ne_of_gt p.q_pos]

lemma cleanup_density_factor : 2*p.δ + 2*(1+p.τ)*p.τ ≤ 3*p.τ := by
  have hsq : p.τ^2 ≤ (1/20 : ℝ)*p.τ := by
    nlinarith [mul_nonneg p.tau_nonneg (sub_nonneg.mpr p.small)]
  have hc := p.two_cube_le_tau
  have hd := p.delta_le
  nlinarith

lemma cleanup_uncovered_factor : p.τ^3 + 2*p.τ + (1+p.τ)^2*p.τ ≤ 4*p.τ := by
  have hsq : p.τ^2 ≤ (1/20 : ℝ)*p.τ := by
    nlinarith [mul_nonneg p.tau_nonneg (sub_nonneg.mpr p.small)]
  have hc : p.τ^3 ≤ (1/400 : ℝ)*p.τ := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.tau_nonneg p.small 2) p.tau_nonneg
    nlinarith
  nlinarith

/-- The literal ceiling used to pad the three pencils. -/
def order : ℕ := ⌈(1+p.τ)*p.q⌉₊

lemma order_lower : (1+p.τ)*p.q ≤ p.order := Nat.le_ceil _

lemma q_le_order : p.q ≤ p.order := by
  have h := p.order_lower
  have hn := mul_nonneg p.tau_nonneg p.q_pos.le
  nlinarith

lemma order_pos : 0 < p.order := by
  have h := p.q_le_order
  have hq := p.q_pos
  exact_mod_cast (show (0 : ℝ) < p.order by linarith)

lemma order_upper : (p.order : ℝ) ≤ (1+2*p.τ)*p.q := by
  have hn : 0 ≤ (1+p.τ)*p.q := mul_nonneg (by linarith [p.tau_nonneg]) p.q_pos.le
  have h := Nat.ceil_lt_add_one hn
  change (p.order : ℝ) < (1+p.τ)*p.q+1 at h
  linarith [p.two_le_tau_mul_q]

lemma order_le_eleven_tenths : (p.order : ℝ) ≤ (11/10)*p.q := by
  have h := mul_le_mul_of_nonneg_right p.small p.q_pos.le
  linarith [p.order_upper]

lemma padding_gap : (p.order : ℝ)+1-(1-3*p.τ)*p.q ≤ 5*p.τ*p.q := by
  have hn : 0 ≤ (1+p.τ)*p.q := mul_nonneg (by linarith [p.tau_nonneg]) p.q_pos.le
  have h := Nat.ceil_lt_add_one hn
  change (p.order : ℝ) < (1+p.τ)*p.q+1 at h
  linarith [p.two_le_tau_mul_q]

end Parameters

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The variance and uncovered-pair losses share a single budget. This implies
both separate bounds used in W, and avoids any monotonicity substitution in a
quadratic expression of the edge count. -/
theorem variance_add_U_le (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    variance G p.q + (U G : ℝ) ≤ p.τ^3*p.q^4 := by
  have hv := variance_identity G p.q
  rw [← p.q_sq] at hv
  have hc : 2-4*p.q ≤ 0 := by linarith [p.q_large]
  have hm := mul_le_mul_of_nonpos_left he hc
  have hq : 0 ≤ p.q^3 := pow_nonneg p.q_pos.le _
  have hd := mul_nonneg p.delta_nonneg hq
  have hbudget := p.cube_mul_four
  nlinarith [sq_nonneg p.q]

theorem variance_le (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) : variance G p.q ≤ p.τ^3*p.q^4 := by
  have h := variance_add_U_le G p he hXi
  have hu : (0 : ℝ) ≤ U G := Nat.cast_nonneg _
  linarith

theorem uncovered_le (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) : (U G : ℝ) ≤ p.τ^3*p.q^4 := by
  have h := variance_add_U_le G p he hXi
  linarith [variance_nonneg G p.q]

end BoundaryCriterionDepFanoWeakPair
