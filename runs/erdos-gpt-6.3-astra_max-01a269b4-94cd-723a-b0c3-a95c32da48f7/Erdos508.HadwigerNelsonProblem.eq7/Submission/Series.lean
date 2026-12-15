import FormalConjecturesUtil

/-! # Almost sure convergence from geometric integral bounds -/

namespace Erdos508.Average
open Filter Topology MeasureTheory
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma ae_summable {F : ℕ → Ω → ℝ} (pos : ∀ n ω, 0 ≤ F n ω)
    (m : ∀ n, Measurable (F n)) (int : ∀ n, Integrable (F n) μ)
    (h : Summable fun n => ∫ ω, F n ω ∂μ) : ∀ᵐ ω ∂μ, Summable fun n => F n ω := by
  have q : (∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂μ) ≠ ⊤ := by
    have e (n) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ) = ENNReal.ofReal (∫ ω, F n ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (int n) (ae_of_all _ (pos n))).symm
    rw [lintegral_tsum (fun n => (m n).ennreal_ofReal.aemeasurable)]
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (pos n)) h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (m n).ennreal_ofReal) q] with ω hω
  simpa only [ENNReal.toReal_ofReal (pos _ ω)] using ENNReal.summable_toReal hω.ne

def err (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma err_pos (n) : 0 < err n := by unfold err; positivity
lemma err_le (n) : err n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma ae_zero {F : ℕ → Ω → ℝ} (pos : ∀ n ω, 0 ≤ F n ω)
    (m : ∀ n, Measurable (F n)) (int : ∀ n, Integrable (F n) μ)
    (h : ∀ n, (∫ ω, F n ω ∂μ) ≤ err n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
  have q := Summable.of_nonneg_of_le (fun n => integral_nonneg (pos n)) h summable_geometric_two
  exact (ae_summable pos m int q).mono fun _ hw => hw.tendsto_atTop_zero

lemma ae_converge [IsProbabilityMeasure μ] {F : ℕ → Ω → ℝ}
    (m : ∀ n, Measurable (F n)) (int : ∀ n, Integrable (F n) μ)
    (int' : ∀ n, Integrable (fun ω => (F n ω - F (n+1) ω)^2) μ)
    (h : ∀ n, (∫ ω, (F n ω - F (n+1) ω)^2 ∂μ) ≤ 6 * err n ^ 2) :
    ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n => F n ω) atTop (𝓝 y) := by
  let D (n : ℕ) (ω : Ω) := dist (F n ω) (F (n+1) ω)
  have d (n : ℕ) : Integrable (D n) μ := by
    simpa only [D,dist_eq_norm_sub,Pi.sub_apply] using ((int n).sub (int (n+1))).norm
  have a (n) : (∫ ω, D n ω ∂μ) ≤ 7 * err n := by
    have t (ω) : err n * D n ω ≤ (F n ω - F (n+1) ω)^2 + err n ^ 2 := by
      unfold D
      rw [Real.dist_eq]
      nlinarith [sq_nonneg (|F n ω - F (n+1) ω| - err n),sq_abs (F n ω - F (n+1) ω)]
    apply le_of_mul_le_mul_left _ (err_pos n)
    have e := integral_mono ((d n).const_mul (err n)) ((int' n).add (integrable_const (err n ^ 2))) t
    simp only [Pi.add_apply] at e
    rw [integral_const_mul,integral_add (int' n) (integrable_const _),integral_const,
      probReal_univ,one_smul] at e
    nlinarith [h n]
  have b := ae_summable (F := D) (fun _ _ => dist_nonneg) (fun n => (m n).dist (m _)) d
    (Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => dist_nonneg)) a
      (summable_geometric_two.mul_left 7))
  filter_upwards [b] with ω hω
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hω)

end
end Erdos508.Average
