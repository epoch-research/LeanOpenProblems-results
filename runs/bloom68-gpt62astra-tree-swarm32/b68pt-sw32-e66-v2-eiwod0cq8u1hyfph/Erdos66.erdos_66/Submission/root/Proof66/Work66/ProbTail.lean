import FormalConjecturesUtil

/-! # Exponents for concentrated profile statistics -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66
namespace ProbTail
open Real

/-- Upper-tail exponent with the dimensionless tilt `ε / 4`. -/
theorem upperExponent {μ T ε : ℝ} (hμ : 0 ≤ μ) (hμT : μ ≤ T) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    -(ε / 4) * (μ + ε*T) + (exp (ε / 4) - 1) * μ ≤ -(ε^2*T)/8 := by
  have hx : |ε / 4| ≤ 1 := (abs_le).mpr ⟨by linarith, by linarith⟩
  have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  nlinarith [mul_le_mul_of_nonneg_right hb hμ, mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hμT),
    mul_nonneg (sq_nonneg ε) (hμ.trans hμT)]

/-- Lower-tail exponent with the dimensionless tilt `-(ε / 4)`. -/
theorem lowerExponent {μ T ε : ℝ} (hμ : 0 ≤ μ) (hμT : μ ≤ T) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    -(-(ε / 4)) * (μ - ε*T) + (exp (-(ε / 4)) - 1) * μ ≤ -(ε^2*T)/8 := by
  have hx : |-(ε / 4)| ≤ 1 := (abs_le).mpr ⟨by linarith, by linarith⟩
  have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  nlinarith [mul_le_mul_of_nonneg_right hb hμ, mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hμT),
    mul_nonneg (sq_nonneg ε) (hμ.trans hμT)]

/-- A rare-event exponent. The given positive proxy `m` may exceed the true mean. -/
theorem sparseExponent {μ m u : ℝ} (hm : 0 < m) (hμm : μ ≤ m) (hmu : m < u) :
    -(log (u/m))*u + (exp (log (u/m)) - 1) * μ ≤ -u * (log (u/m) - 1) := by
  have h : 1 < u / m := (lt_div_iff₀ hm).mpr (by simpa using hmu)
  rw [exp_log (zero_lt_one.trans h)]
  have hp := mul_le_mul_of_nonneg_left hμm (sub_nonneg.mpr h.le)
  field_simp [hm.ne'] at hp ⊢
  nlinarith

open MeasureTheory Filter Set
open scoped ENNReal

section Profiles
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {P : ℕ → Type*} [∀ i, Fintype (P i)] {E : (i : ℕ) → P i → Set Ω} {b : ℕ → ℝ}

/-- Simultaneously exclude all bad profiles at every sufficiently large stage. The
profile sets need not themselves be independent or measurable. -/
theorem ae_eventually_all_profiles_good
    (hE : ∀ i p, μ.real (E i p) ≤ b i)
    (hs : Summable (fun i ↦ (Fintype.card (P i) : ℝ) * b i)) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ∀ p, ω ∉ E i p := by
  classical
  let U (i : ℕ) : Set Ω := ⋃ p, E i p
  have hU (i : ℕ) : μ.real (U i) ≤ (Fintype.card (P i) : ℝ) * b i := calc
    μ.real (U i) ≤ ∑ p, μ.real (E i p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : P i, b i := Finset.sum_le_sum (fun p _ ↦ hE i p)
    _ = _ := by simp
  have h' (i : ℕ) : μ (U i) ≤ ENNReal.ofReal ((Fintype.card (P i) : ℝ) * b i) := by
    simpa only [ofReal_measureReal (measure_ne_top μ (U i))] using ENNReal.ofReal_le_ofReal (hU i)
  have hBC := ae_eventually_notMem (μ := μ) (s := U)
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h'))
  simpa only [U, mem_iUnion, not_exists] using hBC

/-- Pullback through any stage-by-stage cover by the profile exceptional sets. -/
theorem ae_eventually_notMem_of_profile_cover {fail : ℕ → Set Ω}
    (hcover : ∀ i, fail i ⊆ ⋃ p, E i p)
    (hE : ∀ i p, μ.real (E i p) ≤ b i)
    (hs : Summable (fun i ↦ (Fintype.card (P i) : ℝ) * b i)) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∉ fail i := by
  filter_upwards [ae_eventually_all_profiles_good hE hs] with ω hω
  filter_upwards [hω] with i hi
  exact fun hf ↦ (not_exists.mpr hi) (mem_iUnion.mp (hcover i hf))

end Profiles
end ProbTail
end Erdos66
