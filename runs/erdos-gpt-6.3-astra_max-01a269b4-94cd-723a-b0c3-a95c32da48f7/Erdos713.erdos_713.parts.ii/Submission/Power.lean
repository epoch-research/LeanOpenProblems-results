import Mathlib

/-!
## Comparing monomials in an extremal function and its argument

It suffices to have matching power bounds along unbounded sets of orders, which
need not even be the same for the upper and the lower bound.
-/

open Filter Asymptotics Topology

namespace Erdos713

variable {f : ℕ → ℝ} {α c : ℝ}

/-- Normalization of the power law, using a positive leading coefficient. -/
lemma tendsto_normalize (hc : 0 < c)
    (hf : f ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    Tendsto (fun n => f n / (n : ℝ) ^ α) atTop (𝓝 c) := by
  have h : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have ht := (isEquivalent_iff_tendsto_one h).mp hf
  have hl := ht.mul_const c
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  field_simp

/-- If `f n / n^α → c`, rescale `n^a (f n)^b` at its predicted exponent. -/
lemma tendsto_normalize_monomial (a : ℝ) (b : ℕ)
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ α) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * (f n) ^ b / (n : ℝ) ^ (a + α * b))
      atTop (𝓝 (c ^ b)) := by
  apply (hf.pow b).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_add hn', Real.rpow_mul_natCast hn'.le, div_pow]
  field_simp

lemma tendsto_normalize_at_larger_power {γ : ℝ} (hlt : α < γ)
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ α) atTop (𝓝 c)) :
    Tendsto (fun n => f n / (n : ℝ) ^ γ) atTop (𝓝 0) := by
  have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hf.mul hz
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub hn']
  field_simp

/-- Compare the growth exponents of two sequences. -/
lemma slope_le {g : ℕ → ℝ} {γ c' : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ α) atTop (𝓝 c))
    (hg : Tendsto (fun n => g n / (n : ℝ) ^ γ) atTop (𝓝 c'))
    (hle : ∃ᶠ n in atTop, f n ≤ g n) : α ≤ γ := by
  by_contra! h
  have hz := tendsto_normalize_at_larger_power h hg
  obtain ⟨n, he, hlt⟩ := (hle.and_eventually (hz.eventually_lt hf hc)).exists
  exact (not_lt_of_ge (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n : ℝ) ^ α))) hlt

/-- A power bound over an unbounded set of orders is enough for an upper bound on `α`. -/
lemma upper_of_monomial {a C : ℝ} {b : ℕ} (hc : 0 < c)
    (hf : f ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (h : ∃ᶠ n in atTop, f n ^ b ≤ C * (n : ℝ) ^ a) : α * b ≤ a := by
  have hf' := tendsto_normalize_monomial 0 b (tendsto_normalize hc hf)
  simp only [Real.rpow_zero, one_mul, zero_add] at hf'
  refine slope_le (by positivity : 0 < c ^ b) hf' ?_ h (c' := C)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

/-- A power bound over an unbounded set of orders is enough for a lower bound on `α`. -/
lemma lower_of_monomial {a C : ℝ} {b : ℕ} (hc : 0 < c)
    (hf : f ~[atTop] (fun n => c * (n : ℝ) ^ α)) (hC : 0 < C)
    (h : ∃ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ f n ^ b) : a ≤ α * b := by
  have hf' := tendsto_normalize_monomial 0 b (tendsto_normalize hc hf)
  simp only [Real.rpow_zero, one_mul, zero_add] at hf'
  refine slope_le hC ?_ hf' h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

lemma rational_of_monomial_bounds {a b : ℕ} {C₁ C₂ : ℝ} (hc : 0 < c)
    (hf : f ~[atTop] (fun n => c * (n : ℝ) ^ α)) (hb : 0 < b) (hC : 0 < C₁)
    (hl : ∃ᶠ n : ℕ in atTop, C₁ * (n : ℝ) ^ a ≤ f n ^ b)
    (hu : ∃ᶠ n : ℕ in atTop, f n ^ b ≤ C₂ * (n : ℝ) ^ a) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  simp_rw [← Real.rpow_natCast _ a] at hl hu
  refine ⟨(a : ℚ) / b, ?_⟩
  push_cast
  exact (div_eq_iff (by positivity : (b : ℝ) ≠ 0)).mpr <|
    le_antisymm (lower_of_monomial hc hf hC hl) (upper_of_monomial hc hf hu)

end Erdos713
