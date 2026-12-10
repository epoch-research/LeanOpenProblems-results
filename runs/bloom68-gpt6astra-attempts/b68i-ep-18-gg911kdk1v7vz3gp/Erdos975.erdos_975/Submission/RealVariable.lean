import FormalConjecturesUtil

/-!
# Removing the real-variable floor normalization

The existence of the limit in Erdős 975 is equivalent to the corresponding
limit of the partial sums at natural arguments. No sign or monotonicity
assumption on the partial sums is needed for this reduction.
-/

open Filter
open scoped Topology

namespace Erdos975

lemma tendsto_log_floor_div_log :
    Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((⌊x⌋₊ : ℝ) / x)) atTop (𝓝 0) := by
    simpa using (tendsto_nat_floor_div_atTop (R := ℝ)).log (by norm_num)
  have hlim : Tendsto
      (fun x : ℝ ↦ Real.log ((⌊x⌋₊ : ℝ) / x) / Real.log x + 1)
      atTop (𝓝 1) := by
    simpa using (hlog.div_atTop Real.tendsto_log_atTop).add_const 1
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
  have hf0 : (⌊x⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.floor_pos.mpr hx.le).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_div hf0 hx0, sub_div, div_self hl0, sub_add_cancel]

lemma tendsto_floor_mul_log_div :
    Tendsto
      (fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / (x * Real.log x))
      atTop (𝓝 1) := by
  simpa only [one_mul, div_mul_div_comm] using
    (tendsto_nat_floor_div_atTop (R := ℝ)).mul tendsto_log_floor_div_log

/-- A floor-indexed function normalized by `x log x` has a limit if and only if
its values at natural arguments have the same normalized limit. -/
theorem tendsto_floor_normalized_iff (A : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ A ⌊x⌋₊ / (x * Real.log x)) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ A N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 c) := by
  constructor
  · intro h
    simpa only [Function.comp_def, Nat.floor_natCast] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro h
    have hlim := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
      tendsto_floor_mul_log_div
    simp only [mul_one] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hf2 : 2 ≤ ⌊x⌋₊ := by
      simpa using Nat.floor_mono hx
    have hf1 : (1 : ℝ) < (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (show 1 < ⌊x⌋₊ by omega)
    have hf0 : (⌊x⌋₊ : ℝ) ≠ 0 := (lt_trans zero_lt_one hf1).ne'
    have hl0 : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hf1).ne'
    exact div_mul_div_cancel₀ (mul_ne_zero hf0 hl0)

/-- Eventually equal summands give partial sums differing by a fixed constant. -/
lemma partial_sum_difference_eventually_constant (a b : ℕ → ℝ)
    (h : a =ᶠ[atTop] b) :
    ∃ d : ℝ, ∀ᶠ N : ℕ in atTop,
      (∑ n ≤ N, a n) - (∑ n ≤ N, b n) = d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ Finset.range N, (a n - b n), eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro m hm
  rw [← Finset.sum_sub_distrib, ← Nat.range_succ_eq_Iic]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  apply sub_eq_zero.mpr
  apply hN i
  simpa only [Finset.mem_range, not_lt] using hi

lemma nat_mul_log_tendsto_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- A finite change to the summands is negligible after normalization by `N log N`. -/
lemma partial_sum_difference_normalized_tendsto_zero (a b : ℕ → ℝ)
    (h : a =ᶠ[atTop] b) :
    Tendsto
      (fun N : ℕ ↦ ((∑ n ≤ N, a n) - (∑ n ≤ N, b n)) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := partial_sum_difference_eventually_constant a b h
  have hlim : Tendsto (fun N : ℕ ↦ d / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop nat_mul_log_tendsto_atTop
  apply hlim.congr'
  filter_upwards [hd] with N hN
  rw [hN]

/-- Finite changes to the summands preserve a normalized partial-sum limit. -/
theorem tendsto_normalized_sum_iff_of_eventuallyEq (a b : ℕ → ℝ)
    (h : a =ᶠ[atTop] b) (c : ℝ) :
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, a n) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 c) ↔
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, b n) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 c) := by
  have hdiff := partial_sum_difference_normalized_tendsto_zero a b h
  constructor
  · intro ha
    have hlim := ha.sub hdiff
    simp only [sub_zero] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun N ↦ by dsimp; ring
  · intro hb
    have hlim := hb.add hdiff
    simp only [add_zero] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun N ↦ by dsimp; ring

end Erdos975
