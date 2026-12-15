import Submission.Spreading

/-!
# Uniform non-concentration of divisors of polynomial values

For each value, the band in which we count divisors can be chosen separately.
First we transfer exceptional sets for the logarithmic root measure to the
weighted small-divisor majorant.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped ArithmeticFunction.sigma

namespace Erdos975

variable {f : ℤ[X]} {ε : ℝ}

lemma weight_transfer (hd : f.natDegree ≠ 0) (hi : Irreducible f) (k : ℕ)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop, mass f N P ≤ δ * log N →
      ∑ d ∈ withProp N P, divWeight k N d * rootWt f d ≤ ε * log N := by
  obtain ⟨B,hB,h⟩ := logRoots_le hd hi
  obtain ⟨C,hC,h'⟩ := divWeight_tight f hd hi k (show 0 < ε / (4 * B) by positivity)
  refine ⟨ε / (2 * C), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), log_N_atTop.eventually_ge_atTop 1] with N hN hN'
  intro P hP
  have h₁ : logRoots f N ≤ B * (2 * log N) :=
    (h N).trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
  calc
    _ ≤ C * mass f N P + ε / (4 * B) * logRoots f N :=
      h' N hN _ (fun _ hd => (mem_withProp.mp hd).1)
    _ ≤ C * (ε / (2 * C) * log N) + ε / (4 * B) * (B * (2 * log N)) :=
      add_le_add (mul_le_mul_of_nonneg_left hP hC.le)
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
    _ = _ := by field_simp; ring

/-- Transfer estimates from the logarithmic measure on moduli to the
polynomial values. An exceptional value has only exceptional small divisors. -/
lemma rare_divisor_transfer (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop, mass f N P ≤ δ * log N →
      ∀ g : ℕ → ℝ, ∀ t : ℝ, 0 ≤ t →
      (∀ n ≤ N, g n ≤ σ 0 (polyVal f n)) →
      (∀ n ≤ N, ∀ d ∈ (polyVal f n).divisors, d ≤ N → ¬ P d →
        g n ≤ (σ 0 (polyVal f n) : ℝ) / (t+1)) →
      ∑ n ∈ Iic N, g n ≤ tauSum f N / (t+1) + ε * scale N := by
  classical
  let k := f.natDegree + 1
  obtain ⟨B,hB,hmaj⟩ := divisor_majorant k
  obtain ⟨δ,hδ,ht⟩ := weight_transfer hd hi k (show 0 < ε / (2*B) by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), ht, polyVal_bound_uniform hd hpos]
    with N hN hW hpoly
  intro P hP g t ht' hg hgood
  let W (d : ℕ) := if P d then divWeight k N d else 0
  have hw (d : ℕ) : 0 ≤ W d := by unfold W; split_ifs <;> simp [divWeight_nonneg]
  have he : (∑ d ∈ Icc 1 N, W d * ((rho f d : ℝ) / d)) =
      ∑ d ∈ withProp N P, divWeight k N d * rootWt f d := by
    simp only [withProp, sum_filter, rootWt, W, ite_mul, zero_mul]
  calc
    _ ≤ ∑ n ∈ Iic N, ((σ 0 (polyVal f n) : ℝ) / (t+1) +
        B * ∑ d ∈ (polyVal f n).divisors with d ≤ N, W d) := by
      apply sum_le_sum
      intro n hn
      have hn' := mem_Iic.mp hn
      by_cases h : ∀ d ∈ (polyVal f n).divisors, d ≤ N → P d
      · refine (hg n hn').trans (le_add_of_nonneg_of_le (by positivity) ?_)
        refine (hmaj _ _ hN (hpoly _ hn')).trans ?_
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact sum_le_sum fun d hd => le_of_eq (if_pos (h d (mem_filter.mp hd).1
          (mem_filter.mp hd).2)).symm
      · push Not at h
        obtain ⟨d,hd,hd',hd''⟩ := h
        exact (hgood n hn' d hd hd' hd'').trans
          (le_add_of_nonneg_right (mul_nonneg hB.le (sum_nonneg (fun _ _ => hw _))))
    _ ≤ tauSum f N / (t+1) + B * (2 * N * (ε / (2*B) * log N)) := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((weighted_small_bound f N W hw).trans ?_) hB.le)
      rw [he]
      exact mul_le_mul_of_nonneg_left (hW P hP) (by positivity)
    _ = _ := by rw [scale]; congr 1; field_simp

/-- Arbitrarily short bands on the `log N` scale contain arbitrarily small
mass, uniformly in the location of the bands, even if it depends on `n`. -/
theorem narrow_divisor_bound (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hε : 0 < ε) :
    ∃ α > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ S : ℕ → Finset ℕ,
      (∀ n ≤ N, S n ⊆ (polyVal f n).divisors ∧ Narrow α N (S n)) →
      (∑ n ∈ Iic N, (#(S n) : ℝ)) ≤ ε * scale N := by
  obtain ⟨δ,hδ,htransfer⟩ := rare_divisor_transfer hd hi hpos (half_pos hε)
  obtain ⟨_,B,_,hB⟩ := tauSum_order hd hi hpos
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
    (B / (ε/2))).exists
  have hr' : B / (2:ℝ)^r ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ (half_pos hε)).mp hr
  obtain ⟨α,hα,hspread⟩ := spread_mass hd hi r hδ
  refine ⟨α,hα,?_⟩
  filter_upwards [htransfer,hB,hspread,scale_atTop.eventually_gt_atTop 0] with N h₁ h₂ h₃ hN
  intro S hS
  have he : (2:ℝ)^r - 1 + 1 = 2^r := sub_add_cancel ..
  calc
    _ ≤ tauSum f N / ((2:ℝ)^r - 1 + 1) + ε / 2 * scale N := by
      refine h₁ _ h₃ _ _ (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ?_ ?_
      · intro n hn
        rw [ArithmeticFunction.sigma_zero_apply]
        exact Nat.cast_le.mpr (card_le_card (hS n hn).1)
      · intro n hn d hd _ h
        have h' := (not_not.mp h) _ (Nat.dvd_of_mem_divisors hd) _ (hS n hn).1 (hS n hn).2
        rw [he, le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast h'
    _ ≤ ε / 2 * scale N + ε / 2 * scale N := by
      rw [he]
      refine add_le_add ?_ le_rfl
      calc
        _ ≤ B * scale N / (2:ℝ)^r := div_le_div_of_nonneg_right
          ((div_le_iff₀ hN).mp h₂.2) (by positivity)
        _ = B / (2:ℝ)^r * scale N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr' hN.le
    _ = _ := by ring

end Erdos975
