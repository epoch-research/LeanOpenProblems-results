import Submission.WireRectDefs

/-! # Finite density records at the three-halves scale -/

namespace Erdos713.WireRect

open Finset Filter SimpleGraph Asymptotics
open scoped Classical

/-- A bounded sequence uses a uniform comparison constant. An unbounded one has
arbitrarily late actual prefix maxima; neither case requires convergence of the sequence. -/
private theorem often_prefix_bound (f : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hd : ∀ N, ∃ n ≥ N, c ≤ f n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N, ∃ n ≥ N, c ≤ f n ∧ ∀ m ≤ n, f m ≤ B * f n := by
  by_cases hb : ∃ A : ℝ, ∀ n, f n ≤ A
  · obtain ⟨A, hA⟩ := hb
    let B := max 1 (A / c)
    have hB : 1 ≤ B := le_max_left ..
    have hBc : A ≤ B * c := (div_le_iff₀ hc).mp (le_max_right ..)
    refine ⟨B, hB, fun N ↦ ?_⟩
    obtain ⟨n, hn, hcn⟩ := hd N
    exact ⟨n, hn, hcn, fun m _ ↦ (hA m).trans (hBc.trans
      (mul_le_mul_of_nonneg_left hcn (by linarith)))⟩
  · push Not at hb
    refine ⟨1, le_rfl, fun N ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := (range (N+1)).exists_max_image f (by simp)
    obtain ⟨t, ht⟩ := hb (max c (f i))
    obtain ⟨n, hn, hmax⟩ := (range (t+1)).exists_max_image f (by simp)
    have htn : f t ≤ f n := hmax t (by simp)
    have hni : f i < f n := ((le_max_right ..).trans_lt ht).trans_le htn
    have hN : N ≤ n := by
      by_contra! hsmall
      exact hni.not_ge (hi n (mem_range.mpr (by omega)))
    refine ⟨n, hN, ((le_max_left ..).trans ht.le).trans htn, fun m hm ↦ ?_⟩
    simpa using hmax m (mem_range.mpr (by have := mem_range.mp hn; omega))

/-- Write the actual `n^(3/2)` in the asymptotic hypothesis in square-root form. -/
theorem rpow_three_halves (n : ℕ) :
    (n : ℝ) ^ (3/2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Records of the *actual* extremal numbers. The same `B` works for all the selected
orders; `K` is their density, not a globally bounded parameter. -/
theorem exists_hereditary_record {W : Type*} (L : SimpleGraph W)
    (h : ¬ ((fun n : ℕ ↦ (extremalNumber n L : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (3/2 : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
      ∃ K : ℝ, c ≤ K ∧ (extremalNumber n L : ℝ) = K * (n : ℝ) * Real.sqrt n ∧
        ∀ m ≤ n, (extremalNumber m L : ℝ) ≤ B * K * (m : ℝ) * Real.sqrt m := by
  let w (n : ℕ) : ℝ := n * Real.sqrt n
  let f (n : ℕ) : ℝ := extremalNumber n L / w n
  have hw {n : ℕ} (hn : 0 < n) : 0 < w n := by dsimp [w]; positivity
  have hd : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N, c * w n < extremalNumber n L := by
    by_contra! hh
    apply h
    apply isLittleO_iff.mpr
    intro c hc
    obtain ⟨N, hN⟩ := hh c hc
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.norm_eq_abs, rpow_three_halves,
      abs_of_nonneg (show 0 ≤ (extremalNumber n L : ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (n : ℝ) * Real.sqrt n by positivity)] using hN n hn
  obtain ⟨c, hc, hd⟩ := hd
  have hd' (N : ℕ) : ∃ n ≥ N, c ≤ f n := by
    obtain ⟨n, hn, hcn⟩ := hd (max N 1)
    have hn' := le_trans (le_max_right N 1) hn
    exact ⟨n, (le_max_left ..).trans hn, (le_div_iff₀ (hw hn')).mpr hcn.le⟩
  obtain ⟨B, hB, hrec⟩ := often_prefix_bound f hc hd'
  have hz : extremalNumber 0 L = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    have he : G = ⊥ := Subsingleton.elim ..
    simp [he]
  have hid (m : ℕ) : f m * w m = extremalNumber m L := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [f, w, hz]
    · exact div_mul_cancel₀ _ (hw hm).ne'
  refine ⟨c, hc, B, hB, fun N ↦ ?_⟩
  obtain ⟨n, hn, hcn, hmax⟩ := hrec (max N 1)
  refine ⟨n, (le_max_left ..).trans hn, (le_max_right ..).trans hn, f n,
    hcn, by simpa [w, mul_assoc] using (hid n).symm, fun m hm ↦ ?_⟩
  rw [← hid m, mul_assoc (B * f n)]
  exact mul_le_mul_of_nonneg_right (hmax m hm) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

end Erdos713.WireRect
