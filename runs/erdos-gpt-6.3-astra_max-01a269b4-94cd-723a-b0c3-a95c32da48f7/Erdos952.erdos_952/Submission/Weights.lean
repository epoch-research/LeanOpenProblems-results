import Submission.SieveData
/-! Sieve weights for a group of primes. -/
noncomputable section
namespace Moat.Sieve
open Finset
open scoped BigOperators

variable {I : Finset SP}

private theorem rate_le_one (A : Lists) (i : SP) : rate A i ≤ 1 := by
  have h : (A i).card ≤ i.p := by simpa [F, ZMod.card] using card_le_univ (A i)
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem pick_group (I : Finset SP) (A : Lists) (hr : 2 ≤ ∑ i ∈ I, rate A i) :
    ∃ J ⊆ I, 2 ≤ ∑ i ∈ J, rate A i ∧ ∑ i ∈ J, rate A i ≤ 3 := by
  let S := I.powerset.filter fun J ↦ 2 ≤ ∑ i ∈ J, rate A i
  have hS : S.Nonempty := ⟨I, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hr⟩⟩
  obtain ⟨J, hJ, hmin⟩ := exists_min_image S card hS
  obtain ⟨hsub, hsum⟩ := mem_filter.mp hJ
  have hJI := mem_powerset.mp hsub
  refine ⟨J, hJI, hsum, ?_⟩
  have hne : J.Nonempty := nonempty_of_ne_empty fun h ↦ by norm_num [h] at hsum
  obtain ⟨i, hi⟩ := hne
  have hlt : ∑ k ∈ J.erase i, rate A k < 2 := by
    by_contra! he
    exact (card_erase_lt_of_mem hi).not_ge (hmin (J.erase i)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i J).trans hJI), he⟩))
  rw [← sum_erase_add _ _ hi]
  linarith only [hlt, rate_le_one A i]

theorem weight (A : Lists) (hr : 2 ≤ ∑ i ∈ I, rate A i) :
    ∃ H : (i : SP) → F i → ℝ,
      (∀ i ∈ I, (𝔼 x, H i x) = 0) ∧ (∀ i ∈ I, ∀ x, |H i x| ≤ 1) ∧
      (∑ i ∈ I, 𝔼 x, (H i x)^2) ≤ (2:ℝ)⁻¹ ∧
      ∀ m : ℕ, (∀ i ∈ I, (m : F i) ∉ A i) → ∑ i ∈ I, H i m = 1 := by
  let μ := ∑ i ∈ I, rate A i
  have hμ : 0 < μ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hr
  let b (i : SP) (x : F i) : ℝ := if x ∈ A i then 1 else 0
  have hb (i : SP) : (𝔼 x, b i x) = rate A i := by
    dsimp only [b, rate]
    rw [avg_ind, filter_mem_eq_inter, univ_inter, card_univ, ZMod.card]
  refine ⟨fun i x ↦ (rate A i - b i x) / μ, ?_, ?_, ?_, ?_⟩
  · intro i _
    rw [← expect_div, expect_sub_distrib, Fintype.expect_const, hb, sub_self, zero_div]
  · intro i _ x
    rw [abs_div, abs_of_pos hμ]
    refine div_le_one_of_le₀ (le_trans ?_ hr) hμ.le
    have hn : 0 ≤ rate A i := by unfold rate; positivity
    rw [abs_le]
    dsimp only [b]
    split <;> constructor <;> linarith only [hn, rate_le_one A i]
  · have hvar (i : SP) : (𝔼 x, (rate A i - b i x)^2) ≤ rate A i := by
      have hb2 (x : F i) : b i x ^ 2 = b i x := by simp [b]
      simp_rw [sub_sq, hb2]
      rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, hb]
      nlinarith only [sq_nonneg (rate A i)]
    simp_rw [div_pow, ← expect_div]
    rw [← sum_div]
    calc
      _ ≤ μ / μ^2 := div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ hvar i) (sq_nonneg μ)
      _ = μ⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ (by norm_num) hr
  · intro m hm
    rw [← sum_div, div_eq_iff hμ.ne', one_mul]
    exact sum_congr rfl fun i hi ↦ by simp [b, hm i hi]

end Moat.Sieve
