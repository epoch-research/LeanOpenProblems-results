import FormalConjecturesUtil

/-! Quantitative binary flag separation for lexicographically spaced real weights. -/

namespace TokenLex

open Finset

private theorem geo_bound {R : ℝ} (hR : 10 ≤ R) (n : ℕ) :
    9 * ∑ k ∈ range n, R ^ k ≤ R ^ n := by
  have hpos : 0 < R := by linarith
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have hpow : 0 ≤ R ^ k := by positivity
    nlinarith [mul_nonneg hpow (sub_nonneg.mpr hR)]

/-- If two binary flag words differ, a quadratic error with coefficient at most
`3/5` is strictly smaller than the square of their coordinate difference.
Here `d` indicates the signed difference of the words. -/
theorem flag_sq {ι : Type*} (L : Finset ι) (rank : ι → ℕ) (hr : Function.Injective rank)
    {R : ℝ} (hR : 10 ≤ R) (d c : ι → ℝ) (hd : ∀ i ∈ L, |d i| = 0 ∨ |d i| = 1)
    (hn : ∃ i ∈ L, d i ≠ 0) (hc : ∀ i ∈ L, |c i| ≤ 3 / 5) :
    |∑ i ∈ L, d i * c i * (R ^ rank i) ^ 2| < (∑ i ∈ L, d i * R ^ rank i) ^ 2 := by
  classical
  have hpos : 0 < R := by linarith
  let K := L.filter fun i ↦ d i ≠ 0
  have hk (i : ι) : i ∈ K ↔ i ∈ L ∧ d i ≠ 0 := mem_filter
  have hnK : K.Nonempty := by
    obtain ⟨i, hi, hd⟩ := hn
    exact ⟨i, (hk i).mpr ⟨hi, hd⟩⟩
  obtain ⟨m, hm, hmax⟩ := K.exists_max_image rank hnK
  have hd1 {i : ι} (h : i ∈ K) : |d i| = 1 := by
    rcases hd i ((hk i).mp h).1 with h0 | h1
    · exact (((hk i).mp h).2 (abs_eq_zero.mp h0)).elim
    · exact h1
  let A := K.erase m
  let b := fun i ↦ R ^ rank i
  have hb (i : ι) : 0 < b i := pow_pos hpos _
  have hsub : A.image rank ⊆ range (rank m) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hne := (mem_erase.mp hj).1
    have hmem := (mem_erase.mp hj).2
    exact mem_range.mpr ((hmax j hmem).lt_of_ne fun h ↦ hne (hr h))
  have htail' : ∑ i ∈ A, b i ≤ ∑ k ∈ range (rank m), R ^ k := by
    change (∑ i ∈ A, R ^ rank i) ≤ _
    rw [← sum_image hr.injOn]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have htail : 9 * ∑ i ∈ A, b i ≤ b m := by
    dsimp only [b]
    linarith [geo_bound hR (rank m)]
  have hKsum : ∑ i ∈ K, b i = (∑ i ∈ A, b i) + b m := (sum_erase_add _ _ hm).symm
  have hdsum : ∑ i ∈ K, d i * b i = (∑ i ∈ A, d i * b i) + d m * b m :=
    (sum_erase_add _ _ hm).symm
  have habs : |∑ i ∈ A, d i * b i| ≤ ∑ i ∈ A, b i := calc
    _ ≤ ∑ i ∈ A, |d i * b i| := abs_sum_le_sum_abs ..
    _ = _ := sum_congr rfl fun i hi ↦ by rw [abs_mul, hd1 (mem_erase.mp hi).2,
                                                abs_of_pos (hb i), one_mul]
  have hmain : b m - |∑ i ∈ A, d i * b i| ≤ |∑ i ∈ K, d i * b i| := by
    rw [hdsum, add_comm]
    simpa only [sub_neg_eq_add, abs_neg, abs_mul, hd1 hm, abs_of_pos (hb m), one_mul] using
      abs_sub_abs_le_abs_sub (d m * b m) (-(∑ i ∈ A, d i * b i))
  have habslower : 8 * b m ≤ 9 * |∑ i ∈ K, d i * b i| := by linarith
  have htotal : 9 * ∑ i ∈ K, b i ≤ 10 * b m := by rw [hKsum]; linarith
  have ht : 0 ≤ ∑ i ∈ K, b i := sum_nonneg fun i _ ↦ (hb i).le
  have hcsum : |∑ i ∈ K, d i * c i * (b i)^2| ≤ (3 / 5) * (∑ i ∈ K, b i)^2 := calc
    _ ≤ ∑ i ∈ K, |d i * c i * (b i)^2| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ K, (3 / 5) * (b i)^2 := sum_le_sum fun i hi ↦ by
      rw [abs_mul, abs_mul, hd1 hi, abs_of_nonneg (sq_nonneg (b i)), one_mul]
      exact mul_le_mul_of_nonneg_right (hc i ((hk i).mp hi).1) (sq_nonneg _)
    _ = (3 / 5) * (∑ i ∈ K, (b i)^2) := (mul_sum ..).symm
    _ ≤ _ := by gcongr; exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ (hb i).le
  have hsquare := mul_self_le_mul_self (show 0 ≤ 9 * ∑ i ∈ K, b i by positivity) htotal
  have hsquare' := mul_self_le_mul_self (show 0 ≤ 8 * b m by positivity) habslower
  have hout : |∑ i ∈ K, d i * c i * (b i)^2| < (∑ i ∈ K, d i * b i)^2 := by
    have hz := sq_abs (∑ i ∈ K, d i * b i)
    nlinarith [sq_pos_of_pos (hb m)]
  simpa only [K, b, sum_filter_of_ne (show ∀ i ∈ L, d i * c i * (R ^ rank i)^2 ≠ 0 → d i ≠ 0 by
      intro i _ h ht; simp [ht] at h), sum_filter_of_ne (show ∀ i ∈ L, d i * R ^ rank i ≠ 0 → d i ≠ 0 by
      intro i _ h ht; simp [ht] at h)] using hout

/-- Subset form of `flag_sq`. In the points `(T, -T²+H)`, the linear functional
`(t,f) ↦ 2*T*t+f` thus strictly exposes `(T, -T²+H)`. -/
theorem subset_sq {ι : Type*} [DecidableEq ι] (S T : Finset ι) (hne : S ≠ T)
    (rank : ι → ℕ) (hr : Function.Injective rank) {R : ℝ} (hR : 10 ≤ R) (c : ι → ℝ)
    (hc : ∀ i ∈ S ∪ T, |c i| ≤ 3 / 5) :
    |(∑ i ∈ S, c i * (R ^ rank i) ^ 2) - (∑ i ∈ T, c i * (R ^ rank i) ^ 2)| <
      ((∑ i ∈ S, R ^ rank i) - (∑ i ∈ T, R ^ rank i))^2 := by
  classical
  let d : ι → ℝ := fun i ↦ (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have hd : ∀ i ∈ S ∪ T, |d i| = 0 ∨ |d i| = 1 := by
    intro i _; by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [d, hi, hj]
  have he : ∃ i ∈ S ∪ T, d i ≠ 0 := by
    by_contra! h
    apply hne
    ext i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T
    · simp [hs, ht]
    · have := h i (mem_union_left T hs)
      simp [d, hs, ht] at this
    · have := h i (mem_union_right S ht)
      simp [d, hs, ht] at this
    · simp [hs, ht]
  have hsum (f : ι → ℝ) : ∑ i ∈ S ∪ T, d i * f i = (∑ i ∈ S, f i) - (∑ i ∈ T, f i) := by
    simp [d, sub_mul, sum_sub_distrib, ite_mul, sum_ite_mem]
  have h := flag_sq (S ∪ T) rank hr hR d c hd he hc
  simp only [mul_assoc, hsum] at h
  exact h

/-- In particular all subset sums differ. The coefficient function can be
chosen identically zero. -/
theorem subset_sum_ne {ι : Type*} [DecidableEq ι] (S T : Finset ι) (hne : S ≠ T)
    (rank : ι → ℕ) (hr : Function.Injective rank) {R : ℝ} (hR : 10 ≤ R) :
    (∑ i ∈ S, R ^ rank i) ≠ (∑ i ∈ T, R ^ rank i) := by
  intro h
  have h' := subset_sq S T hne rank hr hR 0 (by intro i hi; norm_num)
  simpa [h] using h'

end TokenLex
