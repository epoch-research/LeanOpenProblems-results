import Submission.Core

/-! # From integer scales to the dense-cover bound -/

namespace EG184.Scale

/-- Consecutive `k`th powers are within a factor of two once `t ≥ 2k`.
Apply Bernoulli's inequality to `t / (t + 1) = 1 - 1 / (t + 1)`. -/
private lemma succ_pow_le_two_mul {k t : ℕ} (ht : 2 * k ≤ t) :
    (t + 1) ^ k ≤ 2 * t ^ k := by
  have hpos : 0 < (t : ℝ) + 1 := by positivity
  have htk : 2 * (k : ℝ) ≤ t := by exact_mod_cast ht
  have hr : 0 ≤ (t : ℝ) / (t + 1) := by positivity
  have h : (1 : ℝ) ≤ 2 * ((t : ℝ) / (t + 1)) ^ k := calc
    _ ≤ 2 * (1 + (k : ℝ) * ((t : ℝ) / (t + 1) - 1)) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow ((by norm_num : (-1 : ℝ) ≤ 0).trans hr) k) (by norm_num)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hpos k), one_mul] at h
  exact_mod_cast h

/-- Choose the largest `t` satisfying `t ^ k ≤ n`. For `n ≥ T ^ k`, this
scale is at least `T`, and the next power already exceeds `n`. -/
private lemma exists_scale {k T n : ℕ} (hk : k ≠ 0) (hT : 2 * k ≤ T) (hn : T ^ k ≤ n) :
    ∃ t ≥ T, t ^ k ≤ n ∧ n ≤ 2 * t ^ k := by
  let fits (s : ℕ) := s ^ k ≤ n
  let t := Nat.findGreatest fits n
  have hTn : T ≤ n := (Nat.le_self_pow hk T).trans hn
  have ht : T ≤ t := Nat.le_findGreatest hTn hn
  have hnext : n < (t + 1) ^ k := lt_of_not_ge fun h ↦
    (Nat.not_succ_le_self t) (Nat.le_findGreatest ((Nat.le_self_pow hk _).trans h) h)
  exact ⟨t, ht, Nat.findGreatest_spec (P := fits) hTn hn,
    hnext.le.trans (succ_pow_le_two_mul (hT.trans ht))⟩

/-- The real degree threshold at size `n` dominates the integer threshold
at any scale with `t ^ 1000 ≤ n`, since `1000 * 0.999 = 999`. -/
private lemma scale_degree_le {t n : ℕ} (h : t ^ 1000 ≤ n) :
    (t : ℝ) ^ (999 : ℕ) ≤ (n : ℝ) ^ (0.999 : ℝ) := calc
  _ = ((t : ℝ) ^ (1000 : ℕ)) ^ (0.999 : ℝ) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    norm_num
  _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

/-- A uniform bound on all sufficiently large integer scales gives the
hypothesis of `EG184.Reduction.global_of_dense_cover`, with the same cost constant. -/
theorem dense_cover_of_scale
    (scaled : ∃ K T0 : ℕ, ∀ t ≥ T0, ∀ (A S : Finset ℕ) (E : Edges),
      t ^ 1000 ≤ A.card → A.card ≤ 2 * t ^ 1000 → S ⊆ A → Supported A E → Loopless E →
      Covers S E → (∀ v ∈ S, t ^ 999 ≤ degree E v) → cost E ≤ K * A.card) :
    ∃ K N : ℕ, ∀ (A S : Finset ℕ) (E : Edges),
      N ≤ A.card → S ⊆ A → Supported A E → Loopless E → Covers S E →
      (∀ v ∈ S, (A.card : ℝ) ^ (0.999 : ℝ) ≤ (degree E v : ℝ)) → cost E ≤ K * A.card := by
  obtain ⟨K, T0, hK⟩ := scaled
  refine ⟨K, (max T0 2000) ^ 1000, ?_⟩
  intro A S E hn hSA hs hl hc hd
  obtain ⟨t, ht, hlo, hhi⟩ := exists_scale (by decide) (le_max_right T0 2000) hn
  apply hK t ((le_max_left T0 2000).trans ht) A S E hlo hhi hSA hs hl hc
  intro v hv
  exact_mod_cast (scale_degree_le hlo).trans (hd v hv)

end EG184.Scale
