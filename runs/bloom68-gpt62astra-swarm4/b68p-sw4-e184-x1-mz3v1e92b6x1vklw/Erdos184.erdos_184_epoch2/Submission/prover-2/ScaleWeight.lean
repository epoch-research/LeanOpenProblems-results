import FormalConjecturesUtil

/-!
# Scale selection and low-degree weights

The choice `α = 1 / 19998` gives `9999 * α = 1 / 2`. Consequently a positive
degree at most `24 * L ^ 9999` has weight at least `12 / t` when `10000 ≤ L` and
`6 * L ^ 10000 ≤ t`. For large `t` such an `L` can also ensure `t ≤ L ^ 10001`.
-/

namespace Erdos184.ScaleWeight

/-- The positive increment in the exponent of the inverse-degree weight. -/
noncomputable def α : ℝ := 1 / 19998

theorem alpha_pos : 0 < α := by norm_num [α]

private theorem coeff_bound : (24 : ℝ) ^ α ≤ 2 := calc
  (24 : ℝ) ^ α ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ α :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) alpha_pos.le
  _ = (2 : ℝ) ^ (5 * α) := (Real.rpow_mul (by norm_num) _ _).symm
  _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [α])
  _ = 2 := Real.rpow_one _

/-- At the low-degree cutoff, the inverse-degree weight is at least `12 / t`.
Only the lower size bound on `t` is needed here. -/
theorem weight_bound {L t d : ℕ} (hL : 10000 ≤ L) (ht : 6 * L ^ 10000 ≤ t)
    (hd : 0 < d) (hcut : d ≤ 24 * L ^ 9999) :
    (12 : ℝ) / t ≤ (d : ℝ) ^ (-1 - α) := by
  have h₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcut' : (d : ℝ) ≤ 24 * (L : ℝ) ^ 9999 := by exact_mod_cast hcut
  have hhalf : ((L : ℝ) ^ (9999 : ℕ)) ^ α = √(L : ℝ) := by
    rw [← Real.rpow_natCast _ 9999, ← Real.rpow_mul h₀, Real.sqrt_eq_rpow]
    norm_num [α]
  have hpow : (d : ℝ) ^ α ≤ 2 * √(L : ℝ) := calc
    _ ≤ (24 * (L : ℝ) ^ (9999 : ℕ)) ^ α := Real.rpow_le_rpow hd₀.le hcut' alpha_pos.le
    _ = (24 : ℝ) ^ α * √(L : ℝ) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (24 : ℝ)) (pow_nonneg h₀ _), hhalf]
    _ ≤ 2 * √(L : ℝ) := mul_le_mul_of_nonneg_right coeff_bound (Real.sqrt_nonneg _)
  have hsq : (96 : ℝ) ^ 2 ≤ L := (by norm_num : (96 : ℝ) ^ 2 ≤ 10000).trans (by exact_mod_cast hL)
  have hroot : 96 * √(L : ℝ) ≤ L := calc
    _ ≤ √(L : ℝ) * √(L : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hsq) (Real.sqrt_nonneg _)
    _ = (L : ℝ) := Real.mul_self_sqrt h₀
  have hprod : 12 * (d : ℝ) ^ (1 + α) ≤ (t : ℝ) := calc
    _ = 12 * (d : ℝ) * (d : ℝ) ^ α := by rw [Real.rpow_add hd₀, Real.rpow_one, mul_assoc]
    _ ≤ 12 * (24 * (L : ℝ) ^ 9999) * (2 * √(L : ℝ)) := by gcongr
    _ = 6 * ((L : ℝ) ^ 9999 * (96 * √(L : ℝ))) := by ring
    _ ≤ 6 * ((L : ℝ) ^ 9999 * L) := by gcongr
    _ = 6 * (L : ℝ) ^ 10000 := by rw [pow_succ (L : ℝ) 9999]
    _ ≤ (t : ℝ) := by exact_mod_cast ht
  have hw : 0 < (d : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hd₀ _
  have ht₀ : 0 < (t : ℝ) := (mul_pos (by norm_num : 0 < (12 : ℝ)) hw).trans_le hprod
  rw [show -1 - α = -(1 + α) by ring, Real.rpow_neg hd₀.le, ← one_div]
  exact (div_le_div_iff₀ ht₀ hw).mpr (by simpa only [one_mul] using hprod)

-- Keep the exponent symbolic: in particular, the proof never computes `2 ^ 10000`.
private theorem exists_scale (p : ℕ) (hp : p ≠ 0) :
    ∃ N : ℕ, ∀ t ≥ N, ∃ L : ℕ, 10000 ≤ L ∧ 6 * L ^ p ≤ t ∧ t ≤ L ^ (p + 1) := by
  have base_le (k : ℕ) : k ≤ 6 * k ^ p :=
    (Nat.le_self_pow hp k).trans (Nat.le_mul_of_pos_left _ (by decide))
  let M := max 10000 (6 * 2 ^ p)
  refine ⟨6 * M ^ p, ?_⟩
  intro t ht
  let P := fun k : ℕ ↦ 6 * k ^ p ≤ t
  let L := Nat.findGreatest P t
  have hMt : M ≤ t := (base_le M).trans ht
  have hML : M ≤ L := Nat.le_findGreatest (P := P) hMt ht
  have hLt : P L := Nat.findGreatest_spec (P := P) hMt ht
  have hL : 10000 ≤ L := (le_max_left ..).trans hML
  have hcoeff : 6 * 2 ^ p ≤ L := (le_max_right ..).trans hML
  have hnext : t < 6 * (L + 1) ^ p := by
    apply lt_of_not_ge
    intro h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self L)
      ((base_le (L + 1)).trans h) h
  refine ⟨L, hL, hLt, ?_⟩
  calc
    t ≤ 6 * (L + 1) ^ p := hnext.le
    _ ≤ 6 * (2 * L) ^ p := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _)
    _ = (6 * 2 ^ p) * L ^ p := by rw [mul_pow, mul_assoc]
    _ ≤ L * L ^ p := Nat.mul_le_mul_right _ hcoeff
    _ = L ^ (p + 1) := (pow_succ' L p).symm

/-- Every sufficiently large size admits a scale in the required range and the
corresponding pointwise lower bound on low-degree weights. -/
theorem exists_threshold : ∃ N : ℕ, ∀ t ≥ N, ∃ L : ℕ,
    10000 ≤ L ∧ 6 * L ^ 10000 ≤ t ∧ t ≤ L ^ 10001 ∧
    (∀ d : ℕ, 0 < d → d ≤ 24 * L ^ 9999 → (12 : ℝ) / t ≤ (d : ℝ) ^ (-1 - α)) := by
  obtain ⟨N, hN⟩ := exists_scale 10000 (by decide)
  refine ⟨N, ?_⟩
  intro t ht
  obtain ⟨L, hL, hLt, htL⟩ := hN t ht
  rw [show (10000 : ℕ) + 1 = 10001 from rfl] at htL
  exact ⟨L, hL, hLt, htL, fun _ hd hcut ↦ weight_bound hL hLt hd hcut⟩

/-- If `Q` has total weight less than one, the low-degree vertices in any subset
`S` of `Q` number at most `t / 12` (stated without natural-number division).
The last hypothesis is exactly the pointwise estimate from `exists_threshold`. -/
theorem low_count {V : Type*} {S Q : Finset V} {d : V → ℕ} {t L : ℕ}
    (hSQ : S ⊆ Q) (hd : ∀ v ∈ Q, 0 < d v)
    (hlight : (∑ v ∈ Q, (d v : ℝ) ^ (-1 - α)) < 1) (ht : 0 < t)
    (hcut : ∀ k : ℕ, 0 < k → k ≤ 24 * L ^ 9999 → (12 : ℝ) / t ≤ (k : ℝ) ^ (-1 - α)) :
    12 * (S.filter fun v ↦ d v ≤ 24 * L ^ 9999).card ≤ t := by
  let T := S.filter fun v ↦ d v ≤ 24 * L ^ 9999
  have hTQ : T ⊆ Q := (Finset.filter_subset _ _).trans hSQ
  have hs : (T.card : ℝ) * (12 / (t : ℝ)) < 1 := calc
    _ = ∑ _ ∈ T, (12 : ℝ) / t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ T, (d v : ℝ) ^ (-1 - α) := Finset.sum_le_sum fun v hv ↦
      hcut (d v) (hd v (hTQ hv)) (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ Q, (d v : ℝ) ^ (-1 - α) := Finset.sum_le_sum_of_subset_of_nonneg hTQ
      fun v _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg (d v)) _
    _ < 1 := hlight
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr ht), one_mul, mul_comm] at hs
  exact_mod_cast hs.le

end Erdos184.ScaleWeight
