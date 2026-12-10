import Submission.EG.GlobalDefs

/-! # Choosing a scale and counting vertices of high degree -/

open scoped Classical

namespace Research184

set_option exponentiation.threshold 1001

/-- The integer 1000th root gives a suitable scale for every sufficiently large `N`. -/
theorem scale_exists (t₀ : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ t ≥ max 6 t₀,
    t ^ 1000 ≤ N ∧ N ≤ t ^ 1001 := by
  refine ⟨(max (max 6 t₀) (2 ^ 1000)) ^ 1000, ?_⟩
  intro N hN
  let t := Nat.nthRoot 1000 N
  have hroot : max (max 6 t₀) (2 ^ 1000) ≤ t :=
    (Nat.le_nthRoot_iff (by decide : 1000 ≠ 0)).2 hN
  have hmin : max 6 t₀ ≤ t := (le_max_left ..).trans hroot
  have hpow : 2 ^ 1000 ≤ t := (le_max_right ..).trans hroot
  have ht : 6 ≤ t := (le_max_left ..).trans hmin
  refine ⟨t, hmin, Nat.pow_nthRoot_le (.inl (by decide)), ?_⟩
  calc
    N ≤ (t + 1) ^ 1000 := (Nat.lt_pow_nthRoot_add_one (by decide : 1000 ≠ 0) N).le
    _ ≤ (2 * t) ^ 1000 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 1000 * t ^ 1000 := mul_pow ..
    _ ≤ t * t ^ 1000 := Nat.mul_le_mul_right _ hpow
    _ = t ^ 1001 := (pow_succ' t 1000).symm

/-- A weight sum below one leaves at most `N / 6` vertices below the degree threshold. -/
theorem many_high {V : Type*} (S : Finset V) (d : V → ℕ) (t N : ℕ) (ht : 6 ≤ t)
    (hsize : t ^ 1000 ≤ N) (hS : N ≤ 3 * S.card) (hd : ∀ v ∈ S, 0 < d v)
    (hsmall : (∑ v ∈ S, weight (d v)) < 1) :
    N ≤ 6 * (S.filter (fun v => t ^ 980 ≤ d v)).card := by
  let L := S.filter fun v => d v < t ^ 980
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ((by decide : 1 ≤ 6).trans ht)
  have hpow : ((t : ℝ) ^ (980 : ℕ)) ^ (101 / 100 : ℝ) ≤ (t : ℝ) ^ (990 : ℕ) := by
    rw [← Real.rpow_ofNat _ 980, ← Real.rpow_mul (Nat.cast_nonneg t), ← Real.rpow_ofNat _ 990]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hweight (v : V) (hv : v ∈ L) : ((t : ℝ) ^ (990 : ℕ))⁻¹ ≤ weight (d v) := by
    obtain ⟨hvS, hvlt⟩ := Finset.mem_filter.mp hv
    have hpos : 0 < (d v : ℝ) := by exact_mod_cast hd v hvS
    have hle : (d v : ℝ) ≤ (t : ℝ) ^ (980 : ℕ) := by exact_mod_cast hvlt.le
    rw [weight, Real.rpow_neg hpos.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hpos _)
    exact (Real.rpow_le_rpow hpos.le hle (by norm_num : (0 : ℝ) ≤ 101 / 100)).trans hpow
  have hcount : (L.card : ℝ) / (t : ℝ) ^ (990 : ℕ) < 1 := calc
    _ = ∑ _ ∈ L, ((t : ℝ) ^ (990 : ℕ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ v ∈ L, weight (d v) := Finset.sum_le_sum hweight
    _ ≤ ∑ v ∈ S, weight (d v) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun v _ _ => Real.rpow_nonneg (Nat.cast_nonneg (d v)) _
    _ < 1 := hsmall
  have hL : L.card ≤ t ^ 990 := by
    exact_mod_cast ((div_lt_one (pow_pos (zero_lt_one.trans_le ht1) 990)).mp hcount).le
  have hsix : 6 * L.card ≤ N := calc
    6 * L.card ≤ 6 * t ^ 990 := Nat.mul_le_mul_left _ hL
    _ ≤ t ^ 10 * t ^ 990 := Nat.mul_le_mul_right _ (ht.trans (Nat.le_self_pow (by decide) t))
    _ = t ^ 1000 := (pow_add t 10 990).symm
    _ ≤ N := hsize
  have hsplit : (S.filter fun v => t ^ 980 ≤ d v).card + L.card = S.card := by
    simpa only [L, not_le] using
      Finset.card_filter_add_card_filter_not (s := S) (fun v => t ^ 980 ≤ d v)
  omega

end Research184
