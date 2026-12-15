import Submission.Lift
/-! # Exponent choice for the distance estimate -/
noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset
open scoped EuclideanGeometry
variable {d : ℕ}
open Filter in
lemma dist_est {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, (m : ℝ) < (n : ℝ)^((2:ℝ)/d - ε) →
        ∃ L : ℝ, 1 ≤ L ∧ 5 * (8 * (m : ℝ) + 1) ≤ L ∧ (n : ℝ) ^ 2 ≤ L^d ∧
          (n : ℝ) ≤ 10 * L^(d-1) ∧ ((m : ℝ)+1) * (C * fee L d d η) < (n : ℝ)^4 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  let δ := min ε (1 / (d : ℝ))
  let α := (2 : ℝ) / d
  have hδ : 0 < δ := lt_min he (by positivity)
  have hδα : δ ≤ α :=
    (min_le_right ε (1 / (d : ℝ))).trans (div_le_div_of_nonneg_right (by norm_num) hd0.le)
  have hα : 0 < α := hδ.trans_le hδα
  have hαd : α * d = 2 := div_mul_cancel₀ _ hd0.ne'
  have hαd' : 1 ≤ α * ((d - 1 : ℕ) : ℝ) := by
    have hα1 : α ≤ 1 := (div_le_one hd0).mpr (by linarith)
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, mul_sub, hαd, mul_one]
    linarith
  -- The loss in the fee uses only half of the saving δ.
  let η := δ * d / 4
  let t := ((d + d - 1 : ℕ) : ℝ) + η
  have hexp : α - δ + α * t = 4 - δ / 2 := by
    dsimp only [t, η]
    rw [Nat.cast_sub (by omega : 1 ≤ d + d), Nat.cast_add, Nat.cast_one]
    linear_combination (2 + δ / 4) * hαd
  refine ⟨η, by positivity, ?_⟩
  intro C hC
  let K := 2 * (C * (45 : ℝ) ^ t)
  have hlarge : ∀ᶠ n : ℕ in atTop, K < (n : ℝ) ^ (δ / 2) :=
    ((tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop K)
  filter_upwards [eventually_ge_atTop 1, hlarge] with n hn hK
  intro m hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hmδ : (m : ℝ) ≤ (n : ℝ) ^ (α - δ) :=
    hm.le.trans (Real.rpow_le_rpow_of_exponent_le hn1 (sub_le_sub_left (min_le_left _ _) α))
  have hm1 : (m : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (α - δ) := by
    linarith only [hmδ, Real.one_le_rpow hn1 (sub_nonneg.mpr hδα)]
  have hmα : (m : ℝ) ≤ (n : ℝ) ^ α :=
    hmδ.trans (Real.rpow_le_rpow_of_exponent_le hn1 (sub_le_self _ hδ.le))
  let L := 45 * (n : ℝ) ^ α
  have hbase : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα.le
  have hL : (n : ℝ) ^ α ≤ L := by
    dsimp only [L]
    linarith only [hbase]
  refine ⟨L, hbase.trans hL, ?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    linarith only [hbase, hmα]
  · calc
      (n : ℝ) ^ 2 = ((n : ℝ) ^ α) ^ d := by
        rw [← Real.rpow_mul_natCast hn0.le, hαd, Real.rpow_two]
      _ ≤ L ^ d := pow_le_pow_left₀ (by positivity) hL _
  · calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (α * ((d - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hαd'
      _ = ((n : ℝ) ^ α) ^ (d - 1) := Real.rpow_mul_natCast hn0.le _ _
      _ ≤ L ^ (d - 1) := pow_le_pow_left₀ (by positivity) hL _
      _ ≤ 10 * L ^ (d - 1) := le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hfee : fee L d d η = (45 : ℝ) ^ t * (n : ℝ) ^ (α * t) := by
      calc
        fee L d d η = L ^ t := by
          dsimp only [fee, t]
          rw [Real.rpow_add (by positivity : 0 < L), Real.rpow_natCast]
        _ = _ := by
          rw [Real.rpow_mul hn0.le]
          exact Real.mul_rpow (by norm_num) (by positivity)
    rw [hfee]
    calc
      _ ≤ 2 * (n : ℝ) ^ (α - δ) * (C * ((45 : ℝ) ^ t * (n : ℝ) ^ (α * t))) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = K * (n : ℝ) ^ (4 - δ / 2) := by
        rw [← hexp, Real.rpow_add hn0]
        dsimp only [K]
        ac_rfl
      _ < (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (4 - δ / 2) :=
        mul_lt_mul_of_pos_right hK (by positivity)
      _ = (n : ℝ) ^ 4 := by
        rw [← Real.rpow_add hn0, show δ / 2 + (4 - δ / 2) = ((4 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
end Erdos1083.Dist
