import FormalConjecturesUtil

/-! # Scale estimates for the packing argument -/

namespace Erdos713.RoughNum

open Filter

/-- At the square-root scale, the surviving rows pay for both the quadratic removal budget
and any fixed linear copy budget. -/
theorem pack_budget {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (H M : ℕ) (hH : 0 < H) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ d N R T : ℕ,
      (d : ℝ) ≤ K * Real.sqrt (n : ℝ) → ⌊lam * (n : ℝ)⌋₊ < R → R ≤ H * T →
      N ≤ 3 * d → T ≤ N ^ 3 → 4 < SimpleGraph.triangleRemovalBound e * N ∧
        e * (N : ℝ) ^ 2 + 10 * M * N ≤ T := by
  let a : ℝ := lam / H
  let C : ℝ := 3 * K
  let e : ℝ := (a / 2) / C ^ 2
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have ha : 0 < a := div_pos hlam hHr
  have hC : 0 < C := mul_pos (by norm_num) hK
  have he : 0 < e := div_pos (half_pos ha) (sq_pos_of_pos hC)
  have hscale : e * C ^ 2 = a / 2 := div_mul_cancel₀ _ (pow_ne_zero _ hC.ne')
  have hb := SimpleGraph.triangleRemovalBound_pos he
  refine ⟨e, he, ?_⟩
  have hn : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hq : Tendsto (fun n : ℕ => (a / 2) * Real.sqrt (n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos ha)
  filter_upwards [hn.eventually_ge_atTop ((4 / SimpleGraph.triangleRemovalBound e) ^ 3),
    hq.eventually_ge_atTop (10 * (M : ℝ) * C)] with n hcube hcost
  intro d N R T hd hfloor hR hN hT
  have hrows : a * (n : ℝ) < T := by
    rw [show a * (n : ℝ) = (lam * (n : ℝ)) / H by dsimp [a]; ring]
    apply (div_lt_iff₀ hHr).2
    rw [mul_comm (T : ℝ)]
    exact (Nat.lt_of_floor_lt hfloor).trans_le (by exact_mod_cast hR)
  have hsize : (N : ℝ) ≤ C * Real.sqrt (n : ℝ) := calc
    (N : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast hN
    _ ≤ 3 * (K * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm
  constructor
  · by_contra! hsmall
    have hcap : (N : ℝ) ≤ 4 / SimpleGraph.triangleRemovalBound e :=
      (le_div_iff₀ hb).2 (by simpa [mul_comm] using hsmall)
    have hbound : (T : ℝ) ≤ (4 / SimpleGraph.triangleRemovalBound e) ^ 3 := calc
      (T : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast hT
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg N) hcap 3
    exact (not_lt_of_ge (hbound.trans hcube)) hrows
  · have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hquad : e * (N : ℝ) ^ 2 ≤ (a / 2) * (n : ℝ) := calc
      e * (N : ℝ) ^ 2 ≤ e * (C * Real.sqrt (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hsize 2) he.le
      _ = (a / 2) * (n : ℝ) := by
        rw [mul_pow, ← mul_assoc, hscale, hsq]
    have hlinear : 10 * (M : ℝ) * (N : ℝ) ≤ (a / 2) * (n : ℝ) := calc
      10 * (M : ℝ) * (N : ℝ) ≤ 10 * (M : ℝ) * (C * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (10 * (M : ℝ) * C) * Real.sqrt (n : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ ((a / 2) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcost (Real.sqrt_nonneg _)
      _ = (a / 2) * (n : ℝ) := by rw [mul_assoc, ← sq, hsq]
    linarith only [hquad, hlinear, hrows]

end Erdos713.RoughNum
