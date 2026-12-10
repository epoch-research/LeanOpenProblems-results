import FormalConjecturesUtil

/-! # Sparse table rates against an exponentially large AP family -/
namespace Erdos138.DamageRates

theorem choose_damage_rates (A : ℝ) : ∃ Lh Lj : ℕ, 5 ≤ Lh ∧ Lh ≤ Lj ∧
    (∀ k : ℕ, 0 < k →
      8 * Real.exp (A*k) * (2 * Real.sqrt (1/(Lh:ℝ))) ^ ((k:ℝ)/40) < 1/4 ∧
      8 * Real.exp (A*k) * (1/(Lj:ℝ)) ^ ((k:ℝ)/(40*Lh)) < 1/4) := by
  let E := 40 * (A + 100)
  obtain ⟨Lh,hLh⟩ := exists_nat_ge (max (5:ℝ) (4*(Real.exp E)^2))
  have hh : 5 ≤ Lh := by exact_mod_cast (le_max_left _ _).trans hLh
  have hh1 : 0 < (Lh:ℝ) := by exact_mod_cast (show 0<Lh by omega)
  have hh2 : 4*(Real.exp E)^2 ≤ (Lh : ℝ) := (le_max_right _ _).trans hLh
  obtain ⟨Lj,hLj⟩ := exists_nat_ge (max (Lh:ℝ) (Real.exp (E*Lh)))
  have hj : Lh ≤ Lj := by exact_mod_cast (le_max_left _ _).trans hLj
  have hb1 : 2*Real.sqrt (1/(Lh:ℝ)) ≤ Real.exp (-E) := by
    have h0 := one_div_le_one_div_of_le (show (0:ℝ)<4*(Real.exp E)^2 by positivity) hh2
    rw [Real.exp_neg]
    have h2 : Real.sqrt (1/(Lh:ℝ)) ≤ (Real.exp E)⁻¹ / 2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, h0.trans ?_⟩
      apply le_of_eq
      ring
    linarith
  have hb2 : 1/(Lj:ℝ) ≤ Real.exp (-(E*Lh)) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) ((le_max_right _ _).trans hLj)
  refine ⟨Lh,Lj,hh,hj,?_⟩
  intro k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have H : 8*Real.exp (-(100*(k:ℝ))) < 1/4 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (100*(k:ℝ))]
  suffices hpow :
      (2 * Real.sqrt (1/(Lh:ℝ))) ^ ((k:ℝ)/40) ≤ Real.exp (-(A+100)*(k:ℝ)) ∧
      (1/(Lj:ℝ)) ^ ((k:ℝ)/(40*Lh)) ≤ Real.exp (-(A+100)*(k:ℝ)) by
    have head : 8 * Real.exp (A*k) * Real.exp (-(A+100)*(k:ℝ)) = 8 * Real.exp (-(100*(k:ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    exact ⟨(mul_le_mul_of_nonneg_left hpow.1 (by positivity)).trans_lt (head ▸ H),
      (mul_le_mul_of_nonneg_left hpow.2 (by positivity)).trans_lt (head ▸ H)⟩
  constructor
  · calc _ ≤ Real.exp (-E) ^ ((k:ℝ)/40) := Real.rpow_le_rpow (by positivity) hb1 (by positivity)
         _ = _ := by rw [← Real.exp_mul]; congr 1; dsimp [E]; ring
  · calc _ ≤ Real.exp (-(E*Lh)) ^ ((k:ℝ)/(40*Lh)) := Real.rpow_le_rpow (by positivity) hb2 (by positivity)
         _ = _ := by rw [← Real.exp_mul]; congr 1; dsimp [E]; field_simp
end Erdos138.DamageRates
