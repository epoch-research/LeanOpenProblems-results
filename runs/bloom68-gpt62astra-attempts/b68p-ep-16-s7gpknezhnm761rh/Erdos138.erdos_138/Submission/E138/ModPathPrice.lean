import Submission.E138.ModPathBounds

/-! # Fixed-rate parameter choices and raw exponential prices

These are just scale comparisons. No geometric, checksum, or mask-counting
statement is used as a hypothesis or proved here. -/

open Filter

namespace E138.ModPath

/-- The Taylor order in the parameter recipe. -/
noncomputable def taylorOrder (θ : ℝ) : ℕ := ⌈2/θ⌉₊

/-- Choose `θ` first to pay the grid, then `γ` after the order is fixed, and
finally the dimension to cover the interval. `b` and `f` are independent
positive budgets, not assumptions about any particular counting theorem. -/
structure Rates (A b f θ γ : ℝ) (m : ℕ) : Prop where
  theta_pos : 0 < θ
  theta_le_one : θ ≤ 1
  gamma_pos : 0 < γ
  gamma_lt_one : γ < 1
  dim_pos : 0 < m
  dim_lower : A+1 ≤ (m:ℝ)*γ
  dim_upper : (m:ℝ)*γ < A+2
  grid_price : 4*(m:ℝ)*(θ*γ) < min b f / 4
  fine_price : (2+4*((taylorOrder θ:ℝ)+1))*γ < f/4

theorem exists_rates {A b f : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hf : 0 < f) :
    ∃ θ γ : ℝ, ∃ m : ℕ, Rates A b f θ γ m := by
  have hcap : 0 < min b f / 4 := div_pos (lt_min hb hf) (by norm_num)
  have hD : 0 < 4*(A+2) := by positivity
  obtain ⟨θ, hθ, ht⟩ := exists_between (lt_min zero_lt_one (div_pos hcap hD))
  have hθ1 := ht.trans_le (min_le_left _ _)
  have hθB := (lt_div_iff₀' hD).mp (ht.trans_le (min_le_right _ _))
  let c : ℝ := 2+4*((taylorOrder θ:ℝ)+1)
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨γ, hγ, hg⟩ := exists_between (lt_min zero_lt_one (div_pos (div_pos hf (by norm_num : (0:ℝ)<4)) hc))
  have hγ1 := hg.trans_le (min_le_left _ _)
  have hγB := (lt_div_iff₀' hc).mp (hg.trans_le (min_le_right _ _))
  let m := ⌈(A+1)/γ⌉₊
  have hmpos : 0 < m := Nat.ceil_pos.mpr (div_pos (by linarith) hγ)
  have hml : A+1 ≤ (m:ℝ)*γ := (div_le_iff₀ hγ).mp (Nat.le_ceil _)
  have hmu : (m:ℝ)*γ < A+2 := calc
    _ < ((A+1)/γ + 1)*γ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (by linarith) hγ.le)) hγ
    _ = (A+1)+γ := by rw [add_mul, div_mul_cancel₀ _ hγ.ne', one_mul]
    _ < _ := by linarith
  refine ⟨θ, γ, m, hθ, hθ1.le, hγ, hγ1, hmpos, hml, hmu, ?_, hγB⟩
  calc 4*(m:ℝ)*(θ*γ) = 4*((m:ℝ)*γ)*θ := by ring
       _ ≤ 4*(A+2)*θ := by gcongr
       _ < _ := hθB

/-- With `s = θγ`, speed to order `J+1` beats the scale `exp(-2γk)`
with a strict margin; polynomial losses can then use `eventually_price`. -/
theorem Rates.order_margin {A b f θ γ : ℝ} {m : ℕ} (r : Rates A b f θ γ m) :
    2*γ < ((taylorOrder θ:ℝ)+1)*(θ*γ) := by
  have h : 2 ≤ (taylorOrder θ:ℝ)*θ := (div_le_iff₀ r.theta_pos).mp (Nat.le_ceil _)
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by nlinarith only [h, r.theta_pos]) r.gamma_pos

/-- Price of a prescribed power of a period bound `Q`, of the side count, and
of any fixed polynomial. The exponent of `Q` is charged at `γ`, not `mγ`. -/
theorem eventually_modular_price (m a b p : ℕ) {γ s r C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (h : (a:ℝ)*γ + 2*(b:ℝ)*s < r) : ∀ᶠ k : ℕ in atTop,
    ∀ Q : ℝ, 0 ≤ Q → Q ≤ 2^(m+1)*Real.exp (γ*k) →
      C*((k:ℝ)+1)^p * Q^a * (sides s k:ℝ)^b < Real.exp (r*k) := by
  let D : ℝ := C*((2:ℝ)^(m+1))^a*2^b
  filter_upwards [eventually_price D p h] with k hk
  intro Q hQ hQ'
  have hsplit : Real.exp (((a:ℝ)*γ + 2*(b:ℝ)*s)*k) = Real.exp (γ*k)^a * Real.exp (2*s*k)^b := by
    rw [show ((a:ℝ)*γ + 2*(b:ℝ)*s)*k = a*(γ*k)+b*(2*s*k) by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  calc
    _ ≤ C*((k:ℝ)+1)^p * (2^(m+1)*Real.exp (γ*k))^a * (2*Real.exp (2*s*k))^b := by
      gcongr; exact sides_le hs k
    _ = D*((k:ℝ)+1)^p * Real.exp (((a:ℝ)*γ + 2*(b:ℝ)*s)*k) := by
      rw [hsplit]; simp only [mul_pow, D]; ring
    _ < _ := hk

/-- Substitution into the raw `(8*k^3*M^2)^m` coarse price. This statement
concerns only the numerical expression, not the number of schedules. -/
theorem eventually_grid_price (m : ℕ) {s b : ℝ} (hs : 0 ≤ s) (h : 4*(m:ℝ)*s < b) :
    ∀ᶠ k : ℕ in atTop, (((8*k^3*(sides s k)^2)^m:ℕ):ℝ) < Real.exp (b*k) := by
  have h' : (0:ℕ)*(0:ℝ) + 2*((2*m:ℕ):ℝ)*s < b := by push_cast; linarith only [h]
  filter_upwards [eventually_modular_price m 0 (2*m) (3*m) hs (show 0 ≤ (8:ℝ)^m by positivity) h'] with k hk
  specialize hk 0 le_rfl (by positivity)
  simp only [pow_zero, mul_one] at hk
  calc (((8*k^3*(sides s k)^2)^m:ℕ):ℝ) = (8:ℝ)^m*(k:ℝ)^(3*m)*(sides s k:ℝ)^(2*m) := by
        push_cast; simp only [mul_pow, pow_mul]
       _ ≤ (8:ℝ)^m*((k:ℝ)+1)^(3*m)*(sides s k:ℝ)^(2*m) := by gcongr; linarith
       _ < _ := hk


/-- The chosen rates can pay the raw grid polynomial from the coarse budget. -/
theorem Rates.eventually_grid {A b f θ γ : ℝ} {m : ℕ} (r : Rates A b f θ γ m) :
    ∀ᶠ k : ℕ in atTop, (((8*k^3*(sides (θ*γ) k)^2)^m:ℕ):ℝ) < Real.exp (b*k) := by
  have hb := min_le_left b f
  have hpos : 0 ≤ 4*(m:ℝ)*(θ*γ) := by have := r.theta_pos; have := r.gamma_pos; positivity
  exact eventually_grid_price m (mul_nonneg r.theta_pos.le r.gamma_pos.le) (by linarith only [r.grid_price, hb, hpos])

/-- The two leading prices from the slow-speed branch leave a strict margin
before the fine budget, even with an arbitrary fixed polynomial overhead. -/
theorem Rates.eventually_joint_price {A b f θ γ : ℝ} {m : ℕ} (r : Rates A b f θ γ m)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ Q : ℝ, 0 ≤ Q → Q ≤ 2^(m+1)*Real.exp (γ*k) →
      C*((k:ℝ)+1)^p * Q^(2+4*(taylorOrder θ+1)) * (sides (θ*γ) k:ℝ)^(2*m) < Real.exp ((f/2)*k) := by
  apply eventually_modular_price m _ _ p (mul_nonneg r.theta_pos.le r.gamma_pos.le) hC
  push_cast
  nlinarith only [r.grid_price, r.fine_price, min_le_right b f]

end E138.ModPath
