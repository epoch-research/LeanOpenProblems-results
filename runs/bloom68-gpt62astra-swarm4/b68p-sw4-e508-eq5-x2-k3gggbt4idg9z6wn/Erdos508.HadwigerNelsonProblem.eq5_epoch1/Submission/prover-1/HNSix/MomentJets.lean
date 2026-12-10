import Mathlib

/-! # Triangular elimination of moment sequences -/
namespace HNSix.MomentTrace
open PowerSeries

/-- Precise Taylor series of the rational tail `(X-d)/(1-d X)`. -/
noncomputable def rationalTail (d : ℝ) : PowerSeries ℂ := (X-C (d : ℂ)) * (1-C (d : ℂ)*X)⁻¹

/-- Its first two coefficients, obtained from the formal identity `tail * (1-dX) = X-d`. -/
theorem tail_jets (d : ℝ) : constantCoeff (rationalTail d) = -(d : ℂ) ∧
    coeff 1 (rationalTail d) = 1-(d : ℂ)^2 := by
  have h₀ : constantCoeff (rationalTail d) = -(d : ℂ) := by simp [rationalTail]
  refine ⟨h₀, ?_⟩
  let Q : PowerSeries ℂ := 1-C (d : ℂ)*X
  have e : rationalTail d * Q = X-C (d : ℂ) := by
    change ((X-C (d : ℂ))*Q⁻¹)*Q = _
    rw [mul_assoc, PowerSeries.inv_mul_cancel Q (by simp [Q]), mul_one]
  have h₁ := congrArg (coeff 1) e
  simp only [coeff_one_mul, h₀] at h₁
  simp [Q] at h₁
  linear_combination h₁

/-- If a triangular moment transform through `X²*t` is supported in degrees
divisible by three, and the constant and linear terms of `t` are nonzero,
then *both* its input and output have no strictly positive moments. -/
theorem triangular_elimination (t : PowerSeries ℂ) (M N : ℕ → ℂ)
    (ht₀ : constantCoeff t ≠ 0) (ht₁ : coeff 1 t ≠ 0)
    (hrel : ∀ n, M n = ∑ k ∈ Finset.range (n/2+1), coeff n ((X^2*t)^k) * N k)
    (hrot : ∀ n, ¬3 ∣ n → M n = 0) : (∀ m, 0 < m → N m = 0) ∧ (∀ n, 0 < n → M n = 0) := by
  have hN (m : ℕ) : 0 < m → N m = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      obtain ⟨j, hj, hnd⟩ : ∃ j : ℕ, j ≤ 1 ∧ ¬ 3 ∣ 2*m+j := by
        by_cases hd : 3 ∣ 2*m
        · exact ⟨1, by decide, by omega⟩
        · exact ⟨0, by decide, by simpa using hd⟩
      have he := hrel (2*m+j)
      rw [show (2*m+j)/2 = m by omega, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun k hk => ?_), zero_add, hrot _ hnd] at he
      · have hc : coeff (2*m+j) ((X^2*t)^m) ≠ 0 := by
          rw [mul_pow, ← pow_mul, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
          interval_cases j
          · simpa [coeff_zero_eq_constantCoeff] using pow_ne_zero m ht₀
          · rw [coeff_one_pow]
            exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hm.ne') ht₁) (pow_ne_zero _ ht₀)
        exact (mul_eq_zero.mp he.symm).resolve_left hc
      · by_cases hk₀ : k = 0
        · simp [hk₀, coeff_one, hm.ne']
        · simp [ih k (Finset.mem_range.mp hk) (Nat.pos_of_ne_zero hk₀)]
  refine ⟨hN, fun n hn => ?_⟩
  rw [hrel]; apply Finset.sum_eq_zero
  intro k _; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_one, hn.ne']
  · simp [hN _ hk]

end HNSix.MomentTrace
