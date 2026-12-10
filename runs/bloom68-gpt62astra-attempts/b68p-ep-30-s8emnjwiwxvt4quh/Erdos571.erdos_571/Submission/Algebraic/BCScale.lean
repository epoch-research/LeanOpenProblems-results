import Mathlib

/-! # Prime scales for rational exponents -/
namespace BC
open Filter Asymptotics

/-- One sufficiently large usable prime at *every* sufficiently large scale. -/
theorem prime_scale {b : ℕ} (hb : b ≠ 0) (N : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ p : ℕ, p.Prime ∧ N < p ∧ 2*p^b ≤ n ∧ n ≤ (4*p)^b := by
  apply eventually_atTop.mpr
  use (4*(N+1))^b
  intro n hn
  let v := Nat.nthRoot b n
  have hv : 4*(N+1) ≤ v := (Nat.le_nthRoot_iff hb).mpr hn
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.bertrand (v/4) (by omega)
  have htwo : 2 ≤ (2:ℕ)^b := by
    calc 2 = (2:ℕ)^1 := by simp
         _ ≤ 2^b := by gcongr <;> omega
  refine ⟨p,hp,by omega,?_,?_⟩
  · calc 2*p^b ≤ 2^b*p^b := Nat.mul_le_mul_right _ htwo
         _ = (2*p)^b := (mul_pow ..).symm
         _ ≤ v^b := by gcongr; omega
         _ ≤ n := Nat.pow_nthRoot_le_iff.mpr (.inl hb)
  · calc n ≤ (v+1)^b := (Nat.lt_pow_nthRoot_add_one hb n).le
         _ ≤ (4*p)^b := by gcongr; omega

/-- Convert the prime-scale, padded lower bounds to a lower asymptotic of the
claimed rational exponent. `g` is normally `extremalNumber · H`. -/
theorem lower_of_prime_levels {a b N : ℕ} (hb : b ≠ 0) (ha : a ≤ b+b)
    {g : ℕ → ℕ} (h : ∀ p, p.Prime → N < p → ∀ n, 2*p^b ≤ n → p^(b+b-a) ≤ g n) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ)/b)) =O[atTop] (fun n ↦ (g n : ℝ)) := by
  let d := b+b-a
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hcast : (d : ℝ) = (b : ℝ)+b-a := by dsimp [d]; push_cast [Nat.cast_sub ha]; ring
  have hexp : 2 - (a : ℝ)/b = (d : ℝ)/b := by rw [hcast]; field_simp; ring
  apply IsBigO.of_bound ((4:ℝ)^d)
  filter_upwards [prime_scale hb N] with n hn
  obtain ⟨p,hp,hN,hn,hn'⟩ := hn
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.norm_natCast, hexp]
  calc
    (n:ℝ)^((d:ℝ)/b) ≤ (((4:ℝ)*p)^b)^((d:ℝ)/b) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast hn'
    _ = (4*(p:ℝ))^d := by
      rw [← Real.rpow_natCast_mul (by positivity), show (b:ℝ)*((d:ℝ)/b) = d by field_simp, Real.rpow_natCast]
    _ = (4:ℝ)^d * (p:ℝ)^d := mul_pow ..
    _ ≤ _ := by gcongr; exact_mod_cast h p hp hN n hn

end BC
