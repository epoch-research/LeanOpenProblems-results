import Submission.AP

/-! # Two primes in one progression at the scales required by the raw-mask splitter -/

namespace Erdos66.RawMask

open Filter

/-- For a large real upper scale `z`, use the prime interval starting at
`(C + 1) * z^(1/d)`. The eighth power of this endpoint is smaller than `z`
because `d ≥ 9`. Raising that eighth power to `d` costs only a constant times `z^8`. -/
private theorem eventually_auxiliary_prime {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    {d C T : ℕ} (hd : 8 < d) (hC : 0 < C) (hT : 0 < T) (B : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∃ r : ℕ, r.Prime ∧ (r : ZMod q) = a ∧ B < r ∧ (r : ℝ) < z ∧
      z * (C : ℝ)^d < (r : ℝ)^d ∧ ((T : ℝ)^d * r)^d ≤ z^10 := by
  let A : ℝ := (C : ℝ) + 1
  let u (z : ℝ) := z ^ (d : ℝ)⁻¹
  let y (z : ℝ) := A * u z
  have hd0 : d ≠ 0 := by omega
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : Tendsto u atTop atTop := tendsto_rpow_atTop (inv_pos.mpr hdR)
  have hA : 0 < A := add_pos (Nat.cast_pos.mpr hC) zero_lt_one
  have hy : Tendsto y atTop atTop := Tendsto.const_mul_atTop hA hu
  have h₂ : Tendsto (fun z : ℝ => z^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hy.eventually (PrimeInterval.eventually_exists_prime_between a ha),
    hy.eventually_ge_atTop (B : ℝ), hu.eventually_gt_atTop (A^8), hu.eventually_ge_atTop 1,
    h₂.eventually_ge_atTop (((T : ℝ)^d * A^8)^d), eventually_ge_atTop (0 : ℝ)]
      with z hz hB hcoef hu₁ hconst hz₀
  obtain ⟨r, hr, har, hrlo, hrhi⟩ := hz
  have hu₀ : 0 < u z := zero_lt_one.trans_le hu₁
  have hud : u z ^ d = z := Real.rpow_inv_natCast_pow hz₀ hd0
  rw [show y z ^ 8 = A^8 * u z ^ 8 from mul_pow _ _ _] at hrhi
  refine ⟨r, hr, har, Nat.cast_lt.mp (hB.trans_lt hrlo), ?_, ?_, ?_⟩
  · calc
      (r : ℝ) < A^8 * u z ^ 8 := hrhi
      _ < u z * u z ^ 8 := mul_lt_mul_of_pos_right hcoef (pow_pos hu₀ _)
      _ = u z ^ 9 := (pow_succ' _ 8).symm
      _ ≤ u z ^ d := pow_le_pow_right₀ hu₁ hd
      _ = z := hud
  · have hlo : (C : ℝ) * u z < r :=
      (mul_lt_mul_of_pos_right (lt_add_one (C : ℝ)) hu₀).trans hrlo
    calc
      z * (C : ℝ)^d = ((C : ℝ) * u z)^d := by rw [mul_pow, hud, mul_comm]
      _ < (r : ℝ)^d := pow_lt_pow_left₀ hlo (mul_nonneg (Nat.cast_nonneg C) hu₀.le) hd0
  · have hbase : (T : ℝ)^d * r ≤ ((T : ℝ)^d * A^8) * u z ^ 8 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrhi.le (pow_pos (Nat.cast_pos.mpr hT) d).le
    calc
      ((T : ℝ)^d * r)^d ≤ (((T : ℝ)^d * A^8) * u z ^ 8)^d :=
        pow_le_pow_left₀ (by positivity) hbase d
      _ = ((T : ℝ)^d * A^8)^d * z^8 := by rw [mul_pow, pow_right_comm (u z) 8 d, hud]
      _ ≤ z^2 * z^8 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hz₀ _)
      _ = z^10 := (pow_add z 2 8).symm

/-- Eventually every raw prime interval contains a prime `p` admitting a smaller auxiliary
prime `r` in the same reduced residue class. Both clear the prescribed bound `B`, and
the pair meets the packing inequality and the palette-size bound for dimension `d`. -/
theorem eventually_exists_splitter_primes {q b d C T : ℕ} (hq : 0 < q) (_hb : 0 < b)
    (hcop : b.Coprime q) (hd : 8 < d) (hC : 0 < C) (hT : 0 < T) (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < x^8 ∧
      B < p ∧ B < r ∧ p ≡ b [MOD q] ∧ r ≡ b [MOD q] ∧ r < p ∧
      p * C^d < r^d ∧ (T^d * r)^d ≤ p^10 := by
  let : NeZero q := ⟨hq.ne'⟩
  have hunit := (ZMod.isUnit_iff_coprime b q).mpr hcop
  have haux := eventually_auxiliary_prime (b : ZMod q) hunit hd hC hT B
  filter_upwards [PrimeInterval.eventually_exists_prime_between _ hunit,
    eventually_forall_ge_atTop.mpr haux, eventually_ge_atTop (B : ℝ)] with x hp hr hB
  obtain ⟨p, hp, hbp, hxp, hpx⟩ := hp
  obtain ⟨r, hr, hbr, hBr, hrp, hcrit, hpal⟩ := hr p hxp.le
  exact ⟨p, r, hp, hr, hxp, hpx, Nat.cast_lt.mp (hB.trans_lt hxp), hBr,
    (ZMod.natCast_eq_natCast_iff p b q).mp hbp, (ZMod.natCast_eq_natCast_iff r b q).mp hbr,
    Nat.cast_lt.mp hrp, by exact_mod_cast hcrit, by exact_mod_cast hpal⟩

end Erdos66.RawMask
