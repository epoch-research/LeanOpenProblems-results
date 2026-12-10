import Submission.Proof.SharpCap
import Submission.Proof.PackEdgeTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform row bounds on the actual sifted square-length interval

Up to `p ≤ x√x` choose the common sharp sieve parameter `X = √x`. Then
`X ≤ x²/p`, so the boundary term too is proportional to the row length.
Above this cutoff use the unsieved row. -/

namespace Erdos970.Research.Brun.Pack
open Finset Real Filter

/-- The integer-division lower endpoint eventually guarantees both the prefix
needed by SharpCap and `log x ≤ 2 log y`. -/
theorem square_le_of_cut {x d y : ℕ} (hd : 0 < d) (hx : 2*d*d ≤ x) (hlo : x / d ≤ y) :
    1 < y ∧ x ≤ y^2 := by
  have hdy : 2*d ≤ y := ((Nat.le_div_iff_mul_le hd).mpr hx).trans hlo
  have hxy : x < (y+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le hlo)
  refine ⟨by omega, hxy.le.trans ?_⟩
  calc
    (y+1)*d ≤ (2*y)*d := Nat.mul_le_mul_right _ (by omega)
    _ = y*(2*d) := by ring
    _ ≤ y^2 := by simpa only [sq] using Nat.mul_le_mul_left y hdy

/-- A sharp cap up to `x√x` (in particular covering `x^(4/3)`). -/
theorem small_row {x y p : ℕ} (hx : 1 < x) (hL : 256 ≤ log (x : ℝ)) (hxy : x ≤ y^2)
    (hp : p.Prime) (hyp : y < p) (hcut : (p : ℝ) ≤ (x : ℝ) * sqrt x) (a : ℤ) :
    ((liv (Nat.primesLE y) p a (x^2)).card : ℝ) ≤ 8 * ((x : ℝ)^2 / p) / log x := by
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hx₀ := zero_lt_one.trans hx'
  have hLp := log_pos hx'
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hX : 1 < sqrt (x : ℝ) := by simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num) hx'
  have hroot : sqrt (sqrt (x : ℝ)) ≤ y := (sqrt_le_self_iff.mpr (Or.inr hX.le)).trans
    (sqrt_le_iff.mpr ⟨y.cast_nonneg, by exact_mod_cast hxy⟩)
  have hfull := Nat.primesLE_mono ((Nat.floor_mono hroot).trans_eq (Nat.floor_natCast y))
  have hcop (q : ℕ) (hq : q ∈ Nat.primesLE y) : p.Coprime q :=
    (Nat.coprime_primes hp (Nat.prime_of_mem_primesLE hq)).mpr ((Nat.le_of_mem_primesLE hq).trans_lt hyp).ne'
  have hcap := Sharp.sharp_row_cap (fun _ hq => Nat.prime_of_mem_primesLE hq) hX hfull hp.pos hcop a (x^2)
  rw [Nat.cast_pow, log_sqrt hx₀.le] at hcap
  have hlen : sqrt (x : ℝ) ≤ (x : ℝ)^2 / p := (le_div_iff₀ hp₀).mpr <| calc
    _ ≤ sqrt (x : ℝ) * ((x : ℝ) * sqrt x) := mul_le_mul_of_nonneg_left hcut (sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm (sqrt _) (x : ℝ), mul_assoc, mul_self_sqrt hx₀.le, sq]
  have hcoeff : (1024 : ℝ) / (log x)^2 ≤ 4 / log x := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hLp) hLp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hLp.le]
  calc
    _ ≤ _ := hcap
    _ = 4 * ((x : ℝ)^2 / p) / log x + (1024 / (log x)^2) * sqrt x := by ring
    _ ≤ 4 * ((x : ℝ)^2 / p) / log x + (4 / log x) * ((x : ℝ)^2 / p) :=
      add_le_add le_rfl (mul_le_mul hcoeff hlen (sqrt_nonneg _) (by positivity))
    _ = _ := by ring

/-- Up to the interval length, the unsieved row has at most `2*x²/p` sites.
The upper bound on `p` cannot be dropped when squaring the whole row. -/
theorem crude_row {x y p : ℕ} (hp : 0 < p) (hpx : p ≤ x^2) (a : ℤ) :
    ((liv (Nat.primesLE y) p a (x^2)).card : ℝ) ≤ 2 * ((x : ℝ)^2 / p) := by
  have hsub : liv (Nat.primesLE y) p a (x^2) ⊆ liv ∅ p a (x^2) := by
    intro j hj
    obtain ⟨hI, hd, -⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hI, hd, by simp⟩
  have h := approx_empty p hp (by simp) a (x^2)
  simp only [vol, prod_empty, mul_one, mul_zero, zero_add, Nat.cast_pow] at h
  have hone : 1 ≤ (x : ℝ)^2 / p := (one_le_div (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast hpx)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by linarith only [(abs_le.mp h).2, hone])

/-- The elementary tail above `x√x` is small uniformly up to the *inclusive*
upper endpoint, with the natural ceiling of the logarithm. -/
theorem eventually_upper_scale : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, y ≤ x * ⌈log (x : ℝ)⌉₊ →
    (y : ℝ) * (log x)^3 ≤ 2 * ((x : ℝ) * sqrt x) := by
  have he := (isLittleO_log_rpow_rpow_atTop 4 (s := 1/2) (by norm_num)).bound one_pos
  have hlog : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, hlog.eventually_ge_atTop 1] with x h hL y hy
  have hL₀ : 0 ≤ log (x : ℝ) := by linarith
  have hpow : (log (x : ℝ))^4 ≤ sqrt x := by
    simpa only [rpow_ofNat, ← sqrt_eq_rpow, norm_of_nonneg (pow_nonneg hL₀ _), norm_of_nonneg (sqrt_nonneg _),
      one_mul] using h
  have hc : (⌈log (x : ℝ)⌉₊ : ℝ) ≤ 2 * log x := (Nat.ceil_lt_add_one hL₀).le.trans (by linarith)
  have hy' : (y : ℝ) ≤ (x : ℝ) * (2 * log x) :=
    (show (y : ℝ) ≤ (x : ℝ) * ⌈log (x : ℝ)⌉₊ by exact_mod_cast hy).trans
      (mul_le_mul_of_nonneg_left hc x.cast_nonneg)
  calc
    _ ≤ ((x : ℝ) * (2 * log x)) * (log x)^3 := mul_le_mul_of_nonneg_right hy' (pow_nonneg hL₀ _)
    _ = (2 * (x : ℝ)) * (log x)^4 := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Squared loads of the small rows: two logs come from SharpCap, the third
comes from the dyadic prime tail. -/
theorem small_row_sum {x y : ℕ} (hx : 1 < x) (hL : 256 ≤ log (x : ℝ)) (hy : 1 < y) (hxy : x ≤ y^2)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ (p : ℝ) ≤ (x : ℝ) * sqrt x) (a : ℤ) :
    (∑ p ∈ P, ((liv (Nat.primesLE y) p a (x^2)).card : ℝ)^2) ≤
      2560 * (x : ℝ)^4 / ((y : ℝ) * (log x)^3) := by
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hy' : 1 < (y : ℝ) := Nat.one_lt_cast.mpr hy
  have hy₀ := zero_lt_one.trans hy'
  have hlog : log x ≤ 2 * log y := calc
    _ ≤ log ((y : ℝ)^2) := log_le_log (zero_lt_one.trans hx') (by exact_mod_cast hxy)
    _ = _ := by simp
  have htail := prime_inv_sq_tail hy (P := P) (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
  have hmass : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ 40 / ((y : ℝ) * log x) := htail.trans <| by
    rw [div_le_div_iff₀ (mul_pos hy₀ (log_pos hy')) (mul_pos hy₀ (log_pos hx'))]
    linarith only [mul_le_mul_of_nonneg_left hlog hy₀.le]
  calc
    _ ≤ ∑ p ∈ P, (64 * (x : ℝ)^4 / (log x)^2) * ((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hprime, hyp, hcut⟩ := hP p hp
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (small_row hx hL hxy hprime hyp hcut a) 2).trans_eq (by ring)
    _ = (64 * (x : ℝ)^4 / (log x)^2) * ∑ p ∈ P, ((p : ℝ)^2)⁻¹ := (mul_sum ..).symm
    _ ≤ (64 * (x : ℝ)^4 / (log x)^2) * (40 / ((y : ℝ) * log x)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

/-- Squared loads above the sharp cutoff, using all integer labels if necessary. -/
theorem large_row_sum {x y : ℕ} (hx : 1 < x) (hy : 0 < y)
    (hscale : (y : ℝ) * (log x)^3 ≤ 2 * ((x : ℝ) * sqrt x))
    {P : Finset ℕ} (hP : ∀ p ∈ P, (x : ℝ) * sqrt x < p ∧ p < x^2) (a : ℤ) :
    (∑ p ∈ P, ((liv (Nat.primesLE y) p a (x^2)).card : ℝ)^2) ≤
      16 * (x : ℝ)^4 / ((y : ℝ) * (log x)^3) := by
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hx₀ := zero_lt_one.trans hx'
  have hz := mul_pos hx₀ (sqrt_pos.mpr hx₀)
  have hden := mul_pos (show (0 : ℝ) < y from Nat.cast_pos.mpr hy) (pow_pos (log_pos hx') 3)
  have hmass : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ 4 / ((y : ℝ) * (log x)^3) :=
    (integer_inv_sq_tail hz hP).trans <| by
      rw [div_le_div_iff₀ hz hden]
      linarith only [hscale]
  calc
    _ ≤ ∑ p ∈ P, (4 * (x : ℝ)^4) * ((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hlt, hpx⟩ := hP p hp
      have hpos : 0 < p := Nat.cast_pos.mp (hz.trans hlt)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (crude_row (y := y) hpos hpx.le a) 2).trans_eq (by ring)
    _ = (4 * (x : ℝ)^4) * ∑ p ∈ P, ((p : ℝ)^2)⁻¹ := (mul_sum ..).symm
    _ ≤ (4 * (x : ℝ)^4) * (4 / ((y : ℝ) * (log x)^3)) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

end Erdos970.Research.Brun.Pack
