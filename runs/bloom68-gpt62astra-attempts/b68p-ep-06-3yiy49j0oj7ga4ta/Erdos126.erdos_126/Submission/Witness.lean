import Mathlib

/-! # A prime witnessing the reduced height of a pair -/

namespace Erdos126

open Finset

/-- Cancelling `gcd (x+y) (2*x)` removes at most twice the common factor `gcd x y`.
Thus twice the resulting numerator is at least the sum of the two reduced coordinates. -/
private theorem reduced_height_le_sq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    max (x / x.gcd y) (y / x.gcd y) ≤ ((x + y) / (x + y).gcd (2 * x)) ^ 2 := by
  let g := x.gcd y
  let d := (x + y).gcd (2 * x)
  let n := (x + y) / d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hd : d ≤ 2 * g := by
    apply Nat.le_of_dvd (by omega)
    simpa only [Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm y x] using
      Nat.gcd_dvd_gcd_mul_left_left (x + y) (2 * x) 2
  have hsum : x / g + y / g ≤ 2 * n := by
    rw [← Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y)]
    apply Nat.div_le_of_le_mul
    calc
      x + y = n * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left (x + y) (2 * x))).symm
      _ ≤ n * (2 * g) := Nat.mul_le_mul_left n hd
      _ = g * (2 * n) := by ac_rfl
  have hx' : 0 < x / g := Nat.div_gcd_pos_of_pos_left y hx
  have hy' : 0 < y / g := Nat.div_gcd_pos_of_pos_right x hy
  have hsq : 2 * n ≤ n ^ 2 + 1 := by simpa using two_mul_le_add_sq n 1
  change max (x / g) (y / g) ≤ n ^ 2
  omega

/-- One prime contribution above the valuation of `2*x` witnesses the reduced height.
Only containment of the prime factors of `x+y` is needed; distinctness is not required. -/
theorem exists_prime_witness {x y : ℕ} {S : Finset ℕ} (hx : 0 < x) (hy : 0 < y)
    (hs : (x + y).primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log (max (x / Nat.gcd x y) (y / Nat.gcd x y) : ℕ) ≤
      2 * (S.card : ℝ) * ((((x + y).factorization p - (2 * x).factorization p : ℕ) : ℝ) *
        Real.log p) := by
  let n := (x + y) / (x + y).gcd (2 * x)
  have hfactor (p : ℕ) : n.factorization p = (x + y).factorization p - (2 * x).factorization p := by
    dsimp only [n]
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd (by omega) (by omega),
      Finsupp.tsub_apply, Finsupp.inf_apply, ← Nat.sub_eq_sub_min]
  have hsupport : n.factorization.support ⊆ S := by
    rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (x + y) (2 * x)))
      (by omega)).trans hs
  let w (p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p
  have hlog : Real.log n = ∑ p ∈ S, w p := by
    rw [Real.log_nat_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset n.factorization hsupport (fun p a ↦ (a : ℝ) * Real.log p)
      (by simp)
  have hS : S.Nonempty := Finset.Nonempty.mono hs (Nat.nonempty_primeFactors.mpr (by omega))
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image w hS
  have hbound : Real.log n ≤ (S.card : ℝ) * w p := by
    rw [hlog]
    simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul w (w p) hmax
  refine ⟨p, hp, ?_⟩
  have hpos := (Nat.div_gcd_pos_of_pos_left y hx).trans_le (le_max_left _ (y / x.gcd y))
  calc
    _ ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast reduced_height_le_sq hx hy)
    _ = 2 * Real.log n := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ 2 * (S.card * w p) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by simp only [w, hfactor, mul_assoc]

end Erdos126
