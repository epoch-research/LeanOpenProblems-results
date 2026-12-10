import Submission.GaussianRootArithmetic

/-!
# Square-supported Dirichlet convolution

The square lift of Möbius has absolutely summable coefficients after division
by the index. Its convolution with zeta is the squarefree indicator. This
provides the analytic correction factor in the Gaussian quadratic example.
-/

noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Erdos975.PolynomialRootMean

/-- Put the coefficient at `n` at the index `n²`, and zero elsewhere. -/
def squareLift (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if IsSquare n then f (Nat.sqrt n) else 0, by simp⟩

@[simp] theorem squareLift_apply_sq (f : ArithmeticFunction ℤ) (n : ℕ) :
    squareLift f (n ^ 2) = f n := by
  simp [squareLift, (show IsSquare (n ^ 2) from ⟨n, pow_two n⟩), Nat.sqrt_eq']

theorem squareLift_apply_of_not_isSquare (f : ArithmeticFunction ℤ) {n : ℕ}
    (hn : ¬IsSquare n) : squareLift f n = 0 := by
  simp [squareLift, hn]

private theorem isSquare_of_coprime_mul {m n : ℕ} (hmn : m.Coprime n)
    (h : IsSquare (m * n)) : IsSquare m := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd m n) from Nat.isUnit_iff.mpr hmn)
    (show m * n = a ^ 2 by simpa only [pow_two] using ha)
  exact ⟨b, by simpa only [pow_two] using hb⟩

theorem squareLift_isMultiplicative {f : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) : (squareLift f).IsMultiplicative := by
  refine ⟨by simpa [squareLift] using hf.map_one, fun {m n} hmn => ?_⟩
  by_cases hm : IsSquare m
  · by_cases hn : IsSquare n
    · obtain ⟨a, rfl⟩ := hm
      obtain ⟨b, rfl⟩ := hn
      have hab : a.Coprime b :=
        hmn.of_dvd_left (dvd_mul_right a a) |>.of_dvd_right (dvd_mul_right b b)
      rw [show a * a * (b * b) = (a * b) ^ 2 by ring]
      simpa only [← pow_two, squareLift_apply_sq] using hf.map_mul_of_coprime hab
    · have hmn' : ¬IsSquare (m * n) := fun h => hn
        (isSquare_of_coprime_mul hmn.symm (by simpa [mul_comm] using h))
      simp [squareLift_apply_of_not_isSquare f hn,
        squareLift_apply_of_not_isSquare f hmn']
  · have hmn' : ¬IsSquare (m * n) := fun h => hm (isSquare_of_coprime_mul hmn h)
    simp [squareLift_apply_of_not_isSquare f hm,
      squareLift_apply_of_not_isSquare f hmn']

/-- The local square-Möbius correction is `1 - p⁻²ˢ`. -/
theorem squareLift_moebius_prime_pow {p k : ℕ} (hp : p.Prime) :
    squareLift μ (p ^ k) = if k = 0 then 1 else if k = 2 then -1 else 0 := by
  by_cases hs : IsSquare (p ^ k)
  · obtain ⟨a, ha⟩ := hs
    have ha' : p ^ k = a ^ 2 := by simpa only [pow_two] using ha
    obtain ⟨j, rfl⟩ := Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow hp
      (by decide : 2 ≠ 0) ha'
    have hk : k = j * 2 := Nat.pow_right_injective hp.two_le
      (by simpa only [pow_mul] using ha')
    subst k
    rw [pow_mul, squareLift_apply_sq]
    by_cases hj : j = 0
    · simp [hj]
    · rw [moebius_apply_prime_pow hp hj]
      split_ifs <;> omega
  · have hk0 : k ≠ 0 := by rintro rfl; exact hs (by simp)
    have hk2 : k ≠ 2 := by rintro rfl; exact hs (show IsSquare (p ^ 2) from ⟨p, pow_two p⟩)
    simp [squareLift_apply_of_not_isSquare _ hs, hk0, hk2]

/-- Convolving square-Möbius with zeta gives the squarefree indicator. -/
theorem squareLift_moebius_mul_zeta :
    squareLift μ * (ζ : ArithmeticFunction ℤ) = squarefreeIndicator := by
  apply ((squareLift_isMultiplicative isMultiplicative_moebius).mul
    isMultiplicative_zeta.natCast).eq_iff_eq_on_prime_powers _ _
      squarefreeIndicator_isMultiplicative |>.mpr
  intro p k hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
    squarefreeIndicator_prime_pow hp]
  simp_rw [squareLift_moebius_prime_pow hp]
  have hsplit (x : ℕ) : (if x = 0 then (1 : ℤ) else if x = 2 then -1 else 0) =
      (if x = 0 then (1 : ℤ) else 0) + (if x = 2 then (-1 : ℤ) else 0) := by
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.zero_lt_succ, if_true]
  split_ifs <;> omega

/-- The exact zeta/character/square-Möbius factorization of the Gaussian root count. -/
theorem gaussianRoots_eq_squareLift_moebius_mul :
    gaussianRoots = squareLift μ * ((ζ : ArithmeticFunction ℤ) * chiFour) := by
  rw [← mul_assoc, squareLift_moebius_mul_zeta,
    gaussianRoots_eq_squarefreeIndicator_mul_chiFour]

/-- Absolute convergence of the square-Möbius correction at one. -/
theorem summable_abs_squareLift_moebius_div :
    Summable (fun n : ℕ => |(squareLift μ n : ℝ)| / (n : ℝ)) := by
  apply (Nat.pow_left_injective (by decide : 2 ≠ 0)).summable_iff ?_ |>.mp
  · simp only [Function.comp_def, squareLift_apply_sq, Nat.cast_pow]
    apply (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).of_nonneg_of_le
    · intro n; positivity
    · intro n
      rw [div_eq_mul_inv]
      have h : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h
        (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
  · intro n hn
    have hns : ¬IsSquare n := by
      rintro ⟨a, rfl⟩
      exact hn ⟨a, pow_two a⟩
    simp [squareLift_apply_of_not_isSquare _ hns]

end Erdos975.PolynomialRootMean
