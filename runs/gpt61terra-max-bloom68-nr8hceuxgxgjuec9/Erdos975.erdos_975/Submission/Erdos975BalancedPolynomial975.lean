import Submission.Erdos975BalancedSwitch975

/-!
# Balanced collar at actual polynomial values

This file links the finite switch to the literal real middle band in the
existing existence-only reduction. For degree at least five it also verifies
that the complementary collar factor eventually exceeds the cubic threshold,
so the exceptional unbalanced cofactor has the stated prime form. These are
pointwise statements, not an asymptotic and not a proof of Erdős 975.
-/

open Finset Polynomial Filter Topology
open Erdos975DeepSwitch975 Erdos975HooleyWindow975 Erdos975BalancedSwitch975
open Erdos975QuadraticTransferGrowth Erdos975CutoffSmoothing Erdos975MiddlePairingReduction

namespace Erdos975BalancedPolynomial975

/-- The finite strict product form of the middle agrees with the
existing complementary-divisor form. -/
theorem deepMiddle_one_card_eq_middle (m n : ℕ) :
    (deepMiddle m n 1).card = middle m n := by
  classical
  unfold deepMiddle middle
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_filter, mul_one]
  constructor
  · rintro ⟨hq, hnq, hprod⟩
    have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
    have hqdiv : q ∣ m := (Nat.mem_divisors.mp hq).1
    have hfac : (m / q) * q = m := Nat.div_mul_cancel hqdiv
    refine ⟨hq, hnq, ?_⟩
    by_contra hnot
    have hle : m / q ≤ n := Nat.not_lt.mp hnot
    have hm := Nat.mul_le_mul_right q hle
    rw [hfac] at hm
    omega
  · rintro ⟨hq, hnq, hcomp⟩
    have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
    have hqdiv : q ∣ m := (Nat.mem_divisors.mp hq).1
    have hfac : (m / q) * q = m := Nat.div_mul_cancel hqdiv
    have hm := Nat.mul_lt_mul_of_pos_right hcomp hqpos
    rw [hfac] at hm
    exact ⟨hq, hnq, hm⟩

/-- The balanced-collar weight is controlled by the literal real quotient
middle from the existing reduction, with the finite window multiplicity. -/
theorem balanced_weight_le_real_middle (f : ℤ[X]) (n : ℕ)
    (hn : 0 < n) (hm : 0 < value f n) :
    (∑ q ∈ balancedCollar (value f n) n, q.divisors.card) ≤
      windowDelta 2 (value f n) * realMiddleBand f n := by
  have h := balanced_collar_weight_le_delta_middle (value f n) n hm hn
  rw [deepMiddle_one_card_eq_middle] at h
  have hmid : middle (value f n) n = realMiddleBand f n := by
    exact diagonalMiddle_eq_realMiddleBand f n hn
  rwa [hmid] at h

/-- A monomial of lower degree is little compared with a polynomial, in
the ratio sense. No sign or irreducibility hypothesis is needed. -/
theorem pow_div_value_tendsto_zero (f : ℤ[X]) (k : ℕ)
    (hdeg : k < f.natDegree) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^k / ((f.eval (n : ℤ) : ℤ) : ℝ))
      atTop (𝓝 0) := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hQne : (X ^ k : ℝ[X]) ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have hnat : (X ^ k : ℝ[X]).natDegree < P.natDegree := by
    dsimp [P]
    rw [Polynomial.natDegree_X_pow,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact hdeg
  have hdegree : (X ^ k : ℝ[X]).degree < P.degree :=
    (Polynomial.natDegree_lt_natDegree_iff hQne).mp hnat
  have heval (n : ℕ) : P.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    dsimp [P]
    have h := Polynomial.eval_map_apply (p := f) (Int.castRingHom ℝ) (n : ℤ)
    change (f.map (Int.castRingHom ℝ)).eval (((n : ℤ) : ℝ)) =
      ((f.eval (n : ℤ) : ℤ) : ℝ) at h
    simpa only [Int.cast_natCast] using h
  have h := (Polynomial.div_tendsto_atTop_zero_of_degree_lt (X ^ k : ℝ[X]) P
    hdegree).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X, heval] using h

/-- In degree at least five the value eventually dominates twice the
fourth power of the input. -/
theorem eventually_two_mul_fourth_lt_value (f : ℤ[X]) (hdeg : 5 ≤ f.natDegree)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, 2 * n^4 < value f n := by
  have hratio := pow_div_value_tendsto_zero f 4 (by omega)
  have hsmall := hratio.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hsmall, hpos.natCast_atTop, eventually_ge_atTop (1 : ℕ)] with n hn hnpos hn1
  have hi : (0 : ℤ) < f.eval (n : ℤ) := by omega
  have hiR : (0 : ℝ) < ((f.eval (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hi
  have hvalue : (value f n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    have hv : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
      Int.toNat_of_nonneg hi.le
    exact_mod_cast hv
  have hle := (div_le_iff₀ hiR).mp hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (0 : ℝ) < (n : ℝ)^4 := pow_pos hnR _
  have hlt : (2 : ℝ) * (n : ℝ)^4 < (value f n : ℝ) := by
    rw [hvalue]
    nlinarith
  exact_mod_cast hlt

/-- For every collar divisor of a degree-at-least-five polynomial value,
the complementary factor exceeds the cubic threshold eventually. -/
theorem eventual_collar_cofactor_above_cube (f : ℤ[X]) (hdeg : 5 ≤ f.natDegree)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ∣ value f n → n < q → q ≤ 2 * n →
      n * n^2 < value f n / q := by
  filter_upwards [eventually_two_mul_fourth_lt_value f hdeg hpos,
    eventually_ge_atTop (1 : ℕ)] with n hnlarge hn1
  intro q hqdiv hnq hqle
  have hqpos : 0 < q := by omega
  have hle : q * (n * n^2) ≤ (2 * n) * (n * n^2) :=
    Nat.mul_le_mul_right (n * n^2) hqle
  have heq : (2 * n) * (n * n^2) = 2 * n^4 := by ring
  have hfac : q * (value f n / q) = value f n := Nat.mul_div_cancel' hqdiv
  have hlt : q * (n * n^2) < q * (value f n / q) := by
    rw [hfac]
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- The polynomial-specific classification of unbalanced collar cofactors in
degree at least five. It does not estimate how often this case occurs. -/
theorem eventual_collar_no_balanced_iff_prime (f : ℤ[X]) (hdeg : 5 ≤ f.natDegree)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ∣ value f n → n < q → q ≤ 2 * n →
      ((¬ ∃ c : ℕ, c ∣ value f n / q ∧ n < c ∧ n * c < value f n / q) ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ value f n / q ∧ n < p ∧
          (value f n / q) / p ≤ n) := by
  filter_upwards [eventual_collar_cofactor_above_cube f hdeg hpos,
    eventually_ge_atTop (1 : ℕ)] with n hsize hn
  intro q hq hnq hqle
  exact no_balanced_cofactor_iff_prime (value f n / q) n hn (hsize q hq hnq hqle)

#print axioms deepMiddle_one_card_eq_middle
#print axioms balanced_weight_le_real_middle
#print axioms pow_div_value_tendsto_zero
#print axioms eventually_two_mul_fourth_lt_value
#print axioms eventual_collar_cofactor_above_cube
#print axioms eventual_collar_no_balanced_iff_prime

end Erdos975BalancedPolynomial975
