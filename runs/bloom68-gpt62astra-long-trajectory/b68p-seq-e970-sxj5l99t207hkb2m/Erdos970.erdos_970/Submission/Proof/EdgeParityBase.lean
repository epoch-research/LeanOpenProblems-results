import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Elementary parity smoothing: arithmetic and finite sums

Heights in `moment`, `L`, and `H` are logarithmic: `u = log X`. The cut
includes the right endpoint and never includes the integer zero.
-/

namespace Erdos970.Research.Brun.Edge.Parity

open Finset Real
noncomputable section

/-- Real-valued Liouville function, with the arithmetic-function convention at zero. -/
def lam (n : ℕ) : ℝ := ArithmeticFunction.liouville n

theorem lam_eq {n : ℕ} (hn : n ≠ 0) : lam n = (-1 : ℝ) ^ ArithmeticFunction.cardFactors n := by
  simp [lam, ArithmeticFunction.liouville_apply hn]

theorem lam_mul (m n : ℕ) : lam (m * n) = lam m * lam n := by
  simp [lam, ArithmeticFunction.liouville_apply_mul]

theorem lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  rw [lam_eq hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

theorem abs_lam {n : ℕ} (hn : n ≠ 0) : |lam n| = 1 := by simp [lam_eq hn, abs_pow]

private theorem isSquare_iff_even_factors {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p _
    simp [← sq, Nat.factorization_pow, two_smul]
  · intro h
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self hn]
    exact Finset.isSquare_prod _ fun p hp => (h p hp).isSquare_pow p

/-- Dirichlet convolution of `λ` with one, evaluated at a positive integer. -/
theorem sum_lam_divisors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, lam d = if IsSquare n then 1 else 0 := by
  open ArithmeticFunction in
  have hz : (liouville * (zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  open ArithmeticFunction in
  have hpk (p k : ℕ) (hp : p.Prime) : (liouville * (zeta : ArithmeticFunction ℤ)) (p ^ k) =
      if Even k then 1 else 0 := by
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    simp only [neg_one_geom_sum, Nat.even_add_one, ite_not]
  have hi : ∑ d ∈ n.divisors, ArithmeticFunction.liouville d =
      if IsSquare n then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, hz.multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization]
    by_cases hs : IsSquare n
    · rw [if_pos hs]
      exact prod_eq_one fun p hp => (hpk p _ (Nat.prime_of_mem_primeFactors hp)).trans
        (if_pos ((isSquare_iff_even_factors hn).mp hs p hp))
    · rw [if_neg hs]
      rw [isSquare_iff_even_factors hn] at hs
      push Not at hs
      obtain ⟨p, hp, he⟩ := hs
      exact prod_eq_zero hp ((hpk p _ (Nat.prime_of_mem_primeFactors hp)).trans (if_neg he))
  simpa [lam, apply_ite] using congrArg (fun z : ℤ => (z : ℝ)) hi

/-- Positive integers up to `exp u`. -/
def upTo (u : ℝ) : Finset ℕ := Ioc 0 ⌊exp u⌋₊

theorem mem_upTo {u : ℝ} {n : ℕ} : n ∈ upTo u ↔ 0 < n ∧ log n ≤ u := by
  rw [upTo, mem_Ioc, Nat.le_floor_iff (exp_pos u).le]
  exact and_congr_right fun hn => (log_le_iff_le_exp (Nat.cast_pos.mpr hn)).symm

theorem card_upTo (u : ℝ) : (upTo u).card = ⌊exp u⌋₊ := by simp [upTo]

/-- The log-height moment of a sequence. -/
def moment (a : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ upTo u, a n / n * ((u - log n) ^ j / j.factorial)

/-- Bridge to the original real scale `X`, with `log (X/n)` and the exact floor cutoff. -/
theorem moment_log (a : ℕ → ℝ) (j : ℕ) {X : ℝ} (hX : 0 < X) :
    moment a j (log X) = ∑ n ∈ Ioc 0 ⌊X⌋₊, a n / n * ((log (X/n))^j / j.factorial) := by
  rw [moment, upTo, exp_log hX]
  refine sum_congr rfl fun n hn => ?_
  rw [log_div hX.ne' (Nat.cast_ne_zero.mpr (mem_Ioc.mp hn).1.ne')]

/-- Signed moment at log height `u`. -/
def L := moment lam

/-- Ordinary moment at log height `u`. -/
def H := moment (fun _ => 1)

/-- Switch a finite hyperbola sum, keeping an arbitrary test of the product. -/
theorem divisor_switch (N : ℕ) (F : ℕ → ℝ) :
    ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), lam d * F (d * m) =
    ∑ k ∈ Ioc 0 N, (if IsSquare k then 1 else 0) * F k := by
  let s := Ioc 0 N
  let g := fun p : ℕ × ℕ => p.1 * p.2
  let f := fun p : ℕ × ℕ => lam p.1 * F (g p)
  symm
  calc
    _ = ∑ k ∈ s, ∑ p ∈ (s ×ˢ s) with g p = k, f p := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk0, hkN⟩ := mem_Ioc.mp hk
      rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hk0.ne' hkN,
        ← sum_lam_divisors hk0.ne', sum_mul, ← Nat.sum_divisorsAntidiagonal (fun d _ => lam d * F k)]
      exact sum_congr rfl fun p hp => by simp [f, g, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ p ∈ (s ×ˢ s) with g p ∈ s, f p := sum_fiberwise_eq_sum_filter ..
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext m
      have hd0 := (mem_Ioc.mp hd).1
      simp only [s, g, mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hd0]
      constructor
      · rintro ⟨⟨hm, _⟩, _, h⟩
        exact ⟨hm, mul_comm d m ▸ h⟩
      · rintro ⟨hm, h⟩
        exact ⟨⟨hm, (Nat.le_mul_of_pos_right m hd0).trans h⟩, Nat.mul_pos hd0 hm, mul_comm m d ▸ h⟩

/-- The floor identity: the signed sum counts the positive squares. -/
theorem floor_identity (u : ℝ) :
    ∑ n ∈ upTo u, lam n * (⌊exp u / n⌋₊ : ℝ) =
    ∑ k ∈ upTo u, (if IsSquare k then (1 : ℝ) else 0) := by
  simpa [upTo, Nat.floor_div_natCast, mul_comm] using divisor_switch ⌊exp u⌋₊ (fun _ => 1)

/-- Replacing each floor by its real argument costs at most one per index. -/
theorem L_zero_bound (u : ℝ) : |L 0 u| ≤ 2 := by
  have he := exp_pos u
  have hN : (↑(upTo u).card : ℝ) ≤ exp u := by rw [card_upTo]; exact Nat.floor_le he.le
  let q := fun n : ℕ => exp u / n
  let A := ∑ n ∈ upTo u, lam n * (⌊q n⌋₊ : ℝ)
  have hA : |A| ≤ exp u := by
    dsimp only [A, q]
    rw [floor_identity]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans ?_)
    · split_ifs <;> norm_num
    · simpa using hN
  have herr : |∑ n ∈ upTo u, lam n * (q n - ⌊q n⌋₊)| ≤ exp u := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 1) fun n hn => ?_).trans ?_)
    · have hq : 0 ≤ q n := by dsimp [q]; positivity
      rw [abs_mul, abs_lam (mem_upTo.mp hn).1.ne', one_mul, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hq))]
      linarith only [Nat.lt_floor_add_one (q n)]
    · simpa using hN
  have hsplit : exp u * L 0 u = A + ∑ n ∈ upTo u, lam n * (q n - ⌊q n⌋₊) := by
    simp only [L, moment, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      mul_sum, A, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by dsimp [q]; ring
  apply le_of_mul_le_mul_left (a := exp u) _ he
  rw [← abs_of_pos he, ← abs_mul, hsplit]
  linarith only [abs_add_le A (∑ n ∈ upTo u, lam n * (q n - ⌊q n⌋₊)), hA, herr, abs_of_pos he]

end
end Erdos970.Research.Brun.Edge.Parity
