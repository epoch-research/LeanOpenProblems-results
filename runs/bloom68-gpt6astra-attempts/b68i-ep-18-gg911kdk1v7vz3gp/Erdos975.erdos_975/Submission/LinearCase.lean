import Submission.LinearRoots
import Submission.CoprimeHarmonic
import Submission.LinearDivisorBound
import Submission.LinearClassification

/-!
# The complete degree-one case of Erdős 975

For a primitive linear polynomial `a X + b` with positive integer slope, the
root-density constant is `φ(a) / a`. The intrinsic small-divisor sum has this
limit; the omitted large divisors are uniformly bounded at each input.
-/

open Filter Polynomial
open scoped Topology

namespace Erdos975

lemma primitive_linear_residueHarmonicSum (a : ℕ) (b : ℤ)
    (hab : IsCoprime (a : ℤ) b) (N : ℕ) :
    residueHarmonicSum (polynomialDivisibility (C (a : ℤ) * X + C b)) N =
      ∑ d ∈ Finset.Icc 1 N, if Nat.Coprime a d then (1 : ℝ) / (d : ℝ) else 0 := by
  unfold residueHarmonicSum
  apply Finset.sum_congr rfl
  intro d hd
  rw [residueCount_primitive_linear a b hab (by have := (Finset.mem_Icc.mp hd).1; omega)]
  split_ifs <;> norm_num

lemma positive_linear_eventually_pos (a : ℕ) (b : ℤ) (ha : 0 < a) :
    ∀ᶠ n : ℤ in atTop, 1 ≤ (C (a : ℤ) * X + C b).eval n := by
  filter_upwards [eventually_ge_atTop ((b.natAbs : ℤ) + 1)] with n hn
  simp only [eval_add, eval_mul, eval_C, eval_X]
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb : -(b.natAbs : ℤ) ≤ b := by
    simpa only [Int.natCast_natAbs] using neg_abs_le b
  have hn0 : 0 ≤ n := by have := Int.natCast_nonneg b.natAbs; omega
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hn0]

lemma linear_natFloor_eval_bound (a : ℕ) (b : ℤ) (n : ℕ) :
    ⌊(C (a : ℤ) * X + C b).eval (n : ℤ)⌋₊ ≤ (a + b.natAbs) * (n + 1) := by
  simp only [eval_add, eval_mul, eval_C, eval_X, Nat.floor_int]
  apply Int.toNat_le.mpr
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have ha : 0 ≤ (a : ℤ) := Int.natCast_nonneg a
  have hb : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
  nlinarith [mul_nonneg (Int.natCast_nonneg b.natAbs) (Int.natCast_nonneg n)]

/-- The natural-argument asymptotic for every primitive positive linear polynomial. -/
theorem primitive_linear_divisor_nat_asymptotic (a : ℕ) (b : ℤ)
    (ha : 0 < a) (hab : IsCoprime (a : ℤ) b) :
    Tendsto
      (fun N : ℕ ↦
        (∑ n ≤ N,
          (ArithmeticFunction.sigma 0 ⌊(C (a : ℤ) * X + C b).eval (n : ℤ)⌋₊ : ℝ)) /
            ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 ((Nat.totient a : ℝ) / (a : ℝ))) := by
  generalize hf : (C (a : ℤ) * X + C b : Polynomial ℤ) = f
  have hbound : ∀ n : ℕ, ⌊f.eval (n : ℤ)⌋₊ ≤ (a + b.natAbs) * (n + 1) := by
    rw [← hf]
    exact linear_natFloor_eval_bound a b
  have hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n := by
    rw [← hf]
    exact positive_linear_eventually_pos a b ha
  apply (tendsto_sigma_zero_Iic_normalized_iff_of_linear_bound
    (fun n ↦ ⌊f.eval (n : ℤ)⌋₊) (a + b.natAbs) hbound
    ((Nat.totient a : ℝ) / (a : ℝ))).mpr
  apply polynomial_small_sum_tendsto f hpos
  · rw [← hf]
    simpa only [primitive_linear_residueHarmonicSum a b hab] using
      tendsto_coprime_harmonic_div_log a ha
  · rw [← hf]
    refine ⟨1, Eventually.of_forall ?_⟩
    intro N
    simpa only [one_mul] using residueSum_primitive_linear_le a b hab N

/-- The exact real-variable asymptotic for every primitive positive linear polynomial. -/
theorem primitive_linear_divisor_real_asymptotic (a : ℕ) (b : ℤ)
    (ha : 0 < a) (hab : IsCoprime (a : ℤ) b) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ≤ ⌊x⌋₊,
          (ArithmeticFunction.sigma 0 ⌊(C (a : ℤ) * X + C b).eval (n : ℤ)⌋₊ : ℝ)) /
            (x * Real.log x))
      atTop (𝓝 ((Nat.totient a : ℝ) / (a : ℝ))) := by
  exact (tendsto_floor_normalized_iff _ _).mpr
    (primitive_linear_divisor_nat_asymptotic a b ha hab)

/-- Every degree-one polynomial satisfying the conjecture's hypotheses has a
positive limiting constant. No root-mean hypothesis is assumed here. -/
theorem divisor_limit_of_natDegree_eq_one (f : Polynomial ℤ)
    (hdeg : f.natDegree = 1) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ ↦
        (∑ n ≤ ⌊x⌋₊, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
          (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨a, b, ha, hab, rfl⟩ :=
    exists_pos_coprime_linear_of_natDegree_eq_one f hdeg hirr hpos
  refine ⟨(Nat.totient a : ℝ) / (a : ℝ), ?_,
    primitive_linear_divisor_real_asymptotic a b ha hab⟩
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr ha) (by exact_mod_cast ha)

end Erdos975
