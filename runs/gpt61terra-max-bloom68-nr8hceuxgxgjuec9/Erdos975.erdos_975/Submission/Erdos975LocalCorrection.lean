import Submission.Erdos975IdealLocalProduct

/-!
# Local correction factors and prime-power convolution

The local ideal inverse is a finite positive polynomial.  This file combines
it with a root series via the Cauchy product, proves positivity of a correction
factor whenever the local root series is summable, and records coefficient
bounds.  It does not assume or claim that all local root series converge.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975LocalCorrection

open Erdos975SourceAudit Erdos975IdealLocalProduct

/-- Dirichlet convolution at a prime power is ordinary additive convolution
in the exponent. -/
theorem mul_apply_prime_pow (F G : ArithmeticFunction ℝ) (p k : ℕ) (hp : p.Prime) :
    (F * G) (p ^ k) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, F (p ^ ij.1) * G (p ^ ij.2) := by
  classical
  rw [ArithmeticFunction.mul_apply]
  symm
  refine Finset.sum_bij (fun ij _ ↦ (p ^ ij.1, p ^ ij.2)) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [Nat.mem_divisorsAntidiagonal, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
    exact ⟨rfl, pow_ne_zero _ hp.ne_zero⟩
  · intro ij hij uv huv heq
    apply Prod.ext
    · exact (Nat.pow_right_inj hp.one_lt).mp (congrArg Prod.fst heq)
    · exact (Nat.pow_right_inj hp.one_lt).mp (congrArg Prod.snd heq)
  · intro ab hab
    have hab' := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have ha : ab.1 ∣ p ^ k := ⟨ab.2, hab'.symm⟩
    have hb : ab.2 ∣ p ^ k := ⟨ab.1, by simpa [mul_comm] using hab'.symm⟩
    obtain ⟨i, hi, hai⟩ := (Nat.dvd_prime_pow hp).mp ha
    obtain ⟨j, hj, hbj⟩ := (Nat.dvd_prime_pow hp).mp hb
    have hij : i + j = k := by
      apply (Nat.pow_right_inj hp.one_lt).mp
      simpa [← pow_add, hai, hbj] using hab'
    refine ⟨(i, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr hij, ?_⟩
    exact Prod.ext hai.symm hbj.symm
  · intro ij hij
    rfl

/-- The normalized coefficients satisfy the same Cauchy-product formula. -/
theorem divIndex_mul_apply_prime_pow (F G : ArithmeticFunction ℝ)
    (p k : ℕ) (hp : p.Prime) :
    (F * G) (p ^ k) / ((p ^ k : ℕ) : ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (F (p ^ ij.1) / ((p ^ ij.1 : ℕ) : ℝ)) *
        (G (p ^ ij.2) / ((p ^ ij.2 : ℕ) : ℝ)) := by
  rw [mul_apply_prime_pow F G p k hp, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← h, Nat.cast_pow, pow_add]
  simp only [Nat.cast_pow]
  exact mul_div_mul_comm _ _ _ _

/-- Polynomial root coefficients are nonnegative at every modulus. -/
theorem polynomialRootCoeff_nonneg (f : ℤ[X]) (n : ℕ) :
    0 ≤ polynomialRootCoeff f n := by
  by_cases hn : n = 0
  · simp [polynomialRootCoeff, hn]
  · simp [polynomialRootCoeff, hn]

variable (K : Type*) [Field K] [NumberField K]
variable (p : ℕ) [Fact p.Prime]

/-- The normalized inverse local series is absolutely summable, in fact finite. -/
theorem idealInverse_local_norm_summable :
    Summable (fun k : ℕ ↦ ‖idealInverse K (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℚ K + 1))
  intro k hk
  have hk' : Module.finrank ℚ K < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [idealInverse_prime_power_eq_zero_of_finrank_lt K p k hk']

/-- Local correction convergence follows as soon as the root factor converges. -/
theorem correction_local_norm_summable (f : ℤ[X])
    (hroot : Summable (fun k : ℕ ↦
      ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖)) :
    Summable (fun k : ℕ ↦
      ‖idealCorrection K (polynomialRootCoeff f) (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hroot
    (idealInverse_local_norm_summable K p)
  apply h.congr
  intro k
  rw [idealCorrection, divIndex_mul_apply_prime_pow _ _ p k (Fact.out : p.Prime)]

/-- The correction factor is the product of the local root series and the
positive ideal-inverse Euler factor. -/
theorem correction_local_tsum_eq (f : ℤ[X])
    (hroot : Summable (fun k : ℕ ↦
      ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖)) :
    (∑' k : ℕ, idealCorrection K (polynomialRootCoeff f) (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
      (∑' k : ℕ, polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)) *
        (∏ P ∈ primesAbove K p, (1 - ((p : ℝ)⁻¹) ^ P.asIdeal.inertiaDeg ℤ)) := by
  rw [← idealInverse_local_tsum_eq K p,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hroot
      (idealInverse_local_norm_summable K p)]
  apply tsum_congr
  intro k
  rw [idealCorrection, divIndex_mul_apply_prime_pow _ _ p k (Fact.out : p.Prime)]

/-- No separate local sign assumption is needed once the root series is
summable: it begins with `1` and all of its terms are nonnegative. -/
theorem correction_local_tsum_pos (f : ℤ[X])
    (hroot : Summable (fun k : ℕ ↦
      ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖)) :
    0 < ∑' k : ℕ,
      idealCorrection K (polynomialRootCoeff f) (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
  rw [correction_local_tsum_eq K p f hroot, ← idealInverse_local_tsum_eq K p]
  apply mul_pos _ (idealInverse_local_tsum_pos K p)
  refine hroot.of_norm.tsum_pos (fun k ↦ ?_) 0 ?_
  · exact div_nonneg (polynomialRootCoeff_nonneg f _) (by positivity)
  · simp [polynomialRootCoeff_one]

/-- A uniform root bound at one prime gives absolute convergence of its
normalized root series. -/
theorem root_local_norm_summable_of_bounded (f : ℤ[X]) (C : ℝ)
    (hroot : ∀ k : ℕ, ‖polynomialRootCoeff f (p ^ k)‖ ≤ C) :
    Summable (fun k : ℕ ↦
      ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgeom : Summable (fun k : ℕ ↦ C * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one
      (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hp)))
      (inv_lt_one_of_one_lt₀ hp)).mul_left C
  apply hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro k
  rw [norm_div, Real.norm_natCast, Nat.cast_pow]
  calc
    ‖polynomialRootCoeff f (p ^ k)‖ / (p : ℝ) ^ k ≤ C / (p : ℝ) ^ k :=
      div_le_div_of_nonneg_right (hroot k) (by positivity)
    _ = C * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow, div_eq_mul_inv]

/-- A bound on all root coefficients at `p` implies a bound on every
correction coefficient at `p`, independent of its exponent.  The inverse
has no terms beyond the field degree. -/
theorem correction_prime_power_uniform_bound (f : ℤ[X]) (C : ℝ)
    (hroot : ∀ k : ℕ, ‖polynomialRootCoeff f (p ^ k)‖ ≤ C) (k : ℕ) :
    ‖idealCorrection K (polynomialRootCoeff f) (p ^ k)‖ ≤
      ((Module.finrank ℚ K + 1 : ℕ) : ℝ) * C * (2 : ℝ) ^ Module.finrank ℚ K := by
  classical
  let D := Module.finrank ℚ K
  let S := (Finset.HasAntidiagonal.antidiagonal k).filter (fun ij : ℕ × ℕ ↦ ij.2 ≤ D)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hroot 0)
  have hB : 0 ≤ (2 : ℝ) ^ D := by positivity
  have hcard : S.card ≤ D + 1 := by
    have ht : S.card ≤ (Finset.range (D + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun ij : ℕ × ℕ ↦ ij.2)
      · intro ij hij
        have h := (Finset.mem_filter.mp hij).2
        apply Finset.mem_range.mpr
        change ij.2 < D + 1
        omega
      · intro ij hij uv huv heq
        change ij.2 = uv.2 at heq
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hij).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp huv).1
        apply Prod.ext <;> omega
    simpa only [Finset.card_range] using ht
  have hsum : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      polynomialRootCoeff f (p ^ ij.1) * idealInverse K (p ^ ij.2)) =
      ∑ ij ∈ S, polynomialRootCoeff f (p ^ ij.1) * idealInverse K (p ^ ij.2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ij hij hn
    have hn' : D < ij.2 := by
      have hnot : ¬ ij.2 ≤ D := by
        intro hh
        apply hn
        exact Finset.mem_filter.mpr ⟨hij, hh⟩
      omega
    simp [idealInverse_prime_power_eq_zero_of_finrank_lt K p ij.2 hn']
  rw [idealCorrection, mul_apply_prime_pow _ _ p k (Fact.out : p.Prime), hsum]
  calc
    ‖∑ ij ∈ S, polynomialRootCoeff f (p ^ ij.1) * idealInverse K (p ^ ij.2)‖ ≤
        ∑ _ij ∈ S, C * (2 : ℝ) ^ D := by
      apply norm_sum_le_of_le
      intro ij hij
      rw [norm_mul]
      exact mul_le_mul (hroot ij.1) (idealInverse_prime_power_bound K p ij.2)
        (norm_nonneg _) hC
    _ = (S.card : ℝ) * (C * (2 : ℝ) ^ D) := by simp
    _ ≤ ((D + 1 : ℕ) : ℝ) * (C * (2 : ℝ) ^ D) := by
      gcongr
    _ = ((Module.finrank ℚ K + 1 : ℕ) : ℝ) * C * (2 : ℝ) ^ Module.finrank ℚ K := by
      simp [D, mul_assoc]

#print axioms correction_prime_power_uniform_bound
#print axioms mul_apply_prime_pow
#print axioms correction_local_norm_summable
#print axioms correction_local_tsum_eq
#print axioms correction_local_tsum_pos

end Erdos975LocalCorrection
