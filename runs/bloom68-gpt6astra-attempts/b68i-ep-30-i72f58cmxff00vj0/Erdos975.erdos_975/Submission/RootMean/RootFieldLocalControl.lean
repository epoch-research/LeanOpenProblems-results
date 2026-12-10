import Submission.RootMean.CanonicalLocalBounds
import Submission.RootMean.GoodPrimeComparison

/-!
Full local input for the canonical correction attached to an irreducible,
nonconstant integer polynomial.  The exceptional set is finite; the same
constant works for all other primes, and every exceptional prime has its own
uniform bound.  Absolute local convergence and local positivity hold at all
primes.  No local-to-global theorem is used here.
-/

open Polynomial NumberField

namespace RootMean975

variable (K : Type*) [Field K] [NumberField K]

/-- A common bound at primes where the root count is stable. -/
noncomputable def goodCorrectionBound (f : ℤ[X]) : ℝ :=
  ((Module.finrank ℚ K + 1 : ℕ) : ℝ) *
    ((2 : ℝ) ^ Module.finrank ℚ K * ((f.natDegree : ℝ) + 1))

lemma goodCorrectionBound_pos (f : ℤ[X]) : 0 < goodCorrectionBound K f := by
  unfold goodCorrectionBound
  positivity

/-- Stable root counts give a common bound independent of the prime and exponent. -/
theorem correction_prime_pow_abs_le_of_stable {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) {p : ℕ} (hp : p.Prime)
    (hstable : ∀ k : ℕ, 1 ≤ k → rho f (p ^ k) = rho f p) (k : ℕ) :
    |correction K f (p ^ k)| ≤ goodCorrectionBound K f := by
  apply correction_prime_pow_abs_le_of_rho_bound K f hp (by positivity)
  intro j
  rcases j with _ | j
  · simp [rho_one]
  · rw [hstable (j + 1) (by omega)]
    have hdeg : (rho f p : ℝ) ≤ f.natDegree :=
      Nat.cast_le.mpr (rho_prime_le_natDegree_of_irreducible hf hd hp)
    linarith

/-- All local requirements for the root-field correction, with no additional
arithmetic or analytic hypotheses.  The quadratic bound includes every positive
prime-power exponent; its linear term vanishes outside `S`. -/
theorem exists_rootField_correction_local_control {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) :
    letI : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
    ∃ S : Finset ℕ, ∃ C > (0 : ℝ),
      (∀ p : ℕ, p.Prime → p ∉ S →
        correction (RootField f) f p = 0 ∧
        (∀ k : ℕ, |correction (RootField f) f (p ^ k)| ≤ C) ∧
        (∑' k : ℕ,
          ‖correction (RootField f) f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤
            2 * C / (p : ℝ) ^ 2) ∧
      (∀ p : ℕ, p.Prime →
        ∃ Cp > (0 : ℝ), ∀ k : ℕ, |correction (RootField f) f (p ^ k)| ≤ Cp) ∧
      (∀ p : ℕ, p.Prime →
        Summable (fun k : ℕ =>
          ‖correction (RootField f) f (p ^ k) / (p : ℝ) ^ k‖) ∧
        0 < ∑' k : ℕ, correction (RootField f) f (p ^ k) / (p : ℝ) ^ k) := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  have hsep := separable_rat_map hf hd
  obtain ⟨S, hS⟩ := exists_finite_bad_primes_of_separable hsep
  refine ⟨S ∪ rootFieldBadPrimes f, goodCorrectionBound (RootField f) f,
    goodCorrectionBound_pos (RootField f) f, ?_, ?_, ?_⟩
  · intro p hp hnot
    let : Fact p.Prime := ⟨hp⟩
    have hnotS : p ∉ S := fun h => hnot (Finset.mem_union_left _ h)
    have hnotD : ¬ (p : ℤ) ∣ rootFieldExceptionalInteger f := by
      intro hD
      exact hnot (Finset.mem_union_right _ ((mem_rootFieldBadPrimes f).mpr ⟨hp, hD⟩))
    have hz := correction_rootField_prime_eq_zero f hnotD
    have hbound := correction_prime_pow_abs_le_of_stable (RootField f) hf hd hp (hS p hp hnotS)
    exact ⟨hz, hbound, correction_prime_pow_tsum_norm_le (RootField f) f hp hbound hz⟩
  · intro p hp
    exact correction_prime_pow_bounded_of_irreducible (RootField f) hf hd hp
  · intro p hp
    exact ⟨summable_norm_correction_prime_pow_div (RootField f) hsep hp,
      tsum_correction_prime_pow_div_pos (RootField f) hsep hp⟩

/-- The all-prime analytic local statements in the positive-exponent convention. -/
theorem rootField_correction_local_summable_and_pos {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) :
    letI : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
    ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ =>
        ‖correction (RootField f) f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ∧
      0 < 1 + ∑' k : ℕ,
        correction (RootField f) f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1) := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  intro p hp
  exact ⟨summable_norm_correction_prime_pow_succ_div (RootField f) (separable_rat_map hf hd) hp,
    one_add_tsum_correction_prime_pow_succ_div_pos (RootField f) (separable_rat_map hf hd) hp⟩

end RootMean975
