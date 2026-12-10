import Submission.Proof.SharpDefs

/-! # A logarithmic lower bound for the sieve mass

Group the harmonic sum by the set of prime factors of its denominator. On a
fixed fiber, factorization embeds the denominators into a finite box of positive
exponents. Enlarging to the whole box gives a product of geometric sums.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

/-- The positive exponents at a prime contribute at most its local weight. -/
private theorem prime_sum_le {p : ℕ} (hp : p.Prime) (Q : ℕ) :
    (∑ e ∈ Icc 1 Q, (p : ℝ)⁻¹ ^ e) ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  calc
    _ ≤ (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) := by
      simpa only [Ico_add_one_right_eq_Icc, pow_one] using
        (geom_sum_Ico_le_of_lt_one (m := 1) (n := Q + 1)
          (inv_nonneg.mpr (Nat.cast_nonneg p) : 0 ≤ (p : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hp'))
    _ = _ := by field_simp

/-- Bound the reciprocals with exactly `A` as prime support, without imposing
any squarefreeness on the denominators themselves. -/
private theorem fiber_le_wt (Q : ℕ) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    (∑ n ∈ Icc 1 Q with n.primeFactors = A, (n : ℝ)⁻¹) ≤ wt A := by
  classical
  let T := (Icc 1 Q).filter fun n => n.primeFactors = A
  let v (n : ℕ) (p : A) := n.factorization p
  let value (e : A → ℕ) := ∏ p : A, (p : ℕ) ^ e p
  have rebuild (n : ℕ) (hn : n ∈ T) : value (v n) = n := by
    obtain ⟨hnI, hsupp⟩ := mem_filter.mp hn
    have hn1 := (mem_Icc.mp hnI).1
    change (∏ p : A, (p : ℕ) ^ n.factorization p) = n
    rw [← hsupp]
    exact (Nat.prod_primeFactors_coe_pow_factorization (by omega)).symm
  have hinj : Set.InjOn v T := by
    intro m hm n hn h
    exact (rebuild m hm).symm.trans ((congrArg value h).trans (rebuild n hn))
  have hbox : T.image v ⊆ Fintype.piFinset (fun _ : A => Icc 1 Q) := by
    refine image_subset_iff.mpr fun n hn => Fintype.mem_piFinset.mpr fun p => ?_
    obtain ⟨hnI, hsupp⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hnI
    have hp : p.val ∈ n.factorization.support := by
      rw [Nat.support_factorization, hsupp]
      exact p.property
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp),
      (Nat.factorization_lt p.val (by omega)).le.trans hnQ⟩
  let term (e : A → ℕ) := ∏ p : A, (p.val : ℝ)⁻¹ ^ e p
  have hterm (e : A → ℕ) : term e = (value e : ℝ)⁻¹ := by
    simp only [term, value, Nat.cast_prod, Nat.cast_pow, inv_pow, prod_inv_distrib]
  calc
    (∑ n ∈ T, (n : ℝ)⁻¹) = ∑ e ∈ T.image v, term e := by
      rw [sum_image hinj]
      exact sum_congr rfl fun n hn => by rw [hterm, rebuild n hn]
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : A => Icc 1 Q), term e :=
      sum_le_sum_of_subset_of_nonneg hbox fun e _ _ => by rw [hterm]; positivity
    _ = ∏ p : A, ∑ e ∈ Icc 1 Q, (p.val : ℝ)⁻¹ ^ e :=
      sum_prod_piFinset (Icc 1 Q) (fun (p : A) e => (p.val : ℝ)⁻¹ ^ e)
    _ ≤ wt A := by
      rw [prod_coe_sort A (fun p => ∑ e ∈ Icc 1 Q, (p : ℝ)⁻¹ ^ e)]
      exact prod_le_prod (fun p _ => sum_nonneg fun e _ => pow_nonneg (by positivity) e)
        fun p hp => prime_sum_le (hA p hp) Q

/-- The family captures the prime support of every positive denominator up to
`Q`, so its mass dominates the harmonic sum and hence `log (Q + 1)`. -/
theorem log_le_mass {s : Finset ℕ} {Q : ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hfull : Nat.primesLE Q ⊆ s) : Real.log ((Q : ℝ) + 1) ≤ mass s Q := by
  have hmem (n : ℕ) (hn : n ∈ Icc 1 Q) : n.primeFactors ∈ family s Q := by
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hn
    refine mem_family.mpr ⟨?_, (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)).trans hnQ⟩
    exact fun p hp => hfull (Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hnQ, Nat.prime_of_mem_primeFactors hp⟩)
  calc
    Real.log ((Q : ℝ) + 1) ≤ ∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast] using log_add_one_le_harmonic Q
    _ = ∑ A ∈ family s Q, ∑ n ∈ Icc 1 Q with n.primeFactors = A, (n : ℝ)⁻¹ :=
      (sum_fiberwise_of_maps_to hmem (fun n => (n : ℝ)⁻¹)).symm
    _ ≤ mass s Q := sum_le_sum fun A hA => fiber_le_wt Q A (fun p hp => hs p ((mem_family.mp hA).1 hp))


end Erdos970.Research.Brun.Sharp
