import Submission.GPY.UniformEulerFactors
import Submission.GPY.PrimeReciprocalProduct

/-!
# Uniform logarithmic bounds for growing-tuple Euler products

For each fixed tuple size, the normalized GPY mass and prime-conditioned
Euler products are bounded by a fixed power of `1 + log H`, uniformly for
all shifts in `[0,H]` and all complex arguments in the closed nonnegative
half-plane.  The proof splits the primes at `H`: the small primes use the
reciprocal-prime sum and the large primes use the quadratic cancellation.
This is a global product bound, not yet the uniform asymptotic of the
truncated divisor sums.
-/

open Complex Real Finset Filter Set
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.UniformEulerProduct
open GPY.FactorExp GPY.UniformEulerFactors GPY.PrimeReciprocalProduct
open GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.ScaleBounds

/-- A convergent universal comparison series for the quadratic tail. -/
noncomputable def squareSeries : ℝ := ∑' n : ℕ, (1 / (n : ℝ)) ^ 2

theorem squareSeries_nonneg : 0 ≤ squareSeries := by
  unfold squareSeries
  exact tsum_nonneg (fun n => sq_nonneg _)

theorem summable_squareSeries : Summable (fun n : ℕ => (1 / (n : ℝ)) ^ 2) := by
  simpa only [one_div_pow] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))

/-- A finite Euler product with an `exp(A/p)` small-prime bound and an
`O(B/p²)` large-prime bound has a logarithmic-power majorant. -/
theorem finite_product_bound (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, ¬ p.Prime → F p = 1) →
      (∀ p ∈ P, p.Prime → p ≤ H → ‖F p‖ ≤ Real.exp (A / (p : ℝ))) →
      (∀ p ∈ P, p.Prime → H < p → ‖F p - 1‖ ≤ B * (1 / (p : ℝ)) ^ 2) →
      ‖∏ p ∈ P, F p‖ ≤ C * logScale H ^ m := by
  classical
  obtain ⟨D, hD, m, hsmallBound⟩ := exp_prime_sum_le_logScale_pow A hA
  refine ⟨D * Real.exp (B * squareSeries), by positivity, m, ?_⟩
  intro H P F hnon hsmall hlarge
  let Q := P.filter Nat.Prime
  let Qs := Q.filter (fun p => p ≤ H)
  let Ql := Q.filter (fun p => ¬ p ≤ H)
  have hQ : (∏ p ∈ P, F p) = ∏ p ∈ Q, F p := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hprime : p.Prime
    · simp [hprime]
    · simp [hprime, hnon p hp hprime]
  have hsplit : (∏ p ∈ Q, ‖F p‖) = (∏ p ∈ Qs, ‖F p‖) * ∏ p ∈ Ql, ‖F p‖ := by
    exact (Finset.prod_filter_mul_prod_filter_not Q (fun p => p ≤ H) _).symm
  have hs : (∏ p ∈ Qs, ‖F p‖) ≤ D * logScale H ^ m := by
    calc
      _ ≤ ∏ p ∈ Qs, Real.exp (A / (p : ℝ)) := by
        apply Finset.prod_le_prod (fun p hp => norm_nonneg _)
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpQ := Finset.mem_filter.mp hp'.1
        exact hsmall p hpQ.1 hpQ.2 hp'.2
      _ = Real.exp (∑ p ∈ Qs, A / (p : ℝ)) := (Real.exp_sum Qs _).symm
      _ ≤ D * logScale H ^ m := by
        apply hsmallBound H Qs
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact ⟨(Finset.mem_filter.mp hp'.1).2, hp'.2⟩
  have hl : (∏ p ∈ Ql, ‖F p‖) ≤ Real.exp (B * squareSeries) := by
    have hlocal (p : ℕ) (hp : p ∈ Ql) :
        ‖F p‖ ≤ Real.exp (B * (1 / (p : ℝ)) ^ 2) := by
      have hp' := Finset.mem_filter.mp hp
      have hpQ := Finset.mem_filter.mp hp'.1
      have hbig : H < p := by omega
      have htri := norm_add_le (1 : ℂ) (F p - 1)
      simp only [add_sub_cancel, norm_one] at htri
      have hbound := hlarge p hpQ.1 hpQ.2 hbig
      have hexp := Real.add_one_le_exp (B * (1 / (p : ℝ)) ^ 2)
      linarith
    have htail : (∑ p ∈ Ql, B * (1 / (p : ℝ)) ^ 2) ≤ B * squareSeries := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (summable_squareSeries.sum_le_tsum Ql (fun n hn => sq_nonneg _)) hB
    calc
      _ ≤ ∏ p ∈ Ql, Real.exp (B * (1 / (p : ℝ)) ^ 2) :=
        Finset.prod_le_prod (fun p hp => norm_nonneg _) hlocal
      _ = Real.exp (∑ p ∈ Ql, B * (1 / (p : ℝ)) ^ 2) := (Real.exp_sum Ql _).symm
      _ ≤ Real.exp (B * squareSeries) := Real.exp_le_exp.mpr htail
  rw [hQ, norm_prod, hsplit]
  have hm := mul_le_mul hs hl (Finset.prod_nonneg (fun p hp => norm_nonneg _))
    (mul_nonneg hD.le (pow_nonneg (by have := logScale_ge_one H; linarith) _))
  calc
    _ ≤ (D * logScale H ^ m) * Real.exp (B * squareSeries) := hm
    _ = (D * Real.exp (B * squareSeries)) * logScale H ^ m := by ring

/-- A finite upper envelope for all prime-conditioned tail constants of
degree at most `k`. -/
noncomputable def primeTailBound (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k + 1), GPY.PrimeEulerAnalytic.primeBound d

theorem primeTailBound_nonneg (k : ℕ) : 0 ≤ primeTailBound k := by
  unfold primeTailBound
  exact Finset.sum_nonneg (fun d hd => GPY.PrimeEulerAnalytic.primeBound_nonneg d)

theorem primeBound_le_primeTailBound {k d : ℕ} (hd : d ≤ k) :
    GPY.PrimeEulerAnalytic.primeBound d ≤ primeTailBound k := by
  unfold primeTailBound
  apply Finset.single_le_sum (fun j hj => GPY.PrimeEulerAnalytic.primeBound_nonneg j)
  exact Finset.mem_range.mpr (by omega)

/-- A pair of nonnegative-real-part arguments lies in the convergence region
of both normalized Euler products. -/
theorem nonnegative_pair_mem_region (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    (s, t) ∈ GPY.MassEulerAnalytic.region := by
  simp only [GPY.MassEulerAnalytic.region, Set.mem_ofPred_eq, Complex.add_re]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform finite-product bound for all mass tuples of a given size. -/
theorem mass_finite_product_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (S : Finset ℕ),
      S.card = k → S.sup id ≤ H → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
      ∀ P : Finset ℕ, ‖∏ p ∈ P, GPY.MassEulerAnalytic.factor S p (s, t)‖ ≤
        C * logScale H ^ m := by
  obtain ⟨C, hC, m, hbound⟩ := finite_product_bound (8 * (k : ℝ)) (normalizedBound k)
    (by positivity) (normalizedBound_nonneg k)
  refine ⟨C, hC, m, ?_⟩
  intro H S hk hsup s t hs ht P
  apply hbound H P (fun p => GPY.MassEulerAnalytic.factor S p (s, t))
  · intro p hp hnp
    simp [GPY.MassEulerAnalytic.factor, hnp]
  · intro p hp hprime hpH
    simpa only [hk] using norm_mass_factor_le_exp S hprime s t hs ht
  · intro p hp hprime hHp
    have hsp : S.sup id < p := lt_of_le_of_lt hsup hHp
    simpa only [hk] using norm_mass_factor_sub_one_le S hprime hsp s t hs ht

/-- Uniform infinite-product bound for all mass tuples of a given size. -/
theorem mass_euler_product_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (S : Finset ℕ),
      S.card = k → S.sup id ≤ H → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
      ‖∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (s, t)‖ ≤ C * logScale H ^ m := by
  obtain ⟨C, hC, m, hbound⟩ := mass_finite_product_uniform k
  refine ⟨C, hC, m, ?_⟩
  intro H S hk hsup s t hs ht
  have hz := nonnegative_pair_mem_region s t hs ht
  have hlim := ((GPY.MassEulerAnalytic.hasProdLocallyUniformlyOn_factor S).hasProd hz).multipliable
    |>.tendsto_prod_tprod_nat
  apply le_of_tendsto hlim.norm
  filter_upwards [] with M
  exact hbound H S hk hsup s t hs ht (Finset.range M)

/-- Uniform finite-product bound for all prime-conditioned tuples of a
given size and distinguished shifts in the same window. -/
theorem prime_finite_product_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      S.card = k → S.sup id ≤ H → h ≤ H → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
      ∀ P : Finset ℕ, ‖∏ p ∈ P, GPY.PrimeEulerAnalytic.factor S h p (s, t)‖ ≤
        C * logScale H ^ m := by
  obtain ⟨C, hC, m, hbound⟩ := finite_product_bound (11 * (k : ℝ)) (primeTailBound k)
    (by positivity) (primeTailBound_nonneg k)
  refine ⟨C, hC, m, ?_⟩
  intro H S h hk hsup hh s t hs ht P
  apply hbound H P (fun p => GPY.PrimeEulerAnalytic.factor S h p (s, t))
  · intro p hp hnp
    simp [GPY.PrimeEulerAnalytic.factor, hnp]
  · intro p hp hprime hpH
    simpa only [hk] using norm_prime_factor_le_exp S h hprime s t hs ht
  · intro p hp hprime hHp
    have hsu : (insert h S).sup id ≤ H := by
      simp only [Finset.sup_insert, id_eq]
      exact max_le hh hsup
    have hsp : (insert h S).sup id < p := lt_of_le_of_lt hsu hHp
    have hlocal := norm_prime_factor_sub_one_le S h hprime hsp s t hs ht
    have hd : GPY.PrimeEulerAnalytic.degree S h ≤ k := by
      simpa only [hk] using prime_degree_le_card S h
    exact hlocal.trans (mul_le_mul_of_nonneg_right (primeBound_le_primeTailBound hd) (sq_nonneg _))

/-- Uniform infinite-product bound for prime-conditioned tuples and shifts. -/
theorem prime_euler_product_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      S.card = k → S.sup id ≤ H → h ≤ H → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
      ‖∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (s, t)‖ ≤ C * logScale H ^ m := by
  obtain ⟨C, hC, m, hbound⟩ := prime_finite_product_uniform k
  refine ⟨C, hC, m, ?_⟩
  intro H S h hk hsup hh s t hs ht
  have hz := nonnegative_pair_mem_region s t hs ht
  have hlim := ((GPY.PrimeEulerAnalytic.hasProdLocallyUniformlyOn_factor S h).hasProd hz).multipliable
    |>.tendsto_prod_tprod_nat
  apply le_of_tendsto hlim.norm
  filter_upwards [] with M
  exact hbound H S h hk hsup hh s t hs ht (Finset.range M)

#print axioms finite_product_bound
#print axioms primeBound_le_primeTailBound
#print axioms mass_finite_product_uniform
#print axioms mass_euler_product_uniform
#print axioms prime_finite_product_uniform
#print axioms prime_euler_product_uniform
end GPY.UniformEulerProduct
