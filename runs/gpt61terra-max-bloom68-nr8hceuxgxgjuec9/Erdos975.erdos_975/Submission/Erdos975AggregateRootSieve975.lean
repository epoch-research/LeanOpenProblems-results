import Submission.Erdos975RankBandSeries975
import Submission.Erdos975RootBandSieve975

/-!
# Aggregate conditional root-band sieve

The finite rank/band summation is independent of how the band witnesses are
obtained.  It needs only explicit coprime prime factorizations, the uniform
prime-power root bound, and finite covers.  It works with a different finite
set of band indices for each rank, with overlaps, and with the floor
`k = (r*t)/b` including `k = 0`.

The first result bounds the total by the *actual* harmonic root mass.  The
last result uses the existing positive root mean for irreducible polynomials
to obtain a uniform `O_f(log N)` aggregate bound.  No smooth-divisor
hypothesis is hidden in the statements.
-/

open Polynomial Finset Filter ArithmeticFunction
open scoped Topology

namespace Erdos975AggregateRootSieve975

open Erdos975RankBandSeries975 Erdos975SourceAudit Erdos975RootResidues
open Erdos975DivisorMoments975 Erdos975RootMeanSieve975
open Erdos975PrimeIntervals975 Erdos975RootBandSieve975 Erdos975WeightedSieve975

/-- A nonnegative weighted finite cover; the covering sets may overlap.
Only the band-index type is specialized to naturals. -/
theorem finite_weighted_cover_le {α : Type*} (s : Finset α) (T : Finset ℕ)
    (V : ℕ → Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hcover : ∀ a ∈ s, ∃ t ∈ T, a ∈ V t) :
    (∑ a ∈ s, w a) ≤ ∑ t ∈ T, ∑ a ∈ V t, w a := by
  classical
  let index (a : α) : ℕ := if ha : a ∈ s then Classical.choose (hcover a ha) else 0
  have hindex (a : α) (ha : a ∈ s) : index a ∈ T ∧ a ∈ V (index a) := by
    dsimp [index]
    simp only [dif_pos ha]
    exact Classical.choose_spec (hcover a ha)
  have hmaps : ∀ a ∈ s, index a ∈ T := fun a ha ↦ (hindex a ha).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps w]
  apply Finset.sum_le_sum
  intro t ht
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hh := (hindex a ha'.1).2
    simpa only [ha'.2] using hh
  · intro a _ _
    exact hw a

/-- Uniform aggregate sieve estimate for arbitrary finite band families.
The prime subset and residual required at each index are explicit inputs. -/
theorem aggregate_root_bands_le_harmonic (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (D : ℝ) (hD : 0 ≤ D) (b : ℕ) (hb : 0 < b) (N : ℕ)
    (R : Finset ℕ) (T : ℕ → Finset ℕ) (V : ℕ → ℕ → Finset ℕ)
    (y : ℕ → ℕ → ℝ)
    (hr : ∀ r ∈ R, 2 ≤ r) (ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t)
    (hy : ∀ r ∈ R, ∀ t ∈ T r, 1 < y r t)
    (hfactor : ∀ r ∈ R, ∀ t ∈ T r, ∀ m ∈ V r t,
      ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
        ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u) :
    (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
      ∑ m ∈ V r t, polynomialRootCoeff f m / (m : ℝ)) ≤
      rankBandConstant (4 * (C : ℝ) * Real.exp 1) D b / 2 *
        harmonicMass (rootNat f) N := by
  have hM : 0 ≤ harmonicMass (rootNat f) N := by
    unfold harmonicMass
    positivity
  have hA : 0 ≤ 4 * (C : ℝ) * Real.exp 1 := by positivity
  apply weighted_nested_sums_le _ D _ hA hD hM b hb R T
    (fun r t ↦ ∑ m ∈ V r t, polynomialRootCoeff f m / (m : ℝ)) hr ht
  intro r hrR t htT
  exact root_band_mass_le_of_coprime_factorization f C hC hroot
    (y r t) (hy r hrR t htT) N ((r * t) / b) (V r t) (hfactor r hrR t htT)

/-- Periodicity converts an arbitrary aggregate of congruence counts for
moduli at most `N` into `2N` times the corresponding root-weighted mass.
There is no band or factorization hypothesis in this step. -/
theorem aggregate_rootCounts_le_twice_cutoff_mul_root_mass
    (f : ℤ[X]) (D : ℝ) (hD : 0 ≤ D) (N : ℕ)
    (R : Finset ℕ) (T : ℕ → Finset ℕ) (V : ℕ → ℕ → Finset ℕ)
    (hmod : ∀ r ∈ R, ∀ t ∈ T r, ∀ m ∈ V r t, m ∈ Ioc 0 N) :
    (∑ r ∈ R, D ^ r * ∑ t ∈ T r, ∑ m ∈ V r t, rootCount f m N) ≤
      2 * (N : ℝ) *
        (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ∑ m ∈ V r t, polynomialRootCoeff f m / (m : ℝ)) := by
  calc
    _ ≤ ∑ r ∈ R, D ^ r * ∑ t ∈ T r, ∑ m ∈ V r t,
        (2 * (N : ℝ)) * (polynomialRootCoeff f m / (m : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD r)
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro m hm
      have hmI := Finset.mem_Ioc.mp (hmod r hr t ht m hm)
      calc
        rootCount f m N ≤ 2 * (N : ℝ) * polynomialRootCoeff f m / m :=
          rootCount_le_density f m N hmI.1 hmI.2
        _ = _ := by ring
    _ = 2 * (N : ℝ) *
        (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ∑ m ∈ V r t, polynomialRootCoeff f m / (m : ℝ)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro m hm
      ring

/-- The same bound for one family per rank when each family is merely
covered by the band subfamilies.  No disjointness or uniqueness is required. -/
theorem aggregate_root_cover_le_harmonic (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (D : ℝ) (hD : 0 ≤ D) (b : ℕ) (hb : 0 < b) (N : ℕ)
    (R : Finset ℕ) (T : ℕ → Finset ℕ) (S : ℕ → Finset ℕ)
    (V : ℕ → ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ)
    (hr : ∀ r ∈ R, 2 ≤ r) (ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t)
    (hcover : ∀ r ∈ R, ∀ m ∈ S r, ∃ t ∈ T r, m ∈ V r t)
    (hy : ∀ r ∈ R, ∀ t ∈ T r, 1 < y r t)
    (hfactor : ∀ r ∈ R, ∀ t ∈ T r, ∀ m ∈ V r t,
      ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
        ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u) :
    (∑ r ∈ R, D ^ r * ∑ m ∈ S r, polynomialRootCoeff f m / (m : ℝ)) ≤
      rankBandConstant (4 * (C : ℝ) * Real.exp 1) D b / 2 *
        harmonicMass (rootNat f) N := by
  have hw (m : ℕ) : 0 ≤ polynomialRootCoeff f m / (m : ℝ) :=
    div_nonneg (Erdos975LocalCorrection.polynomialRootCoeff_nonneg f m) (by positivity)
  calc
    _ ≤ ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
        ∑ m ∈ V r t, polynomialRootCoeff f m / (m : ℝ) := by
      apply Finset.sum_le_sum
      intro r hrR
      exact mul_le_mul_of_nonneg_left
        (finite_weighted_cover_le (S r) (T r) (V r)
          (fun m ↦ polynomialRootCoeff f m / (m : ℝ)) hw (hcover r hrR))
        (pow_nonneg hD r)
    _ ≤ _ := aggregate_root_bands_le_harmonic f C hC hroot D hD b hb N R T V y
      hr ht hy hfactor

/-- A variant requiring no preselected subfamilies: every member of a rank
family only has to admit *some* eligible band and coprime factorization. -/
theorem aggregate_root_exists_le_harmonic (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (D : ℝ) (hD : 0 ≤ D) (b : ℕ) (hb : 0 < b) (N : ℕ)
    (R : Finset ℕ) (T : ℕ → Finset ℕ) (S : ℕ → Finset ℕ)
    (y : ℕ → ℕ → ℝ)
    (hr : ∀ r ∈ R, 2 ≤ r) (ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t)
    (hy : ∀ r ∈ R, ∀ t ∈ T r, 1 < y r t)
    (hexists : ∀ r ∈ R, ∀ m ∈ S r, ∃ t ∈ T r,
      ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
        ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u) :
    (∑ r ∈ R, D ^ r * ∑ m ∈ S r, polynomialRootCoeff f m / (m : ℝ)) ≤
      rankBandConstant (4 * (C : ℝ) * Real.exp 1) D b / 2 *
        harmonicMass (rootNat f) N := by
  classical
  let V (r t : ℕ) : Finset ℕ := (S r).filter (fun m ↦
    ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
      ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u)
  refine aggregate_root_cover_le_harmonic f C hC hroot D hD b hb N R T S V y hr ht ?_ hy ?_
  · intro r hrR m hm
    obtain ⟨t, htT, hfactor⟩ := hexists r hrR m hm
    refine ⟨t, htT, ?_⟩
    dsimp [V]
    simpa only [Finset.mem_filter] using And.intro hm hfactor
  · intro r hrR t htT m hm
    dsimp [V] at hm
    simp only [Finset.mem_filter] at hm
    exact hm.2

/-- Eventual logarithmic bound for the aggregate of any finitely-covered
rank families.  The constant is fixed before `N`, the rank sets, the bands,
the families and the factorization witnesses are chosen. -/
theorem aggregate_root_cover_eventually_log (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (D : ℝ) (hD : 0 ≤ D) (b : ℕ) (hb : 0 < b) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ (R : Finset ℕ) (T : ℕ → Finset ℕ) (S : ℕ → Finset ℕ)
        (V : ℕ → ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ),
      (∀ r ∈ R, 2 ≤ r) → (∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) →
      (∀ r ∈ R, ∀ m ∈ S r, ∃ t ∈ T r, m ∈ V r t) →
      (∀ r ∈ R, ∀ t ∈ T r, 1 < y r t) →
      (∀ r ∈ R, ∀ t ∈ T r, ∀ m ∈ V r t,
        ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
          ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u) →
      (∑ r ∈ R, D ^ r * ∑ m ∈ S r, polynomialRootCoeff f m / (m : ℝ)) ≤
        B * (1 + Real.log (N : ℝ)) := by
  obtain ⟨B₀, hB₀, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  let K := rankBandConstant (4 * (C : ℝ) * Real.exp 1) D b / 2
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (rankBandConstant_pos _ _ _) (by norm_num)
  refine ⟨K * B₀, mul_pos hK hB₀, ?_⟩
  filter_upwards [hmean] with N hN
  intro R T S V y hr ht hcover hy hfactor
  calc
    _ ≤ K * harmonicMass (rootNat f) N :=
      aggregate_root_cover_le_harmonic f C hC hroot D hD b hb N R T S V y
        hr ht hcover hy hfactor
    _ ≤ K * (B₀ * (1 + Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hN hK.le
    _ = (K * B₀) * (1 + Real.log (N : ℝ)) := by ring

/-- A direct existential-band formulation with a literal `log N` on the
right.  The eventual bound is uniform in all finite families and bands. -/
theorem aggregate_root_exists_eventually_log (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (D : ℝ) (hD : 0 ≤ D) (b : ℕ) (hb : 0 < b) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ (R : Finset ℕ) (T : ℕ → Finset ℕ) (S : ℕ → Finset ℕ)
        (y : ℕ → ℕ → ℝ),
      (∀ r ∈ R, 2 ≤ r) → (∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) →
      (∀ r ∈ R, ∀ t ∈ T r, 1 < y r t) →
      (∀ r ∈ R, ∀ m ∈ S r, ∃ t ∈ T r,
        ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
          ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u) →
      (∑ r ∈ R, D ^ r * ∑ m ∈ S r, polynomialRootCoeff f m / (m : ℝ)) ≤
        B * Real.log (N : ℝ) := by
  obtain ⟨B₀, hB₀, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  let K := rankBandConstant (4 * (C : ℝ) * Real.exp 1) D b / 2
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (rankBandConstant_pos _ _ _) (by norm_num)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)
  refine ⟨2 * K * B₀, by positivity, ?_⟩
  filter_upwards [hmean, hlog] with N hN hlogN
  intro R T S y hr ht hy hexists
  calc
    _ ≤ K * harmonicMass (rootNat f) N :=
      aggregate_root_exists_le_harmonic f C hC hroot D hD b hb N R T S y hr ht hy hexists
    _ ≤ K * (B₀ * (1 + Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hN hK.le
    _ ≤ K * (B₀ * (2 * Real.log (N : ℝ))) := by gcongr; linarith
    _ = (2 * K * B₀) * Real.log (N : ℝ) := by ring

/-- The same conditional sieve bound with no separate prime-power-root
hypothesis: irreducibility supplies the uniform `C` via the existing global
root bound.  For fixed `D` and `b` the implicit constant depends only on
`f`, `D` and `b`. -/
theorem aggregate_root_exists_eventually_log_of_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    (D : ℝ) (hD : 0 ≤ D) (b : ℕ) (hb : 0 < b) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ (R : Finset ℕ) (T : ℕ → Finset ℕ) (S : ℕ → Finset ℕ)
        (y : ℕ → ℕ → ℝ),
      (∀ r ∈ R, 2 ≤ r) → (∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) →
      (∀ r ∈ R, ∀ t ∈ T r, 1 < y r t) →
      (∀ r ∈ R, ∀ m ∈ S r, ∃ t ∈ T r,
        ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / b),
          ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u) →
      (∑ r ∈ R, D ^ r * ∑ m ∈ S r, polynomialRootCoeff f m / (m : ℝ)) ≤
        B * Real.log (N : ℝ) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible f hprim hirr
  obtain ⟨C, hC, hroot⟩ :=
    Erdos975RootMajorant975.uniform_prime_power_root_bound f hfdeg hsep
  exact aggregate_root_exists_eventually_log f hfdeg hirr C hC hroot D hD b hb

#print axioms finite_weighted_cover_le
#print axioms aggregate_root_bands_le_harmonic
#print axioms aggregate_rootCounts_le_twice_cutoff_mul_root_mass
#print axioms aggregate_root_cover_le_harmonic
#print axioms aggregate_root_exists_le_harmonic
#print axioms aggregate_root_cover_eventually_log
#print axioms aggregate_root_exists_eventually_log
#print axioms aggregate_root_exists_eventually_log_of_irreducible

end Erdos975AggregateRootSieve975
