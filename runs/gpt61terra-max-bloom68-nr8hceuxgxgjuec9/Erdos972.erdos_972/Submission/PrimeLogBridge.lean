import Submission.PrimeMertens
import Submission.PrimeIntervals

/-!
# Relating prime Mertens mass to log-interval weights

Closed interval weights may double count a boundary prime; this only strengthens
the upper bound for the cumulative mass and avoids any generic-position
assumption on the logarithmic grid.
-/

open scoped BigOperators

noncomputable section
namespace Erdos972.PrimeEstimates

open Erdos972.BrunTitchmarsh

/-- All closed-interval prime weights are nonnegative. -/
theorem primeLogInterval_nonneg (u v : ℝ) : 0 ≤ primeLogInterval u v := by
  unfold primeLogInterval
  exact Finset.sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

/-- A closed interval has positive prime weight exactly when it contains a prime. -/
theorem primeLogInterval_pos_iff {u v : ℝ} (hv : 0 ≤ v) :
    0 < primeLogInterval u v ↔
      ∃ p : ℕ, p.Prime ∧ u ≤ p ∧ (p : ℝ) ≤ v := by
  have hw (p : ℕ) (_hp : p ∈ (Finset.Icc ⌈u⌉₊ ⌊v⌋₊).filter Nat.Prime) :
      0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  rw [primeLogInterval, Finset.sum_pos_iff_of_nonneg hw]
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hv]
  constructor
  · rintro ⟨p, ⟨⟨hlo, hhi⟩, hp⟩, _⟩
    exact ⟨p, hp, hlo, hhi⟩
  · rintro ⟨p, hp, hlo, hhi⟩
    refine ⟨p, ⟨⟨hlo, hhi⟩, hp⟩, ?_⟩
    exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.pos)

/-- In particular, the weight of a bin vanishes exactly when it has no prime. -/
theorem primeLogInterval_eq_zero_iff {u v : ℝ} (hv : 0 ≤ v) :
    primeLogInterval u v = 0 ↔
      ¬ ∃ p : ℕ, p.Prime ∧ u ≤ p ∧ (p : ℝ) ≤ v := by
  constructor
  · intro hz hp
    have hpos := (primeLogInterval_pos_iff hv).2 hp
    linarith
  · intro hp
    have hn : ¬ 0 < primeLogInterval u v := fun h => hp ((primeLogInterval_pos_iff hv).1 h)
    exact le_antisymm (not_lt.mp hn) (primeLogInterval_nonneg u v)

/-- The change in the cumulative prime weight is at most the weight in the
corresponding closed interval. -/
theorem primeLogSumReal_sub_le_interval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    primeLogSumReal v - primeLogSumReal u ≤ primeLogInterval u v := by
  classical
  let su : Finset ℕ := Nat.primesLE ⌊u⌋₊
  let sv : Finset ℕ := Nat.primesLE ⌊v⌋₊
  let si : Finset ℕ := (Finset.Icc ⌈u⌉₊ ⌊v⌋₊).filter Nat.Prime
  let w : ℕ → ℝ := fun p => Real.log (p : ℝ) / (p : ℝ)
  have hsub : su ⊆ sv := by
    intro p hp
    simp only [su, sv, Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_le_floor huv), hp.2⟩
  have hmem : sv \ su ⊆ si := by
    intro p hp
    have hpv : p ≤ ⌊v⌋₊ ∧ p.Prime := by
      simpa [sv, Nat.mem_primesLE] using (Finset.mem_sdiff.mp hp).1
    have hpnot : p ∉ su := (Finset.mem_sdiff.mp hp).2
    have hpgt : ⌊u⌋₊ < p := by
      by_contra h
      apply hpnot
      simp only [su, Nat.mem_primesLE]
      exact ⟨Nat.le_of_not_gt h, hpv.2⟩
    have hup : u ≤ (p : ℝ) := le_of_lt ((Nat.floor_lt hu).mp hpgt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hup, hpv.1⟩, hpv.2⟩
  have hnonneg (p : ℕ) : 0 ≤ w p :=
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  change (∑ p ∈ sv, w p) - (∑ p ∈ su, w p) ≤ ∑ p ∈ si, w p
  calc
    (∑ p ∈ sv, w p) - (∑ p ∈ su, w p) = ∑ p ∈ sv \ su, w p := by
      have h := Finset.sum_sdiff (f := w) hsub
      linarith
    _ ≤ ∑ p ∈ si, w p := Finset.sum_le_sum_of_subset_of_nonneg hmem fun p _ _ => hnonneg p

/-- A block of consecutive closed log bins dominates the Mertens mass gained
across the whole block, even when a prime occurs exactly at a bin boundary. -/
theorem primeLogSumReal_sub_le_logBins (t h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    primeLogSumReal (Real.exp (t + (n : ℝ) * h)) - primeLogSumReal (Real.exp t) ≤
      ∑ i ∈ Finset.range n,
        primeLogInterval (Real.exp (t + (i : ℝ) * h))
          (Real.exp (t + ((i + 1 : ℕ) : ℝ) * h)) := by
  let f : ℕ → ℝ := fun i => primeLogSumReal (Real.exp (t + (i : ℝ) * h))
  have htel : (∑ i ∈ Finset.range n, (f (i + 1) - f i)) =
      primeLogSumReal (Real.exp (t + (n : ℝ) * h)) - primeLogSumReal (Real.exp t) := by
    simpa [f] using Finset.sum_range_sub f n
  rw [← htel]
  apply Finset.sum_le_sum
  intro i hi
  apply primeLogSumReal_sub_le_interval (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

/-- Mertens gives a uniform lower bound for the sum of weights over any
finite consecutive block of closed logarithmic bins. The error is independent
of the starting point, bin width, and number of bins. -/
theorem exists_logBins_mass_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t h : ℝ, Real.log 2 ≤ t → 0 ≤ h → ∀ n : ℕ,
      (n : ℝ) * h - C ≤
        ∑ i ∈ Finset.range n,
          primeLogInterval (Real.exp (t + (i : ℝ) * h))
            (Real.exp (t + ((i + 1 : ℕ) : ℝ) * h)) := by
  obtain ⟨C, hC, hM⟩ := primeMertensEstimate_real
  refine ⟨2 * C, by positivity, ?_⟩
  intro t h ht hh n
  have htwo : (2 : ℝ) = Real.exp (Real.log 2) := by rw [Real.exp_log (by norm_num)]
  have hstart : 2 ≤ Real.exp t := by
    rw [htwo]
    exact Real.exp_le_exp.mpr ht
  have htend : t ≤ t + (n : ℝ) * h := by
    have hm := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hh
    linarith
  have hend : 2 ≤ Real.exp (t + (n : ℝ) * h) :=
    hstart.trans (Real.exp_le_exp.mpr htend)
  have hstartM := abs_le.mp (hM hstart)
  have hendM := abs_le.mp (hM hend)
  simp only [Real.log_exp] at hstartM hendM
  have hcover := primeLogSumReal_sub_le_logBins t h hh n
  linarith [hstartM.2, hendM.1]

/-- For a fixed sufficiently small bin width, the local upper bound holds
simultaneously for every bin in every sufficiently late log-grid. -/
theorem exists_logBins_mass_upper_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
        primeLogInterval (Real.exp (t + (n : ℝ) * h))
          (Real.exp (t + ((n + 1 : ℕ) : ℝ) * h)) ≤ (2 + ε) * h := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_small_log_interval_upper hε
  refine ⟨δ, hδpos, ?_⟩
  intro h hh hhle
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hδ h hh hhle)
  refine ⟨T, ?_⟩
  intro t ht n
  have htn : T ≤ t + (n : ℝ) * h := by
    have hn : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
    linarith
  have hb := hT (t + (n : ℝ) * h) htn
  have heq : t + ((n + 1 : ℕ) : ℝ) * h = (t + (n : ℝ) * h) + h := by
    push_cast
    ring
  simpa only [heq] using hb

end Erdos972.PrimeEstimates

#print axioms Erdos972.PrimeEstimates.primeLogSumReal_sub_le_interval
#print axioms Erdos972.PrimeEstimates.primeLogSumReal_sub_le_logBins

#print axioms Erdos972.PrimeEstimates.exists_logBins_mass_lower_bound

#print axioms Erdos972.PrimeEstimates.exists_logBins_mass_upper_bound

#print axioms Erdos972.PrimeEstimates.primeLogInterval_pos_iff

#print axioms Erdos972.PrimeEstimates.primeLogInterval_eq_zero_iff
