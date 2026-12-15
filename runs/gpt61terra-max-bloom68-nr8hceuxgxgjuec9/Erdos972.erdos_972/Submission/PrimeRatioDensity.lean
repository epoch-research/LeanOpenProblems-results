import Submission.PrimeRatioLogSubdivision
import Submission.PrimeRatioPacking
import Submission.GenericSlopes

/-!
# Density of ratios of primes

The proof combines elementary prime Mertens mass with the upper-bound sieve,
and an odd-cycle packing argument on logarithmic bins.  It establishes prime
ratio density, not the universal assertion of Erdős 972.
-/

open scoped BigOperators

noncomputable section

namespace Erdos972.PrimeRatioDensity

open Erdos972.BrunTitchmarsh Erdos972.PrimeEstimates

/-- Prime weight in the `i`th closed logarithmic bin. -/
def logBinMass (t δ : ℝ) (i : ℕ) : ℝ :=
  primeLogInterval (Real.exp (t + (i : ℝ) * δ))
    (Real.exp (t + ((i + 1 : ℕ) : ℝ) * δ))

/-- Choose the odd-cycle length and bin width with strict safety margins for
both forbidden gaps.  In the proof the width is `(log a + log b)/(2h+1)`. -/
theorem exists_log_grid {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    ∃ h : ℕ, 0 < h ∧ ∃ δ : ℝ, 0 < δ ∧
      Real.log a < ((h : ℝ) - 1) * δ ∧ ((h : ℝ) + 2) * δ < Real.log b := by
  let u : ℝ := Real.log a
  let v : ℝ := Real.log b
  have hu : 0 < u := Real.log_pos ha
  have huv : u < v := Real.log_lt_log (by linarith) hab
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hsum : 0 < u + v := by linarith
  obtain ⟨h, hh⟩ := exists_nat_gt (max (2 : ℝ) (3 * (u + v) / (v - u)))
  have hh2 : (2 : ℝ) < h := (le_max_left _ _).trans_lt hh
  have hhpos : 0 < (h : ℝ) := by linarith
  have hhNat : 0 < h := by exact_mod_cast hhpos
  have hlarge : 3 * (u + v) < (h : ℝ) * (v - u) :=
    (div_lt_iff₀ hvu).1 ((le_max_right _ _).trans_lt hh)
  have hmargin : 3 * (u + v) < (2 * (h : ℝ) + 1) * (v - u) := by
    nlinarith [mul_pos (show 0 < (h : ℝ) + 1 by linarith) hvu]
  let δ : ℝ := (u + v) / (2 * (h : ℝ) + 1)
  have hL : 0 < 2 * (h : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hsum hL
  have hid : (2 * (h : ℝ) + 1) * δ = u + v := by
    dsimp [δ]
    field_simp
  have hlo : u < ((h : ℝ) - 1) * δ := by nlinarith [hid, hmargin]
  have hhi : ((h : ℝ) + 2) * δ < v := by nlinarith [hid, hmargin]
  exact ⟨h, hhNat, δ, hδ, hlo, hhi⟩

/-- If no desired prime ratio exists, two bins at either of the two critical
separations cannot both have positive prime mass.  The argument works for
closed bins because the grid has strict margins. -/
theorem logBinMass_avoids_gaps {N h : ℕ} {a b t δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hlo : Real.log a < ((h : ℝ) - 1) * δ)
    (hhi : ((h : ℝ) + 2) * δ < Real.log b)
    (hN : (N : ℝ) < Real.exp t)
    (hforbid : ∀ p q : ℕ, p.Prime → N < p → q.Prime →
      ¬ (a < (q : ℝ) / (p : ℝ) ∧ (q : ℝ) / (p : ℝ) < b)) :
    ∀ i j, 0 < logBinMass t δ i → 0 < logBinMass t δ j →
      ¬ (j = i+h ∨ j = i+(h+1)) := by
  intro i j hi hj hgap
  obtain ⟨p, hp, hpLo, hpHi⟩ :=
    (primeLogInterval_pos_iff (Real.exp_pos _).le).1 hi
  obtain ⟨q, hq, hqLo, hqHi⟩ :=
    (primeLogInterval_pos_iff (Real.exp_pos _).le).1 hj
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hpstart : Real.exp t ≤ (p : ℝ) := by
    have hn : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ.le
    exact (Real.exp_le_exp.mpr (by linarith)).trans hpLo
  have hpN : N < p := by
    have hreal : (N : ℝ) < (p : ℝ) := hN.trans_le hpstart
    exact_mod_cast hreal
  have hpLogLo := Real.log_le_log (Real.exp_pos _) hpLo
  have hpLogHi := Real.log_le_log hp0 hpHi
  have hqLogLo := Real.log_le_log (Real.exp_pos _) hqLo
  have hqLogHi := Real.log_le_log hq0 hqHi
  rw [Real.log_exp] at hpLogLo hpLogHi hqLogLo hqLogHi
  push_cast at hpLogHi hqLogHi
  have hgapLoNat : i+h ≤ j := by omega
  have hgapHiNat : j ≤ i+(h+1) := by omega
  have hgapLo : (i : ℝ) + (h : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgapLoNat
  have hgapHi : (j : ℝ) ≤ (i : ℝ) + ((h : ℝ) + 1) := by exact_mod_cast hgapHiNat
  have hgapLoMul := mul_le_mul_of_nonneg_right hgapLo hδ.le
  have hgapHiMul := mul_le_mul_of_nonneg_right hgapHi hδ.le
  have hdifLo : ((h : ℝ) - 1) * δ ≤ Real.log (q : ℝ) - Real.log (p : ℝ) := by
    nlinarith
  have hdifHi : Real.log (q : ℝ) - Real.log (p : ℝ) ≤ ((h : ℝ) + 2) * δ := by
    nlinarith
  have hratpos : 0 < (q : ℝ) / (p : ℝ) := div_pos hq0 hp0
  have hlogratio : Real.log ((q : ℝ) / (p : ℝ)) =
      Real.log (q : ℝ) - Real.log (p : ℝ) := Real.log_div hq0.ne' hp0.ne'
  have hratioLo : a < (q : ℝ) / (p : ℝ) :=
    (Real.log_lt_log_iff ha hratpos).1 (by rw [hlogratio]; linarith)
  have hratioHi : (q : ℝ) / (p : ℝ) < b :=
    (Real.log_lt_log_iff hratpos hb).1 (by rw [hlogratio]; linarith)
  exact hforbid p q hp hpN hq ⟨hratioLo, hratioHi⟩

/-- For any open ratio interval strictly above one and any cutoff, there
are two primes with the denominator beyond the cutoff and ratio in the interval. -/
theorem exists_primes_ratio (N : ℕ) {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧
      a < (q : ℝ) / (p : ℝ) ∧ (q : ℝ) / (p : ℝ) < b := by
  by_contra hnone
  have hforbid : ∀ p q : ℕ, p.Prime → N < p → q.Prime →
      ¬ (a < (q : ℝ) / (p : ℝ) ∧ (q : ℝ) / (p : ℝ) < b) := by
    intro p q hp hpN hq hrat
    exact hnone ⟨p, q, hp, hpN, hq, hrat.1, hrat.2⟩
  obtain ⟨h, hh, δ, hδ, hlo, hhi⟩ := exists_log_grid ha hab
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  let ε : ℝ := 1 / (2 * (h : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcoef : (h : ℝ) * (2 + ε) = 2 * (h : ℝ) + 1 / 2 := by
    dsimp [ε]
    field_simp
  obtain ⟨C, hC, hLower⟩ := exists_logBins_mass_lower_bound
  obtain ⟨T, hUpper⟩ := exists_fixed_logBins_mass_upper_bound hε hδ
  let t : ℝ := max T (max (Real.log 2) (Real.log ((N : ℝ) + 1)))
  have htT : T ≤ t := le_max_left _ _
  have ht2 : Real.log 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htN : Real.log ((N : ℝ) + 1) ≤ t :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hNpos : 0 < (N : ℝ) + 1 := by positivity
  have hNexp := Real.exp_le_exp.mpr htN
  rw [Real.exp_log hNpos] at hNexp
  have hN : (N : ℝ) < Real.exp t := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hnonneg : ∀ i, 0 ≤ logBinMass t δ i := by
    intro i
    exact primeLogInterval_nonneg _ _
  have hbound : ∀ i, logBinMass t δ i ≤ (2 + ε) * δ := by
    intro i
    exact hUpper t htT i
  have hav : ∀ i j, 0 < logBinMass t δ i → 0 < logBinMass t δ j →
      ¬ (j = i+h ∨ j = i+(h+1)) :=
    logBinMass_avoids_gaps ha0 hb0 hδ hlo hhi hN hforbid
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / δ)
  have hmδ : 2 * C < (m : ℝ) * δ := (div_lt_iff₀ hδ).1 hm
  have hlower : ((m * (2*h+1) : ℕ) : ℝ) * δ - C ≤
      ∑ i ∈ Finset.range (m * (2*h+1)), logBinMass t δ i :=
    hLower t δ ht2 hδ.le (m * (2*h+1))
  have hupper := sum_blocks_le_of_avoid h (logBinMass t δ) ((2 + ε) * δ)
    hnonneg hbound hav m
  have hcast : ((m * (2*h+1) : ℕ) : ℝ) = (m : ℝ) * (2 * (h : ℝ) + 1) := by
    push_cast
    ring
  rw [hcast] at hlower
  have hcoef' : (m : ℝ) * (h : ℝ) * ((2 + ε) * δ) =
      (m : ℝ) * (2 * (h : ℝ) + 1 / 2) * δ := by
    calc
      _ = (m : ℝ) * ((h : ℝ) * (2 + ε)) * δ := by ring
      _ = _ := by rw [hcoef]
  rw [hcoef'] at hupper
  nlinarith only [hlower, hupper, hmδ]

#print axioms exists_log_grid
#print axioms logBinMass_avoids_gaps
#print axioms exists_primes_ratio

end Erdos972.PrimeRatioDensity

namespace Erdos972.GenericSlopes

/-- The exact prime-ratio density hypothesis of `GenericSlopes` holds
unconditionally.  The endpoint `a = 1` is handled by passing to a smaller
interval strictly above one. -/
theorem primeRatioDense : PrimeRatioDense := by
  intro N a b ha hab
  let a' : ℝ := (a + b) / 2
  have ha' : 1 < a' := by dsimp [a']; linarith
  have ha'b : a' < b := by dsimp [a']; linarith
  have haa' : a < a' := by dsimp [a']; linarith
  obtain ⟨p, q, hp, hpN, hq, hrlo, hrhi⟩ :=
    Erdos972.PrimeRatioDensity.exists_primes_ratio N ha' ha'b
  exact ⟨p, q, hp, hpN, hq, haa'.trans hrlo, hrhi⟩

/-- For every cutoff, the ratios with prime denominator beyond it are dense
in the relative topology of `(1, ∞)`. -/
theorem primeRatiosRel_dense (N : ℕ) : Dense (primeRatiosRel N) :=
  primeRatioDense_iff_dense_ratios.1 primeRatioDense N

/-- A generic, but not universal, set of slopes has infinitely many prime
inputs. -/
theorem goodSlopesRel_dense_Gδ_unconditional :
    IsGδ goodSlopesRel ∧ Dense goodSlopesRel :=
  goodSlopesRel_dense_Gδ primeRatioDense

/-- The same generic conclusion holds after restricting to irrational slopes. -/
theorem irrationalGoodSlopesRel_dense_Gδ_unconditional :
    IsGδ irrationalGoodSlopesRel ∧ Dense irrationalGoodSlopesRel :=
  irrationalGoodSlopesRel_dense_Gδ primeRatioDense

/-- There are uncountably many irrational slopes above one with infinitely
many prime inputs.  This does not prove the conclusion for every such slope. -/
theorem irrationalGoodSlopes_uncountable_unconditional :
    ¬ irrationalGoodSlopes.Countable :=
  irrationalGoodSlopes_uncountable primeRatioDense

#print axioms primeRatioDense
#print axioms primeRatiosRel_dense
#print axioms goodSlopesRel_dense_Gδ_unconditional
#print axioms irrationalGoodSlopesRel_dense_Gδ_unconditional
#print axioms irrationalGoodSlopes_uncountable_unconditional

end Erdos972.GenericSlopes

assert_no_sorry Erdos972.PrimeRatioDensity.primeLogInterval_le_chain
assert_no_sorry Erdos972.PrimeRatioDensity.exists_fixed_logBins_mass_upper_bound
assert_no_sorry Erdos972.PrimeRatioDensity.no_two_consecutive_gaps_block
assert_no_sorry Erdos972.PrimeRatioDensity.sum_blocks_le_of_avoid
assert_no_sorry Erdos972.PrimeRatioDensity.exists_log_grid
assert_no_sorry Erdos972.PrimeRatioDensity.logBinMass_avoids_gaps
assert_no_sorry Erdos972.PrimeRatioDensity.exists_primes_ratio
assert_no_sorry Erdos972.GenericSlopes.primeRatioDense
assert_no_sorry Erdos972.GenericSlopes.primeRatiosRel_dense
assert_no_sorry Erdos972.GenericSlopes.goodSlopesRel_dense_Gδ_unconditional
assert_no_sorry Erdos972.GenericSlopes.irrationalGoodSlopesRel_dense_Gδ_unconditional
assert_no_sorry Erdos972.GenericSlopes.irrationalGoodSlopes_uncountable_unconditional
