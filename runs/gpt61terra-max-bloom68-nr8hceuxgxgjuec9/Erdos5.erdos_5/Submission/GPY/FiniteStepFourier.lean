import Submission.GPY.CharacterLargeSieve
import Mathlib.Analysis.Fourier.ZMod

/-!
# Finite Fourier expansion of a cutoff

An initial interval in a finite cyclic group has a Fourier expansion whose
coefficients are short geometric exponential sums.  This exact finite
identity is the discrete-harmonic-analysis input for a maximal bilinear large
sieve; no distribution theorem is used.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.FiniteStepFourier

open GPY.ExponentialKernel GPY.CharacterLargeSieve

/-- Indicator of the first `k` canonical residues modulo `P`. -/
noncomputable def step {P : ℕ} (k : ℕ) (x : ZMod P) : ℂ := by
  classical
  exact if x.val < k then 1 else 0

/-- Normalized positive-frequency coefficients of the initial interval. -/
noncomputable def stepCoeff {P : ℕ} [NeZero P] (k : ℕ) (r : ZMod P) : ℂ :=
  (ZMod.dft (E := ℂ)).symm (step k) r

/-- Exact discrete Fourier expansion of the cutoff. -/
theorem step_eq_fourier {P : ℕ} [NeZero P] (k : ℕ) (x : ZMod P) :
    step k x = ∑ r : ZMod P, ZMod.stdAddChar (-(r * x)) * stepCoeff k r := by
  have h := congrFun ((ZMod.dft (E := ℂ)).apply_symm_apply (step k)) x
  simpa only [ZMod.dft_apply, smul_eq_mul, stepCoeff] using h.symm

/-- The coefficients are precisely geometric exponential sums divided by
`P`, provided the cutoff is at most one period. -/
theorem stepCoeff_eq_exponentialSum {P : ℕ} [NeZero P] (k : ℕ) (hk : k ≤ P)
    (r : ZMod P) :
    stepCoeff k r = (P : ℂ)⁻¹ * exponentialSum k ((r.val : ℝ) / P) := by
  classical
  unfold stepCoeff
  rw [ZMod.invDFT_apply, smul_eq_mul, sum_zmod_eq_range]
  congr 1
  have hrestrict : (∑ j ∈ Finset.range P,
      ZMod.stdAddChar ((j : ZMod P) * r) • step k (j : ZMod P)) =
      ∑ j ∈ Finset.range k, ZMod.stdAddChar ((j : ZMod P) * r) := by
    calc
      _ = ∑ j ∈ Finset.range k,
          ZMod.stdAddChar ((j : ZMod P) * r) • step k (j : ZMod P) := by
        symm
        apply Finset.sum_subset (Finset.range_mono hk)
        intro j hj hjk
        have hjP : j < P := Finset.mem_range.mp hj
        have hjk' : ¬ j < k := fun h => hjk (Finset.mem_range.mpr h)
        simp [step, ZMod.val_natCast, Nat.mod_eq_of_lt hjP, hjk']
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hjP : j < P := lt_of_lt_of_le hjk hk
        simp [step, ZMod.val_natCast, Nat.mod_eq_of_lt hjP, hjk]
  rw [hrestrict]
  unfold exponentialSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm, stdAddChar_mul_eq_phase]

/-- The zero-frequency coefficient has norm at most one. -/
theorem norm_stepCoeff_zero_le_one {P : ℕ} [NeZero P] (k : ℕ) (hk : k ≤ P) :
    ‖stepCoeff k (0 : ZMod P)‖ ≤ 1 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne P))
  have hkR : (k : ℝ) ≤ P := by exact_mod_cast hk
  have h := norm_exponentialSum_le k ((0 : ZMod P).val / (P : ℝ))
  rw [stepCoeff_eq_exponentialSum k hk, norm_mul, norm_inv, norm_natCast]
  calc
    _ ≤ (P : ℝ)⁻¹ * k := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hP.le)
    _ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hkR (inv_nonneg.mpr hP.le)
      simpa [inv_mul_cancel₀ (ne_of_gt hP)] using this


/-- A coefficient majorant independent of the cutoff length.  The two
reciprocals measure the distance to either end of the cyclic frequency box. -/
noncomputable def stepCoeffWeight {P : ℕ} (r : ZMod P) : ℝ := by
  classical
  exact (if r = 0 then 1 else 0) + ((r.val : ℝ)⁻¹ + (((-r).val : ℝ)⁻¹))

theorem stepCoeffWeight_nonneg {P : ℕ} (r : ZMod P) : 0 ≤ stepCoeffWeight r := by
  classical
  unfold stepCoeffWeight
  split_ifs <;> positivity

/-- Uniform Fourier coefficient bound, independent of the location of the
cutoff. -/
theorem norm_stepCoeff_le_weight {P : ℕ} [NeZero P] (k : ℕ) (hk : k ≤ P)
    (r : ZMod P) : ‖stepCoeff k r‖ ≤ stepCoeffWeight r := by
  classical
  by_cases hr : r = 0
  · subst r
    simpa [stepCoeffWeight] using norm_stepCoeff_zero_le_one k hk
  · have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne P))
    have hrnat : 0 < r.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).2 hr)
    have hrlt : r.val < P := ZMod.val_lt r
    have hrR : (0 : ℝ) < r.val := by exact_mod_cast hrnat
    have hrPR : (r.val : ℝ) < P := by exact_mod_cast hrlt
    have hsubpos : 0 < (P : ℝ) - r.val := by linarith
    have hnegval : (((-r).val : ℕ) : ℝ) = (P : ℝ) - r.val := by
      rw [ZMod.neg_val, if_neg hr, Nat.cast_sub (Nat.le_of_lt hrlt)]
    let t : ℝ := (r.val : ℝ) / P
    have ht0 : 0 < t := div_pos hrR hP
    have ht1 : t < 1 := (div_lt_one hP).2 hrPR
    have habs : |t| ≤ 1 := by rw [abs_of_pos ht0]; linarith
    have hdist : 0 < circleDistance t := by
      unfold circleDistance
      rw [abs_of_pos ht0]
      exact lt_min ht0 (by linarith)
    have hker := norm_exponentialSum_le_inv_distance k habs hdist
    have hbound : ‖stepCoeff k r‖ ≤ (P : ℝ)⁻¹ * (1 / (2 * circleDistance t)) := by
      rw [stepCoeff_eq_exponentialSum k hk, norm_mul, norm_inv, norm_natCast]
      exact mul_le_mul_of_nonneg_left hker (inv_nonneg.mpr hP.le)
    have hweight : stepCoeffWeight r = (r.val : ℝ)⁻¹ + (((-r).val : ℝ)⁻¹) := by
      simp [stepCoeffWeight, hr]
    rw [hweight, hnegval]
    by_cases ht : t ≤ 1 / 2
    · have hcd : circleDistance t = t := by
        unfold circleDistance
        rw [abs_of_pos ht0, min_eq_left (by linarith)]
      rw [hcd] at hbound
      have hcalc : (P : ℝ)⁻¹ * (1 / (2 * t)) = 1 / (2 * (r.val : ℝ)) := by
        dsimp [t]
        field_simp
      have h1 : 1 / (2 * (r.val : ℝ)) ≤ (r.val : ℝ)⁻¹ := by
        rw [← one_div]
        exact one_div_le_one_div_of_le hrR (by linarith)
      have h2 : 0 ≤ ((P : ℝ) - r.val)⁻¹ := inv_nonneg.mpr hsubpos.le
      rw [hcalc] at hbound
      linarith
    · have hcd : circleDistance t = 1 - t := by
        unfold circleDistance
        rw [abs_of_pos ht0, min_eq_right (by linarith)]
      rw [hcd] at hbound
      have hcalc : (P : ℝ)⁻¹ * (1 / (2 * (1 - t))) =
          1 / (2 * ((P : ℝ) - r.val)) := by
        dsimp [t]
        field_simp
      have h1 : 1 / (2 * ((P : ℝ) - r.val)) ≤ ((P : ℝ) - r.val)⁻¹ := by
        rw [← one_div]
        exact one_div_le_one_div_of_le hsubpos (by linarith)
      have h2 : 0 ≤ (r.val : ℝ)⁻¹ := inv_nonneg.mpr hrR.le
      rw [hcalc] at hbound
      linarith


/-- Geometric cancellation at nonzero cyclic frequencies, normalized by the
period.  Unlike the step-coefficient estimate, the sum length is arbitrary. -/
theorem normalized_exponentialSum_le_weight {P : ℕ} [NeZero P] (N : ℕ)
    (r : ZMod P) (hr : r ≠ 0) :
    (P : ℝ)⁻¹ * ‖exponentialSum N ((r.val : ℝ) / P)‖ ≤ stepCoeffWeight r := by
  classical
  have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne P))
  have hrnat : 0 < r.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).2 hr)
  have hrlt : r.val < P := ZMod.val_lt r
  have hrR : (0 : ℝ) < r.val := by exact_mod_cast hrnat
  have hrPR : (r.val : ℝ) < P := by exact_mod_cast hrlt
  have hsubpos : 0 < (P : ℝ) - r.val := by linarith
  have hnegval : (((-r).val : ℕ) : ℝ) = (P : ℝ) - r.val := by
    rw [ZMod.neg_val, if_neg hr, Nat.cast_sub (Nat.le_of_lt hrlt)]
  let t : ℝ := (r.val : ℝ) / P
  have ht0 : 0 < t := div_pos hrR hP
  have ht1 : t < 1 := (div_lt_one hP).2 hrPR
  have habs : |t| ≤ 1 := by rw [abs_of_pos ht0]; linarith
  have hdist : 0 < circleDistance t := by
    unfold circleDistance
    rw [abs_of_pos ht0]
    exact lt_min ht0 (by linarith)
  have hker := norm_exponentialSum_le_inv_distance N habs hdist
  have hbound : (P : ℝ)⁻¹ * ‖exponentialSum N t‖ ≤
      (P : ℝ)⁻¹ * (1 / (2 * circleDistance t)) :=
    mul_le_mul_of_nonneg_left hker (inv_nonneg.mpr hP.le)
  have hweight : stepCoeffWeight r = (r.val : ℝ)⁻¹ + (((-r).val : ℝ)⁻¹) := by
    simp [stepCoeffWeight, hr]
  rw [hweight, hnegval]
  by_cases ht : t ≤ 1 / 2
  · have hcd : circleDistance t = t := by
      unfold circleDistance
      rw [abs_of_pos ht0, min_eq_left (by linarith)]
    rw [hcd] at hbound
    have hcalc : (P : ℝ)⁻¹ * (1 / (2 * t)) = 1 / (2 * (r.val : ℝ)) := by
      dsimp [t]
      field_simp
    have h1 : 1 / (2 * (r.val : ℝ)) ≤ (r.val : ℝ)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hrR (by linarith)
    have h2 : 0 ≤ ((P : ℝ) - r.val)⁻¹ := inv_nonneg.mpr hsubpos.le
    rw [hcalc] at hbound
    exact hbound.trans (by linarith)
  · have hcd : circleDistance t = 1 - t := by
      unfold circleDistance
      rw [abs_of_pos ht0, min_eq_right (by linarith)]
    rw [hcd] at hbound
    have hcalc : (P : ℝ)⁻¹ * (1 / (2 * (1 - t))) =
        1 / (2 * ((P : ℝ) - r.val)) := by
      dsimp [t]
      field_simp
    have h1 : 1 / (2 * ((P : ℝ) - r.val)) ≤ ((P : ℝ) - r.val)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hsubpos (by linarith)
    have h2 : 0 ≤ (r.val : ℝ)⁻¹ := inv_nonneg.mpr hrR.le
    rw [hcalc] at hbound
    exact hbound.trans (by linarith)

#print axioms normalized_exponentialSum_le_weight

/-- The reciprocals of the canonical residues sum to at most the harmonic
number. -/
theorem sum_inv_zmod_val_le_harmonic {P : ℕ} [NeZero P] :
    (∑ r : ZMod P, (r.val : ℝ)⁻¹) ≤ (harmonic P : ℝ) := by
  classical
  rw [sum_zmod_eq_range]
  have heq : (∑ b ∈ Finset.range P, (((b : ZMod P).val : ℝ)⁻¹)) =
      ∑ b ∈ Finset.range P, ((b : ℝ)⁻¹) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
  rw [heq]
  have hsub : Finset.range P ⊆ insert 0 (Finset.Icc 1 P) := by
    intro n hn
    have hnP := Finset.mem_range.mp hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  calc
    _ ≤ ∑ n ∈ insert 0 (Finset.Icc 1 P), (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn hnot
      positivity
    _ = (harmonic P : ℝ) := by
      rw [Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 P)]
      simp [harmonic_eq_sum_Icc]

/-- The coefficient majorants have a logarithmic total mass, uniformly in
all cutoff lengths. -/
theorem sum_stepCoeffWeight_le {P : ℕ} [NeZero P] :
    (∑ r : ZMod P, stepCoeffWeight r) ≤ 1 + 2 * (1 + Real.log (P : ℝ)) := by
  classical
  have hneg : (∑ r : ZMod P, (((-r).val : ℝ)⁻¹)) =
      ∑ r : ZMod P, ((r.val : ℝ)⁻¹) := by
    exact Equiv.sum_comp (Equiv.neg (ZMod P)) (fun r => ((r.val : ℝ)⁻¹))
  have hone : (∑ r : ZMod P, if r = 0 then (1 : ℝ) else 0) = 1 := by
    simp
  unfold stepCoeffWeight
  simp only [Finset.sum_add_distrib, hone, hneg]
  have hh := sum_inv_zmod_val_le_harmonic (P := P)
  have hl := harmonic_le_one_add_log P
  linarith

#print axioms norm_stepCoeff_le_weight
#print axioms sum_inv_zmod_val_le_harmonic
#print axioms sum_stepCoeffWeight_le
#print axioms step_eq_fourier
#print axioms stepCoeff_eq_exponentialSum
#print axioms norm_stepCoeff_zero_le_one

end GPY.FiniteStepFourier
