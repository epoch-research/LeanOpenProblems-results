import Submission.Proof.EdgeDiscrete
import Submission.Proof.EdgePrime

/-! # Partial summation for the primary edge weight

Harmonic prime mass in the child coordinate has density `1/(t+1)`.
Testing it against `1 + 1/t` gives the primary density `1/t`.  We use
strict prefixes `[u,t)`, just as in the real-cut estimate from `EdgePrime`.
An atom at `u` is included in the band; one at `v` is not.
-/

namespace Erdos970.Research.Brun.Edge.CubeBand
open Finset MeasureTheory Real
noncomputable section

private theorem invSq_continuousOn {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc u v) := by
  intro t ht
  have ht₀ := hu.trans_le ht.1
  fun_prop (disch := positivity)

private theorem integral_invSq {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ t in u..v, (t ^ 2)⁻¹) = u⁻¹ - v⁻¹ := by
  have hd : ∀ t ∈ Set.uIcc u v, HasDerivAt (fun z : ℝ => -z⁻¹) ((t ^ 2)⁻¹) t := by
    rw [Set.uIcc_of_le huv]
    intro t ht
    simpa only [neg_neg] using (hasDerivAt_inv (hu.trans_le ht.1).ne').fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((invSq_continuousOn hu).intervalIntegrable_of_Icc huv)]
  ring

/-- Finite Abel summation. An atom at `x` contributes its mass to exactly
those prefixes with `x < t`, so its integral starts at `x`. -/
private theorem integral_prefix {ι : Type*} (S : Finset ι) (x m : ι → ℝ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hx : ∀ i ∈ S, x i ∈ Set.Ico u v) :
    let F := fun t : ℝ => (t ^ 2)⁻¹ * ∑ i ∈ S with x i < t, m i
    IntervalIntegrable F volume u v ∧
      (∫ t in u..v, F t) = ∑ i ∈ S, ((x i)⁻¹ - v⁻¹) * m i := by
  classical
  let f := fun i => (Set.Ioi (x i)).indicator (fun t : ℝ => (t ^ 2)⁻¹ * m i)
  have heq (t : ℝ) : (t ^ 2)⁻¹ * (∑ i ∈ S with x i < t, m i) = ∑ i ∈ S, f i t := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i < t <;> simp [f, h]
  have hi (i) (_ : i ∈ S) : IntervalIntegrable (f i) volume u v := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    exact ((invSq_continuousOn hu).mul_const (m i)).integrableOn_Icc.indicator measurableSet_Ioi
  dsimp only
  simp_rw [heq]
  constructor
  · simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S hi
  · rw [intervalIntegral.integral_finsetSum hi]
    refine sum_congr rfl fun i h => ?_
    obtain ⟨hui, hiv⟩ := hx i h
    calc ∫ t in u..v, f i t = ∫ t in x i..v, (t ^ 2)⁻¹ * m i := by
           dsimp only [f]
           rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hiv.le,
             MeasureTheory.integral_indicator measurableSet_Ioi,
             Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, Set.Ioc_inter_Ioi,
             max_eq_right hui]
         _ = _ := by rw [intervalIntegral.integral_mul_const, integral_invSq (hu.trans_le hui) hiv.le]

/-- The same integration by parts for the continuous prefix. Its differentiated
mass is `(1 + 1/t)/(t+1) = 1/t`, with primitive `log t`. -/
private theorem integral_logPrefix {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    let D := fun t : ℝ => log (t+1) - log (u+1)
    let F := fun t : ℝ => (t ^ 2)⁻¹ * D t
    IntervalIntegrable F volume u v ∧
      (∫ t in u..v, F t) = log (v/u) - (1 + v⁻¹) * D v := by
  dsimp only
  have hi : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * (log (t+1) - log (u+1))) volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    intro t ht
    have ht₀ := hu.trans_le ht.1
    fun_prop (disch := positivity)
  refine ⟨hi, ?_⟩
  have hd : ∀ t ∈ Set.uIcc u v, HasDerivAt
      (fun z : ℝ => log z - (1 + z⁻¹) * (log (z+1) - log (u+1)))
      ((t ^ 2)⁻¹ * (log (t+1) - log (u+1))) t := by
    rw [Set.uIcc_of_le huv]
    intro t ht
    have ht₀ := hu.trans_le ht.1
    have ht₁ : 0 < t+1 := by positivity
    have hdD := (((hasDerivAt_id t).add_const 1).log ht₁.ne').sub_const (log (u+1))
    convert! (hasDerivAt_log ht₀.ne').fun_sub (((hasDerivAt_inv ht₀.ne').const_add 1).fun_mul hdD) using 1
    dsimp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    log_div (hu.trans_le huv).ne' hu.ne']
  ring

/-- A uniform two-sided error `E` for harmonic prefixes becomes an error of
at most `(1+1/u)*E` for the primary test. No cost per atom or per mesh cell. -/
theorem primary_bound_of_prefix {ι : Type*} (S : Finset ι) (x m : ι → ℝ) {u v E : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hx : ∀ i ∈ S, x i ∈ Set.Ico u v)
    (hprefix : ∀ t ∈ Set.Icc u v,
      |(∑ i ∈ S with x i < t, m i) - log ((t+1)/(u+1))| ≤ E) :
    |(∑ i ∈ S, (1 + (x i)⁻¹) * m i) - log (v/u)| ≤ (1 + u⁻¹) * E := by
  let P := fun t : ℝ => ∑ i ∈ S with x i < t, m i
  let D := fun t : ℝ => log (t+1) - log (u+1)
  have herr (t : ℝ) (ht : t ∈ Set.Icc u v) : |P t - D t| ≤ E := by
    have ht₀ := hu.trans_le ht.1
    simpa only [P, D, log_div (by positivity : t+1 ≠ 0) (by positivity : u+1 ≠ 0)] using hprefix t ht
  have hp : P v = ∑ i ∈ S, m i := by
    have hf : S.filter (fun i => x i < v) = S := filter_eq_self.mpr fun i hi => (hx i hi).2
    simp only [P, hf]
  obtain ⟨hi, hI⟩ := integral_prefix S x m hu huv hx
  obtain ⟨hj, hJ⟩ := integral_logPrefix hu huv
  let R := fun t : ℝ => (t ^ 2)⁻¹ * P t - (t ^ 2)⁻¹ * D t
  have hr : |∫ t in u..v, R t| ≤ (u⁻¹ - v⁻¹) * E := calc
    _ ≤ ∫ t in u..v, |R t| := intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ ∫ t in u..v, (t ^ 2)⁻¹ * E := by
      apply intervalIntegral.integral_mono_on huv (hi.sub hj).abs
        (((invSq_continuousOn hu).intervalIntegrable_of_Icc huv).mul_const E)
      intro t ht
      have hk := inv_nonneg.mpr (sq_nonneg t)
      dsimp only [R]
      rw [← mul_sub, abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (herr t ht) hk
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_invSq hu huv]
  have hid : (∑ i ∈ S, (1 + (x i)⁻¹) * m i) - log (v/u) =
      (1 + v⁻¹) * (P v - D v) + ∫ t in u..v, R t := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub hi hj, hI, hJ, hp]
    simp only [D, add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    ring
  have hg : 0 ≤ 1 + v⁻¹ := by have := hu.trans_le huv; positivity
  calc
    _ ≤ |(1 + v⁻¹) * (P v - D v)| + |∫ t in u..v, R t| := hid ▸ abs_add_le _ _
    _ ≤ (1 + v⁻¹) * E + (u⁻¹ - v⁻¹) * E := by
      rw [abs_mul, abs_of_nonneg hg]
      exact add_le_add (mul_le_mul_of_nonneg_left (herr v ⟨huv, le_rfl⟩) hg) hr
    _ = _ := by ring

/-- Exact half-open band in the child coordinate. -/
theorem mem_interval {T u v : ℝ} {p : ℕ} (hT : 1 < T) (hu : 1 ≤ u) (huv : u ≤ v) :
    p ∈ edgeChildren T (v+1) (u+1) ↔ p.Prime ∧ u ≤ childParam T p ∧ childParam T p < v := by
  simpa only [add_sub_cancel_right] using mem_edgeChildren_param_iff (p := p) hT
    (by linarith : 2 ≤ u+1) (add_le_add_left huv 1)

/-- Actual prime harmonic masses with primary test `1 + 1/childParam`. The
only prime estimate in the transfer is `prime_reciprocal_rpow_interval_bound`.
The result holds beyond `v ≤ 2` if the indicated bottom prime cut is ≥ 2. -/
theorem primary_weight_interval_bound {T u v : ℝ} (hT : 1 < T) (hu : 1 ≤ u) (huv : u ≤ v)
    (hcut : 2 ≤ T ^ (1 / (v+1))) :
    |(∑ p ∈ edgeChildren T (v+1) (u+1), (1 + 1 / childParam T p) / (p : ℝ)) - log (v/u)| ≤
      (1 + 1/u) * (primeReciprocalConst * (v+1) / log T) := by
  have hu₀ := zero_lt_one.trans_le hu
  simp only [div_eq_mul_inv, one_mul]
  -- Use the original real cuts for *every* prefix, including the full interval.
  apply primary_bound_of_prefix _ (childParam T) (fun p : ℕ => (p : ℝ)⁻¹) hu₀ huv
    (fun p hp => ((mem_interval hT hu huv).mp hp).2)
  intro t ht
  have hf : (edgeChildren T (v+1) (u+1)).filter (fun p => childParam T p < t) =
      edgeChildren T (t+1) (u+1) := by
    ext p
    rw [mem_filter, mem_interval hT hu huv, mem_interval hT hu ht.1]
    exact ⟨fun ⟨⟨h, hl, _⟩, hr⟩ => ⟨h, hl, hr⟩, fun ⟨h, hl, hr⟩ => ⟨⟨h, hl, hr.trans_le ht.2⟩, hr⟩⟩
  have ht₁ : 0 < t+1 := by linarith only [ht.1, hu]
  have htcut := hcut.trans (rpow_le_rpow_of_exponent_le hT.le
    (one_div_le_one_div_of_le ht₁ (add_le_add_left ht.2 1)))
  rw [hf]
  refine (prime_reciprocal_rpow_interval_bound hT (by linarith only [hu]) ht.1 htcut).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left ht.2 1)
    primeReciprocalConst_pos.le) (log_pos hT).le

end
end Erdos970.Research.Brun.Edge.CubeBand
