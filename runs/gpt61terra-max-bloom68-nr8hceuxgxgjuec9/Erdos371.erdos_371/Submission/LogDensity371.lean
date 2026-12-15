import Submission.Elementary371

/-!
# Ordinary and logarithmic density for Erdős 371

This module is independent of `Submission.Spec`.  It proves, without using
`Set.HasDensity.hasLogDensity` (a `proof_wanted` declaration in the imported
library), that natural density implies logarithmic density.  Applying this to
the actual prime-factor comparison shows that the conjecture is equivalent to
existence of an ordinary density *assuming* the independent logarithmic
one-half-density statement.  The logarithmic statement is not proved here.
-/

open Filter Finset Asymptotics
open scoped BigOperators Topology

noncomputable section

namespace Erdos371LogDensity

/-- Partial sums of a real sequence. -/
def partialSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

@[simp] lemma partialSum_zero (f : ℕ → ℝ) : partialSum f 0 = 0 := by
  simp [partialSum]

lemma partialSum_succ (f : ℕ → ℝ) (n : ℕ) :
    partialSum f (n + 1) = partialSum f n + f n := by
  unfold partialSum
  exact Finset.sum_range_succ f n

/-- Discrete summation by parts with harmonic weights, including the initial
zero case (real division by zero in Lean is zero). -/
lemma harmonic_summation_by_parts (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i / ((i + 1 : ℕ) : ℝ)) =
      partialSum f n / (n : ℝ) +
        ∑ i ∈ Finset.range n, (partialSum f i / (i : ℝ)) / ((i + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp [partialSum]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, partialSum_succ]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp; ring

/-- The harmonic number is asymptotic to `log n`. -/
lemma harmonic_div_log_tendsto :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hsmall : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) / Real.log n)
      atTop (𝓝 0) := hdiff.div_atTop hlog
  have ht : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) / Real.log n + 1)
      atTop (𝓝 (1 : ℝ)) := by simpa using hsmall.add_const 1
  apply ht.congr'
  filter_upwards [hlog.eventually_ne_atTop 0] with n hn
  field_simp; ring

/-- Weighted harmonic means preserve ordinary limits. -/
lemma harmonic_weighted_mean (u : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, u i / ((i + 1 : ℕ) : ℝ)) / Real.log n)
      atTop (𝓝 L) := by
  let w : ℕ → ℝ := fun i => (((i + 1 : ℕ) : ℝ))⁻¹
  let H : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, w i
  have hwpos (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hH (n : ℕ) : H n = (harmonic n : ℝ) := by
    simp [H, w, harmonic]
  have hHdiv : Tendsto H atTop atTop := by
    simpa [H, w, one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hHlog : Tendsto (fun n : ℕ => H n / Real.log n) atTop (𝓝 1) := by
    simpa [hH] using harmonic_div_log_tendsto
  have hu0 : Tendsto (fun i : ℕ => u i - L) atTop (𝓝 0) := by
    simpa using hu.sub_const L
  have hlittle : (fun i : ℕ => (u i - L) * w i) =o[atTop] w := by
    apply isLittleO_of_tendsto
    · intro i hi; simp [hi]
    · have heq : (fun i : ℕ => ((u i - L) * w i) / w i) =
          (fun i : ℕ => u i - L) := by
        funext i
        exact mul_div_cancel_right₀ _ (ne_of_gt (hwpos i))
      rw [heq]
      exact hu0
  have hsumlittle := hlittle.sum_range (fun i => (hwpos i).le) hHdiv
  have hsumquot : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, (u i - L) * w i) / H n) atTop (𝓝 0) := by
    simpa [H] using hsumlittle.tendsto_div_nhds_zero
  have herrlog : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, (u i - L) * w i) / Real.log n) atTop (𝓝 0) := by
    have ht := hsumquot.mul hHlog
    simp only [zero_mul] at ht
    apply ht.congr'
    filter_upwards [hHdiv.eventually_ne_atTop 0] with n hn
    field_simp
  have hmain := herrlog.add (hHlog.const_mul L)
  simp only [zero_add, mul_one] at hmain
  apply hmain.congr'
  filter_upwards [] with n
  have heq : (∑ i ∈ Finset.range n, (u i - L) * w i) + L * H n =
      ∑ i ∈ Finset.range n, u i * w i := by
    simp only [H, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [← mul_div_assoc, ← add_div, heq]
  simp [w, div_eq_mul_inv]

/-- An ordinary mean implies the corresponding harmonic logarithmic mean. -/
theorem arithmetic_mean_implies_log_mean (f : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n : ℕ => partialSum f n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, f i / ((i + 1 : ℕ) : ℝ)) / Real.log n)
      atTop (𝓝 L) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hboundary : Tendsto (fun n : ℕ => (partialSum f n / (n : ℝ)) / Real.log n)
      atTop (𝓝 0) := h.div_atTop hlog
  have hmain := harmonic_weighted_mean (fun i : ℕ => partialSum f i / (i : ℝ)) L h
  have hsum := hboundary.add hmain
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with n
  rw [harmonic_summation_by_parts f n, add_div]

/-- The real indicator of a set of natural numbers. -/
def membershipIndicator (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ S then 1 else 0

/-- Indicator partial sums are exactly the finite natural-density counts. -/
lemma partialSum_indicator (S : Set ℕ) (n : ℕ) :
    partialSum (membershipIndicator S) n = ((S ∩ Set.Iio n).ncard : ℝ) := by
  classical
  have hs : (((Finset.range n).filter fun i => i ∈ S) : Set ℕ) = S ∩ Set.Iio n := by
    ext i
    simp [and_comm]
  rw [← hs, Set.ncard_coe_finset, Finset.card_filter]
  simp [partialSum, membershipIndicator]

/-- The ordinary mean of the indicator shifted away from zero is the natural density. -/
lemma shifted_indicator_mean {S : Set ℕ} {d : ℝ} (h : S.HasDensity d) :
    Tendsto (fun n : ℕ => partialSum (fun i => membershipIndicator S (i + 1)) n / (n : ℝ))
      atTop (𝓝 d) := by
  have hD : Tendsto (fun n : ℕ => partialSum (membershipIndicator S) n / (n : ℝ))
      atTop (𝓝 d) := by
    unfold Set.HasDensity Set.partialDensity at h
    simpa only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, partialSum_indicator] using h
  have hDshift := hD.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0)).const_add 1
    apply ht.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  have hzero : Tendsto (fun n : ℕ => membershipIndicator S 0 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hmain := (hDshift.mul hratio).sub hzero
  simp only [mul_one, sub_zero] at hmain
  apply hmain.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hs : partialSum (membershipIndicator S) (n + 1) =
      partialSum (fun i => membershipIndicator S (i + 1)) n + membershipIndicator S 0 := by
    unfold partialSum
    exact Finset.sum_range_succ' (membershipIndicator S) n
  simp only [Function.comp_apply]
  rw [hs]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp; ring

open scoped Classical in
/-- The harmonic sum of the shifted indicator is the exact finite logarithmic-density numerator. -/
lemma shifted_indicator_harmonic (S : Set ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, membershipIndicator S (i + 1) / ((i + 1 : ℕ) : ℝ)) =
      ∑ k ≤ n with k ∈ S, ((k : ℝ)⁻¹) := by
  classical
  rw [← Nat.range_succ_eq_Iic, Finset.sum_filter, Finset.sum_range_succ']
  simp only [Nat.cast_zero, inv_zero, ite_self, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [membershipIndicator, div_eq_mul_inv]

/-- Ordinary natural density implies logarithmic density, proved independently
of the library's `proof_wanted` declaration. -/
theorem hasLogDensity_of_hasDensity {S : Set ℕ} {d : ℝ} (h : S.HasDensity d) :
    S.HasLogDensity d := by
  classical
  have ht := arithmetic_mean_implies_log_mean (fun i => membershipIndicator S (i + 1)) d
    (shifted_indicator_mean h)
  unfold Set.HasLogDensity
  simpa only [shifted_indicator_harmonic, ← Finset.sum_div] using ht

/-- If both densities exist, their values agree. -/
theorem densities_unique {S : Set ℕ} {a b : ℝ}
    (ha : S.HasDensity a) (hb : S.HasLogDensity b) : a = b :=
  tendsto_nhds_unique (hasLogDensity_of_hasDensity ha) hb

/-- Assuming the independent logarithmic one-half result, any ordinary
natural density of the actual rise set must be one half. -/
theorem erdos371_density_value_if_exists {d : ℝ}
    (hlog : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasLogDensity (1 / 2))
    (hd : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity d) :
    d = 1 / 2 := densities_unique hd hlog

/-- Under the independent logarithmic one-half result, the exact target is
therefore equivalent to existence of *some* ordinary natural density.
The hypothesis itself is not proved here. -/
theorem erdos371_target_iff_density_exists
    (hlog : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasLogDensity (1 / 2)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      ∃ d : ℝ, {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity d := by
  constructor
  · exact fun h => ⟨1 / 2, h⟩
  · rintro ⟨d, hd⟩
    have heq : d = 1 / 2 := erdos371_density_value_if_exists hlog hd
    simpa [heq] using hd

/-- Under the same independent logarithmic hypothesis, a disproof of the
one-half statement is exactly a proof that ordinary density does not exist. -/
theorem erdos371_disproof_iff_no_density
    (hlog : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasLogDensity (1 / 2)) :
    ¬ {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      ¬ ∃ d : ℝ, {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity d :=
  not_congr (erdos371_target_iff_density_exists hlog)

end Erdos371LogDensity

#print axioms Erdos371LogDensity.harmonic_summation_by_parts
#print axioms Erdos371LogDensity.arithmetic_mean_implies_log_mean
#print axioms Erdos371LogDensity.hasLogDensity_of_hasDensity
#print axioms Erdos371LogDensity.erdos371_target_iff_density_exists
#print axioms Erdos371LogDensity.erdos371_disproof_iff_no_density
