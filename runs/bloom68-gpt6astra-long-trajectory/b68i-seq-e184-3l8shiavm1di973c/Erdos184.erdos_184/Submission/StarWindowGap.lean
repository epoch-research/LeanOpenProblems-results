import Submission.StarWindowHarmonic

/-!
# Variance and absolute-gap transfer through a full shadow mask

The variance is minimized over constants on the SURVIVING labels. It is not
computed with an old stationary mean. The original gap is an explicit
quadratic inequality, to be supplied by a Cheeger proof in the full pipeline.
This module proves the gap transfer, including the `25/32` current-graph factor.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordinary average over a finite set; zero on the empty set. -/
def setMean (U : Finset V) (f : V → ℝ) : ℝ := (∑ v ∈ U, f v) / (U.card : ℝ)

/-- Unnormalized variance on exactly the indicated labels. -/
def variance (U : Finset V) (f : V → ℝ) : ℝ :=
  ∑ v ∈ U, (f v - setMean U f) ^ 2

lemma card_mul_setMean (U : Finset V) (f : V → ℝ) :
    (U.card : ℝ) * setMean U f = ∑ v ∈ U, f v := by
  by_cases he : U = ∅
  · simp [he]
  · have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    unfold setMean
    field_simp

lemma variance_nonneg (U : Finset V) (f : V → ℝ) : 0 ≤ variance U f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_sub_setMean (U : Finset V) (f : V → ℝ) :
    (∑ v ∈ U, (f v - setMean U f)) = 0 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_mul_setMean, sub_self]

/-- Least-squares identity, including the empty-set case. -/
lemma variance_decomposition (U : Finset V) (f : V → ℝ) (c : ℝ) :
    (∑ v ∈ U, (f v - c) ^ 2) = variance U f + (U.card : ℝ) * (setMean U f - c) ^ 2 := by
  calc
    (∑ v ∈ U, (f v - c) ^ 2) =
        ∑ v ∈ U, ((f v - setMean U f) ^ 2 +
          2 * (setMean U f - c) * (f v - setMean U f) + (setMean U f - c) ^ 2) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, card_mul_setMean, variance]

lemma variance_le_sum_sq (U : Finset V) (f : V → ℝ) (c : ℝ) :
    variance U f ≤ ∑ v ∈ U, (f v - c) ^ 2 := by
  rw [variance_decomposition]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

/-- Compare variances by testing one constant, before minimizing the smaller one. -/
lemma variance_mono {U W : Finset V} (hUW : U ⊆ W) (f : V → ℝ) :
    variance U f ≤ variance W f := by
  exact (variance_le_sum_sq U f (setMean W f)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hUW (fun _ _ _ => sq_nonneg _))

lemma variance_congr (U : Finset V) {f g : V → ℝ} (h : ∀ v ∈ U, f v = g v) :
    variance U f = variance U g := by
  have hm : setMean U f = setMean U g := by
    unfold setMean
    rw [Finset.sum_congr rfl h]
  unfold variance
  rw [hm]
  exact Finset.sum_congr rfl fun v hv => by rw [h v hv]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Absolute Rayleigh gap, avoiding any convention for a second sorted eigenvalue. -/
def HasGap (γ : ℝ) : Prop := ∀ f : V → ℝ, γ * variance Finset.univ f ≤ energy G f

/-- The ordinary mean-zero Rayleigh inequality required by smoothed-star whitening. -/
lemma HasGap.mean_zero {γ : ℝ} (hgap : HasGap G γ) (f : V → ℝ)
    (hf : ∑ v, f v = 0) : γ * (∑ v, f v ^ 2) ≤ energy G f := by
  have hm : setMean Finset.univ f = 0 := by simp [setMean, hf]
  simpa only [variance, hm, sub_zero] using hgap f

/-- Schur energy dominates the old gap times the variance on the surviving labels. -/
theorem schurEnergy_gap (hconn : G.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (hpositive : ∀ v ∈ Z, G.degree v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hgap : HasGap G γ) (f : V → ℝ) :
    γ * variance (Finset.univ \ Z) f ≤ schurEnergy G Z f := by
  obtain ⟨z, hb, hz⟩ := exists_harmonic_extension G hconn Z hsurvive hpositive f
  rw [schurEnergy_eq_harmonic G Z f z hb hz]
  have hv : variance (Finset.univ \ Z) f = variance (Finset.univ \ Z) z :=
    variance_congr _ (fun v hv => (hb v (Finset.mem_sdiff.mp hv).2).symm)
  rw [hv]
  exact (mul_le_mul_of_nonneg_left (variance_mono (Finset.subset_univ _) z) hγ).trans (hgap z)

/-- Exact surviving-current absolute gap from the corrected S* masks and ONE committed budget. -/
theorem current_gap_25_32 (hconn : G.Connected) (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (hsurvive : ∃ v, v ∉ Z) (hpositive : ∀ v ∈ Z, G.degree v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hgap : HasGap G γ)
    (hdegree : ∀ w, maskDegree G Z w ≤ (1 / 64 : ℝ) * (G.degree w : ℝ))
    (hmask : ∀ f, smoothedMask G Z f ≤ (1 / 64 : ℝ) * energy G f)
    (hcommitted : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy G f) (f : V → ℝ) :
    ((25 / 32 : ℝ) * γ) * variance (Finset.univ \ Z) f ≤ energy (puncture (G \ J) Z) f := by
  have hs := schur_mask_current_comparison G hconn J Z hsurvive hpositive
    (by norm_num : (0 : ℝ) ≤ 1 / 64) hdegree hmask hcommitted f
  have hg := mul_le_mul_of_nonneg_left (schurEnergy_gap G hconn Z hsurvive hpositive hγ hgap f)
    (by norm_num : (0 : ℝ) ≤ 25 / 32)
  norm_num at hs
  nlinarith [hg]

/-- The looser half-gap requested by the physical local consumer. -/
theorem current_gap_half (hconn : G.Connected) (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (hsurvive : ∃ v, v ∉ Z) (hpositive : ∀ v ∈ Z, G.degree v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hgap : HasGap G γ)
    (hdegree : ∀ w, maskDegree G Z w ≤ (1 / 64 : ℝ) * (G.degree w : ℝ))
    (hmask : ∀ f, smoothedMask G Z f ≤ (1 / 64 : ℝ) * energy G f)
    (hcommitted : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy G f) (f : V → ℝ) :
    (γ / 2) * variance (Finset.univ \ Z) f ≤ energy (puncture (G \ J) Z) f := by
  have h := current_gap_25_32 G hconn J Z hsurvive hpositive hγ hgap hdegree hmask hcommitted f
  have hv : 0 ≤ γ * variance (Finset.univ \ Z) f := mul_nonneg hγ (variance_nonneg _ _)
  nlinarith

end StarWindow
