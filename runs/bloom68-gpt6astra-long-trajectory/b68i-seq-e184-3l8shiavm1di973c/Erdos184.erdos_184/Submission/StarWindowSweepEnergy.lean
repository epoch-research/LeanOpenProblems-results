import Submission.StarWindowHostPathDegree
import Submission.StarWindowGraphMatrix
import Submission.StarWindowSweepStopping

/-!
# Whole physical color risk in the unchanged reference gauge

Maximum degree two is proved for actual path systems. The elementary energy
bound gives L_connector <= 4I; absolute-gap comparison then gives the exact
whitened risk 4/gap. This is not an assumed graph-to-matrix adapter.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph Matrix StarWindow StarWindowMatrix StarWindowGraphMatrix
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {V I : Type*} [Fintype V] [DecidableEq V]
variable (J : SimpleGraph V) [DecidableRel J.Adj]

lemma directed_constant_sum (f : V → ℝ) :
    (∑ v, ∑ w, if J.Adj v w then f v ^ 2 else 0) = ∑ v, (J.degree v : ℝ) * f v ^ 2 := by
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  rw [← J.neighborFinset_eq_filter (v := v)]
  simp

lemma directed_reverse_sum (f : V → ℝ) :
    (∑ v, ∑ w, if J.Adj v w then f w ^ 2 else 0) = ∑ v, (J.degree v : ℝ) * f v ^ 2 := by
  rw [Finset.sum_comm]
  simpa only [J.adj_comm] using directed_constant_sum J f

/-- Elementary quadratic bound on the ACTUAL connector graph, including isolates. -/
theorem energy_le_twice_degree (f : V → ℝ) :
    energy J f ≤ 2 * ∑ v, (J.degree v : ℝ) * f v ^ 2 := by
  have hsum : (∑ v, ∑ w, edgeEnergy J f v w) ≤
      (∑ v, ∑ w, (2 * (if J.Adj v w then f v ^ 2 else 0) +
        2 * (if J.Adj v w then f w ^ 2 else 0))) := by
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro w _
    by_cases hvw : J.Adj v w
    · simp only [edgeEnergy, if_pos hvw]
      nlinarith [sq_nonneg (f v + f w)]
    · simp only [edgeEnergy, if_neg hvw, mul_zero, add_zero, le_refl]
  have hr : (∑ v, ∑ w, (2 * (if J.Adj v w then f v ^ 2 else 0) +
      2 * (if J.Adj v w then f w ^ 2 else 0))) = 4 * ∑ v, (J.degree v : ℝ) * f v ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, directed_constant_sum J f,
      directed_reverse_sum J f]
    ring
  rw [hr] at hsum
  change (∑ v, ∑ w, edgeEnergy J f v w) / 2 ≤ _
  linarith

/-- The whole-color energy bound. No ambient maximum-degree premise is used. -/
theorem degree_two_energy (hd : ∀ v, J.degree v ≤ 2) (f : V → ℝ) :
    energy J f ≤ 4 * ∑ v, f v ^ 2 := by
  calc
    energy J f ≤ 2 * ∑ v, (J.degree v : ℝ) * f v ^ 2 := energy_le_twice_degree J f
    _ ≤ 2 * ∑ v, 2 * f v ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Constants have zero energy, so the sharper comparison uses unweighted
variance on the unchanged reference labels. -/
theorem degree_two_variance (hd : ∀ v, J.degree v ≤ 2) (f : V → ℝ) :
    energy J f ≤ 4 * variance Finset.univ f := by
  have h := degree_two_energy J hd (fun v => f v - setMean Finset.univ f)
  rw [energy_sub_const] at h
  exact h

variable (R : SimpleGraph V) [DecidableRel R.Adj] {gamma : ℝ}

lemma connector_psd (hg : 0 < gamma) (hgap : HasGap R gamma) :
    (whitenedLaplacian R hg hgap J).PosSemidef := by
  exact (SimpleGraph.posSemidef_lapMatrix ℝ J).conjTranspose_mul_mul_same (gauge R hg hgap)

/-- The exact 4/gap bound for one complete physical color. -/
theorem connector_risk (hg : 0 < gamma) (hgap : HasGap R gamma)
    (hd : ∀ v, J.degree v ≤ 2) :
    Loewner (whitenedLaplacian R hg hgap J) ((4 / gamma) • 1) := by
  apply (whitenedLaplacian_le_iff R hg hgap J (by positivity)).mpr
  intro f
  have hm := mul_le_mul_of_nonneg_left (hgap f) (by positivity : 0 ≤ 4 / gamma)
  have he : (4 / gamma) * (gamma * variance Finset.univ f) = 4 * variance Finset.univ f := by field_simp
  rw [he] at hm
  exact (degree_two_variance J hd f).trans hm

/-- Specialization to the actual connector path family from FREE/local assembly. -/
theorem pathSystem_risk {G : SimpleGraph V} (P : StarWindowLocal.PathSystem G I)
    (hg : 0 < gamma) (hgap : HasGap R gamma) :
    (whitenedLaplacian R hg hgap P.graph).PosSemidef ∧
      Loewner (whitenedLaplacian R hg hgap P.graph) ((4 / gamma) • 1) :=
  ⟨connector_psd P.graph R hg hgap, connector_risk P.graph R hg hgap P.degree_le_two⟩

/-- Reference gap at least 2g gives the audited whole-color 2/g risk. -/
theorem connector_window_risk (hg : 0 < gamma) (hgap : HasGap R gamma)
    (hd : ∀ v, J.degree v ≤ 2) {g : ℝ} (hg0 : 0 < g) (hgg : 2 * g ≤ gamma) :
    Loewner (whitenedLaplacian R hg hgap J) ((2 / g) • 1) := by
  apply loewner_trans (connector_risk J R hg hgap hd)
  apply StarWindowMask.loewner_smul_mono Matrix.PosSemidef.one
  apply (div_le_div_iff₀ hg hg0).mpr
  nlinarith
end StarWindowSweep
