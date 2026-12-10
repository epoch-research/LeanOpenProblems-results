import Submission.Replica17.Radial.Smooth30
import Submission.Replica17.Radial.Hankel30

/-! # From local polynomial cancellation to local square-root tests -/
open Set MeasureTheory Topology Filter Polynomial
open AffineInt12 Hankel30

namespace Transfer30

private lemma split_vanish {e : CovExt} {f k d : ℝ→ℝ} (hf : f = k+d) (hk : Local k) (hd : Local d)
    (f0 : e.toFun f = 0) (d0 : e.toFun d = 0) : e.toFun k = 0 := by rw [hf,e.add hk hd,d0,_root_.add_zero] at f0; exact f0

private lemma weighted_local {φ g : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {B : ℝ} (bound : ∀t, |g t| ≤ B) : Local (φ*g) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hs.isBounded
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  have hM' := (norm_nonneg _).trans (hM 0)
  have hB := (abs_nonneg _).trans (bound 0)
  refine ⟨max R 0, M*B, le_max_right .., mul_nonneg hM' hB, fun t=>?_,fun t ht=>?_⟩
  · rw [Pi.mul_apply,abs_mul]; exact mul_le_mul (by simpa [Real.norm_eq_abs] using hM t) (bound _) (abs_nonneg _) hM'
  · have hh : φ t=0 := by
      by_contra h; have := hR (subset_tsupport φ h)
      simp only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at this
      linarith [le_max_left R 0]
    simp [hh]

/-- `t²` kills the continuous part of the localized Hankel kernel. -/
theorem continuous_part_vanish (e : CovExt) {F b k d : ℝ→ℝ} (identity : ∀ s, b s * F (Real.sqrt s) = k s + d s)
    (bk : ∃ B:ℝ, ∀ s, |k s| ≤ B) (bd : ∃ B:ℝ, ∀ s, |d s| ≤ B) (hc : Continuous k) (hb : Continuous b)
    (hF : ∀ φ:ℝ→ℝ, Continuous φ → HasCompactSupport φ → e.toFun (fun t => φ t * F (abs t)) = 0)
    (hd : ∀ φ:ℝ→ℝ, Continuous φ → HasCompactSupport φ → e.toFun (fun t => φ t * d (t^2)) = 0)
    {s : ℝ} (hs : 0 ≤ s) : k s = 0 := by
  obtain ⟨K,hK⟩ := bk; obtain ⟨D,hD⟩ := bd
  have htest (φ : ℝ → ℝ) (hφ : Continuous φ) (hsφ : HasCompactSupport φ) : e.toFun (φ*(fun t=>k (t^2)))=0 := by
    apply split_vanish (f := fun t => (φ t* b (t^2))*F (abs t)) (k := φ*(fun t=>k (t^2))) (d := φ*(fun t=>d (t^2))) (e:=e)
    · funext t; simp only [Pi.add_apply,Pi.mul_apply,←mul_add,←identity,Real.sqrt_sq_eq_abs, mul_assoc]
    · exact weighted_local hφ hsφ (fun t=>hK _)
    · exact weighted_local hφ hsφ (fun t=>hD _)
    · apply hF
      · exact hφ.mul (hb.comp (continuous_id.pow 2))
      · exact hsφ.mul_right
    · exact hd _ hφ hsφ
  simpa only [Function.comp_apply,Pi.pow_apply,id_eq,Real.sq_sqrt hs] using Smooth30.zero_of_tests e (hc.comp (continuous_id.pow 2)) htest (Real.sqrt s)

/-- Once the continuous part has vanished on the positive axis, compact tests there can be
transferred by dividing out the positive bump. Applies to the leaf polynomials of the star. -/
theorem transfer_test (e : CovExt) {F b k d P φ : ℝ → ℝ}
    (identity : ∀ s, b s * F (Real.sqrt s) = k s + d s) (hk : ∀ s≥0, k s = 0)
    (hb : Continuous b) (hP : Continuous P) (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    (gate : ∀ t ∈ tsupport φ, 0≤P t ∧ b (P t)≠0)
    (ht : ∀ ψ:ℝ→ℝ, Continuous ψ → HasCompactSupport ψ → e.toFun (fun t=>ψ t * d (P t))=0) :
    e.toFun (fun t=>φ t * F (Real.sqrt (P t)))=0 := by
  let g := fun t => b (P t)
  obtain ⟨hdiv,hds,hcan⟩ := Hankel30.test_div (hg := hb.comp hP) hφ hcs (fun t ht=> (gate t ht).2)
  specialize ht _ hdiv hds
  convert ht using 2; funext t
  by_cases h : φ t=0
  · simp [h]
  · have hp := (gate t (subset_tsupport _ h)).1
    have hrel := identity (P t); rw [hk _ hp, zero_add] at hrel
    rw [←hrel, ←mul_assoc]; exact congrArg (· * F (Real.sqrt (P t))) (hcan t).symm

end Transfer30
