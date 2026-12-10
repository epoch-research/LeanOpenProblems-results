import Submission.HN.MomentFibers

/-! Jensen's lower bound and the integrated upper bound, for any finite block
of coordinate-measurable, modulus-one complex random variables. -/
namespace HNFormal
open MeasureTheory Finset ComplexConjugate
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_momentBlocks (μ : Measure Ω) (n : ℕ) (f : (ℕ × ℕ) → (ℕ × ℕ) → Ω → ℝ)
    (hi : ∀ p q, Integrable (f p q) μ) : Integrable (fun w => momentBlocks n (fun p q => f p q w)) μ :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q

lemma integral_momentBlocks (μ : Measure Ω) (n : ℕ) (f : (ℕ × ℕ) → (ℕ × ℕ) → Ω → ℝ)
    (hi : ∀ p q, Integrable (f p q) μ) :
    (∫ w, momentBlocks n (fun p q => f p q w) ∂μ) = momentBlocks n (fun p q => ∫ w, f p q w ∂μ) := by
  unfold momentBlocks
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  exact sum_congr rfl (fun p _ => integral_finsetSum _ (fun q _ => hi p q))

/-- Both fourth-moment inequalities, prior to any use of rotations or a grid limit. -/
theorem fourth_moment_integral_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (F : ℕ → Ω → ℂ) (hm : ∀ j, Measurable (F j)) (hu : ∀ j w, ‖F j w‖=1) :
    ‖∑ j ∈ range (n+1), ∫ w, F j w ∂μ‖^4 ≤ ∫ w, ‖∑ j ∈ range (n+1), F j w‖^4 ∂μ ∧
    (∫ w, ‖∑ j ∈ range (n+1), F j w‖^4 ∂μ) ≤ (2*(n:ℝ)+1) * momentBlocks n
      (fun p q => (∫ w, F p.1 w * F p.2 w * conj (F q.1 w * F q.2 w) ∂μ).re) := by
  let S (w : Ω) := ∑ j ∈ range (n+1), F j w
  let G (p q : ℕ × ℕ) (w : Ω) := F p.1 w * F p.2 w * conj (F q.1 w * F q.2 w)
  have hf (j : ℕ) : Integrable (F j) μ := Integrable.of_bound (hm j).aestronglyMeasurable 1
    (.of_forall fun w => (hu ..).le)
  have hiS : Integrable S μ := integrable_finsetSum _ fun j _ => hf j
  have hS (w : Ω) : ‖S w‖ ≤ n+1 := by
    calc ‖S w‖ ≤ ∑ j ∈ range (n+1), ‖F j w‖ := norm_sum_le ..
         _ = _ := by simp [hu]
  have hi4 : Integrable (fun w => ‖S w‖^4) μ :=
    Integrable.of_bound (hiS.norm.aestronglyMeasurable.pow _) (((n:ℝ)+1)^4)
      (.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr; exact hS _)
  have hG (p q : ℕ × ℕ) : Integrable (G p q) μ :=
    Integrable.of_bound (by dsimp [G]; fun_prop) 1
      (.of_forall fun w => by simp [G,hu])
  have hGr (p q : ℕ × ℕ) : Integrable (fun w => (G p q w).re) μ := (hG p q).re
  constructor
  · rw [← integral_finsetSum _ (fun j _ => hf j)]
    calc ‖∫ w, S w ∂μ‖^4 ≤ (∫ w, ‖S w‖ ∂μ)^4 := by gcongr; exact norm_integral_le_integral_norm _
         _ ≤ ∫ w, ‖S w‖^4 ∂μ := (convexOn_pow 4).map_integral_le (continuousOn_pow _) isClosed_Ici
           (.of_forall fun w => norm_nonneg (S w)) hiS.norm hi4
  · calc (∫ w, ‖S w‖^4 ∂μ) ≤ ∫ w, (2*(n:ℝ)+1) * momentBlocks n (fun p q => (G p q w).re) ∂μ :=
           integral_mono hi4 ((integrable_momentBlocks μ n _ hGr).const_mul _) (fun w => fourth_moment_le_blocks n (fun j => F j w))
         _ = (2*(n:ℝ)+1) * momentBlocks n (fun p q => ∫ w, (G p q w).re ∂μ) := by
           rw [integral_const_mul, integral_momentBlocks μ n _ hGr]
         _ = _ := by
           have hr (p q : ℕ × ℕ) : (∫ w, (G p q w).re ∂μ) = (∫ w, G p q w ∂μ).re := integral_re (hG p q)
           simp only [hr,G]

end
end HNFormal
