import Submission.HN.HNM.Basic

/-! # The symmetric circle averaging operator and its two-step law -/
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace HNM.Profiles
noncomputable section
variable (S : CircleLaw)

def avg (f : ℂ → ℝ) (x : ℂ) : ℝ := ∫ u, f (x+u) ∂S.σ

theorem avg_meas {f : ℂ → ℝ} (hf : Measurable f) : Measurable (avg S f) :=
  (hf.comp measurable_add).stronglyMeasurable.integral_prod_right'.measurable

theorem norm_avg {f : ℂ → ℝ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) (x : ℂ) : ‖avg S f x‖ ≤ C := by
  simpa [avg] using norm_integral_le_of_norm_le_const (μ := S.σ) (.of_forall fun u => hf (x+u))

theorem avg_integrable {f : ℂ → ℝ} (hf : Measurable f) (hi : Integrable f) : Integrable (avg S f) := by
  have hp : Integrable (fun p : ℂ × ℂ => f (p.1 + p.2)) (volume.prod S.σ) := by
    apply (integrable_prod_iff' (hf.comp measurable_add).aestronglyMeasurable).2
    refine ⟨.of_forall fun u => (measurePreserving_add_right volume u).integrable_comp_of_integrable hi, ?_⟩
    simpa only [Function.comp_apply, integral_add_right_eq_self (fun x => ‖f x‖)] using
      (integrable_const (μ := S.σ) (∫ x, ‖f x‖))
  exact hp.integral_prod_left

theorem avg_sub {f g : ℂ → ℝ} {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, ‖f x‖ ≤ C) (bg : ∀ x, ‖g x‖ ≤ D) (x : ℂ) :
    avg S (fun y => f y - g y) x = avg S f x - avg S g x :=
  integral_sub (Integrable.of_bound ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
    (.of_forall fun u => bf (x+u)))
    (Integrable.of_bound ((hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable) D
    (.of_forall fun u => bg (x+u)))

/-- Move the needle integral outside the area integral. -/
theorem avg_swap {f g : ℂ → ℝ} {D : ℝ} (fi : Integrable f) (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ D) :
    ∫ x, f x * avg S g x = ∫ u, (∫ x, f x * g (x+u)) ∂S.σ := by
  simp only [avg, ← integral_const_mul]
  apply integral_integral_swap
  exact (fi.comp_fst S.σ).mul_bdd (hg.comp measurable_add).aestronglyMeasurable
    (.of_forall fun p => bg (p.1+p.2))

theorem avg_symm {f g : ℂ → ℝ} {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
    (fi : Integrable f) (gi : Integrable g) (bf : ∀ x, ‖f x‖ ≤ C) (bg : ∀ x, ‖g x‖ ≤ D) :
    ∫ x, f x * avg S g x = ∫ x, g x * avg S f x := by
  rw [avg_swap S fi hg bg, avg_swap S gi hf bf]
  let L (u : ℂ) := ∫ x, g x * f (x+u)
  calc
    _ = ∫ u, L (-u) ∂S.σ := by
      apply integral_congr_ae; filter_upwards with u
      simpa [L, mul_comm] using integral_add_right_eq_self (fun x => g x * f (x + (-u))) u
    _ = _ := S.neg.integral_comp (MeasurableEquiv.neg ℂ).measurableEmbedding L

/-- Average twice at *any* fixed center by integrating against a translate of the two-step law. -/
def twoLaw (x : ℂ) : Measure ℂ := (S.σ.prod S.σ).map (fun p => x + (p.1 + p.2))

instance (x : ℂ) : IsFiniteMeasure (twoLaw S x) := by unfold twoLaw; infer_instance

theorem twoLaw_ac (x : ℂ) : twoLaw S x ≪ volume := by
  have h : Measure.QuasiMeasurePreserving (fun p : ℂ × ℂ => p.1+p.2) (S.σ.prod S.σ) volume :=
    ⟨measurable_add, S.double_ac⟩
  exact ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp h).absolutelyContinuous

theorem avg_avg {f : ℂ → ℝ} {C : ℝ} (hf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ C) (x : ℂ) :
    avg S (avg S f) x = ∫ y, f y ∂twoLaw S x := by
  let T (p : ℂ × ℂ) := x + (p.1 + p.2)
  have mt : Measurable T := measurable_const.add measurable_add
  rw [twoLaw, integral_map mt.aemeasurable hf.aestronglyMeasurable,
    integral_prod (μ := S.σ) (ν := S.σ) (fun p => f (T p)) (Integrable.of_bound (hf.comp mt).aestronglyMeasurable C (.of_forall fun p => bf (T p)))]
  simp only [avg, T, add_assoc]

end
end HNM.Profiles
