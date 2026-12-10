import Submission.HNSix.LeafArcGeometry

/-! Independent normalized Lebesgue laws on angle intervals. -/
noncomputable section
namespace HNSix.LeafArc
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- A nondegenerate bounded open angle interval. -/
structure Arc where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

def Arc.interval (a : Arc) := Ioo a.lo a.hi

def Arc.law (a : Arc) : Measure ℝ := cond volume a.interval

instance (a : Arc) : IsProbabilityMeasure a.law := by
  apply cond_isProbabilityMeasure_of_finite <;> simp [Arc.interval, Real.volume_Ioo, a.lt]

theorem Arc.ac (a : Arc) : a.law ≪ volume := cond_absolutelyContinuous

theorem Arc.ae_mem (a : Arc) : ∀ᵐ x ∂a.law, x ∈ a.interval := ae_cond_mem measurableSet_Ioo

variable {ι : Type*} [Fintype ι]

/-- Joint parameter law; the complex displacements themselves are `leaf i`. -/
abbrev angleLaw (a : ι → Arc) : Measure (ι → ℝ) := Measure.pi fun i => (a i).law

def leaf (i : ι) (ω : ι → ℝ) : ℂ := dir (ω i)

omit [Fintype ι] in
@[fun_prop] theorem continuous_leaf (i : ι) : Continuous (leaf i) := continuous_dir.comp (continuous_apply i)

omit [Fintype ι] in
@[simp] theorem norm_leaf (i : ι) (ω : ι → ℝ) : ‖leaf i ω‖ = 1 := norm_dir _

/-- Actual independent unit leaves. -/
theorem indep_leaf (a : ι → Arc) : iIndepFun leaf (angleLaw a) :=
  iIndepFun_pi (X := fun _ => dir) fun _ => continuous_dir.measurable.aemeasurable

theorem ae_angles_mem (a : ι → Arc) : ∀ᵐ ω ∂angleLaw a, ∀ i, ω i ∈ (a i).interval :=
  eventually_all.mpr fun i => (measurePreserving_eval (fun i => (a i).law) i).quasiMeasurePreserving.ae ((a i).ae_mem)

/-- For *arbitrary* assigned intervals, every distinct pair of leaves has an
absolutely continuous planar difference law. -/
theorem quasi_leaf_sub (a : ι → Arc) {i j : ι} (hij : i ≠ j) :
    Measure.QuasiMeasurePreserving (fun ω => leaf j ω - leaf i ω) (angleLaw a) volume := by
  have hind : iIndepFun (fun i (ω : ι → ℝ) => ω i) (angleLaw a) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hm (k : ι) := measurePreserving_eval (fun k => (a k).law) k
  have he := (hind.indepFun hij).map_prod_eq_prod_map_map (hm i).measurable.aemeasurable
    (hm j).measurable.aemeasurable
  change (angleLaw a).map (fun ω => (ω i,ω j)) =
    ((angleLaw a).map (Function.eval i)).prod ((angleLaw a).map (Function.eval j)) at he
  rw [(hm i).map_eq, (hm j).map_eq] at he
  have hpair : MeasurePreserving (fun ω : ι → ℝ => (ω i,ω j)) (angleLaw a) ((a i).law.prod (a j).law) :=
    ⟨by fun_prop, he⟩
  exact (quasiMeasurePreserving_dir_sub.mono_left ((a i).ac.prod (a j).ac)).comp hpair.quasiMeasurePreserving

end HNSix.LeafArc
