import Submission.HNWork.MicroSites
import Submission.HNWork.FiberSplit
import Submission.HNWork.PathCover

/-! # The canonical events of the scaled Gaussian projections (§3)

We use the atom graph at *every* index. At zero its pullback is conull:
the projection is constant, whereas the complementary marginal is diffuse.
This convention makes rotation covariance an exact identity of sets. -/

noncomputable section
open Set MeasureTheory Function
open scoped ENNReal
namespace HNWork.Classification
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower HNWork.Micro

abbrev RotationInvariant (μ : Measure YΩ) : Prop :=
  ∀ u : U, MeasurePreserving (dualRotate u) μ μ

abbrev marginal (μ : Measure YΩ) (t : Ω) : Measure GD.Y := μ.map (P t)

def event (μ : Measure YΩ) [IsFiniteMeasure μ] (t : Ω) : Set YΩ :=
  P t ⁻¹' GD.atomGraph (marginal μ t)

variable {μ : Measure YΩ} [IsFiniteMeasure μ]

theorem measurableSet_event (μ : Measure YΩ) [IsFiniteMeasure μ] (t : Ω) :
    MeasurableSet (event μ t) := (continuous_P t).measurable (GD.measurableSet_atomGraph _)

theorem P_rotate (u : U) (t : Ω) (x : YΩ) : P t (dualRotate u x) = P ((u : Ω)*t) x := by
  apply Subtype.ext; funext z
  simp only [P_apply, dualRotate_apply, mul_assoc]

omit [IsFiniteMeasure μ] in
theorem marginal_rotate (hμ : RotationInvariant μ) (u : U) (t : Ω) :
    marginal μ ((u : Ω)*t) = marginal μ t := by
  rw [marginal, show ⇑(P ((u : Ω)*t)) = P t ∘ dualRotate u from funext (fun x ↦ (P_rotate u t x).symm),
    ← Measure.map_map (continuous_P t).measurable (hμ u).measurable, (hμ u).map_eq]

private theorem graph_congr {m m' : Measure GD.Y} [IsFiniteMeasure m] [IsFiniteMeasure m'] (h : m = m') :
    GD.atomGraph m = GD.atomGraph m' := by subst m'; rfl

theorem preimage_event_rotate (hμ : RotationInvariant μ) (u : U) (t : Ω) :
    dualRotate u ⁻¹' event μ t = event μ ((u : Ω)*t) := by
  ext x; simp only [event, mem_preimage, P_rotate, graph_congr (marginal_rotate hμ u t)]

omit [IsFiniteMeasure μ] in
/-- The two Gaussian rotations are restrictions of actual unit rotations of Ω. -/
theorem marginal_invariant (hμ : RotationInvariant μ) (t : Ω) : GD.Invariant (marginal μ t) := by
  let a : B := ⟨v,v_mem_B⟩
  let b : B := ⟨w,B0_le_B w_mem⟩
  let u : U := ⟨asΩ a, mem_sphere_zero_iff_norm.mpr norm_v⟩
  let u' : U := ⟨asΩ b, mem_sphere_zero_iff_norm.mpr norm_w⟩
  have hP : MeasurePreserving (P t) μ (marginal μ t) := ⟨(continuous_P t).measurable,rfl⟩
  constructor
  · refine hP.of_semiconj (hμ u) (fun x ↦ ?_) GD.continuous_V.measurable
    apply Subtype.ext; funext z
    change x.val (asΩ a * (t * asΩ z)) = x.val (t * asΩ (a*z))
    rw [map_mul, mul_left_comm]
  · refine hP.of_semiconj (hμ u') (fun x ↦ ?_) GD.continuous_W.measurable
    apply Subtype.ext; funext z
    change x.val (asΩ b * (t * asΩ z)) = x.val (t * asΩ (b*z))
    rw [map_mul, mul_left_comm]

abbrev onLaw (μ : Measure YΩ) [IsFiniteMeasure μ] (t : Ω) :=
  (μ.restrict (event μ t)).map (P t)

theorem small_onLaw (hμ : RotationInvariant μ) (t : Ω) : GD.Small (onLaw μ t) := by
  rw [onLaw, event, ← Measure.restrict_map (continuous_P t).measurable (GD.measurableSet_atomGraph _)]
  exact GD.small_of_determined (GD.atomGraph_invariants _ (marginal_invariant hμ t)).1
    (GD.atomGraph_determined _)

theorem offLaw_eq (hμ : RotationInvariant μ) (t : Ω) :
    (μ.restrict (event μ t)ᶜ).map (P t) = μ (event μ t)ᶜ • haar B := by
  have h := GD.diffuse_eq_smul_haar _ (marginal_invariant hμ t)
  rw [event, ← preimage_compl, ← Measure.restrict_map (continuous_P t).measurable
    (GD.measurableSet_atomGraph _).compl, h,
    Measure.map_apply (continuous_P t).measurable (GD.measurableSet_atomGraph _).compl]

theorem event_zero_ae (hμ : RotationInvariant μ) : ∀ᵐ x ∂μ, x ∈ event μ 0 := by
  have h0 : P 0 ⁻¹' ({0} : Set GD.Y) = univ := by
    apply eq_univ_of_forall; intro x
    apply mem_singleton_iff.mpr; apply Subtype.ext; funext b
    rw [P_apply, zero_mul, x.property.1]; rfl
  have hh : haar B {0} = 0 := GD.haar_null_of_injOn_P (measurableSet_singleton 0) (injOn_singleton ..)
  have he := congrArg (fun m : Measure GD.Y ↦ m {0}) (offLaw_eq hμ 0)
  apply mem_ae_iff.mpr
  change μ (event μ 0)ᶜ = 0
  simpa only [Measure.map_apply (continuous_P _).measurable (measurableSet_singleton _),
    h0, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, hh, mul_zero] using he

end HNWork.Classification
