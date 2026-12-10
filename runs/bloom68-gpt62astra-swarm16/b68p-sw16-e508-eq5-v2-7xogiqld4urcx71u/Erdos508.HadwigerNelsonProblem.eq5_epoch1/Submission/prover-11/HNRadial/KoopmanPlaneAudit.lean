import Submission.HNRadial.KoopmanPlane
import Submission.HNRadial.StateLaw
import Submission.HNRadial.JointSample

/-! Optional interface checks for `KoopmanPlane`. The main module imports only
Mathlib. Here we instantiate it on the existing configuration law, and in a
separate generic theorem feed its four conclusions on `ℂ` to the sampler on
Euclidean two-space. The projected zero-covariance hypothesis remains explicit. -/

noncomputable section
namespace KoopmanPlaneAudit
open MeasureTheory KoopmanPlane
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

example (t : ℂ → Ω → Ω) (ht : ∀ d, MeasurePreserving (t d) μ μ) (ht0 : t 0 = id)
    (htadd : ∀ x y ω, t (x + y) ω = t y (t x ω)) : Action ℂ μ :=
  ⟨t, ht, congrFun ht0, htadd⟩

/-- Right-action wrapper for the translations of the configuration law. -/
def translations (c : ℂ → Fin k) : Action ℂ (StateLaw.law c) where
  act x := StateLaw.T x
  mp := StateLaw.measurePreserving_T c
  zero := StateLaw.T_zero
  add x y ω := (congrArg (fun z => StateLaw.T z ω) (add_comm x y)).trans (StateLaw.T_add y x ω)

/-- The same construction with an angular parameter supplies rotation operators. -/
def rotations (c : ℂ → Fin k) : Action ℝ (StateLaw.law c) where
  act a := StateLaw.R a
  mp := StateLaw.measurePreserving_R c
  zero := StateLaw.R_zero
  add a b ω := (congrArg (fun t => StateLaw.R t ω) (add_comm a b)).trans (StateLaw.R_add b a ω)

theorem rotation_translation (c : ℂ → Fin k) (a : ℝ) (x : ℂ) (v : H (StateLaw.law c)) :
    (rotations c).T a ((translations c).T x v) =
    (translations c).T (EuclideanMean.rho a * x) ((rotations c).T a v) :=
  (translations c).koopman_T ((rotations c).equiv a) ((rotations c).mp a) (StateLaw.T_comp_R x a) v

theorem rotation_fixes_vi (c : ℂ → Fin k) (a : ℝ) (i : Fin k) :
    (rotations c).T a (vi (StateLaw.law c) StateLaw.C0 StateLaw.measurable_C0 i) =
    vi (StateLaw.law c) StateLaw.C0 StateLaw.measurable_C0 i :=
  koopman_vi _ _ ((rotations c).equiv a) ((rotations c).mp a)
    (ae_of_all _ (StateLaw.C0_R a)) i

theorem original_zero (c : ℂ → Fin k) (proper : ∀ x y, dist x y = 1 → c x ≠ c y)
    (i : Fin k) (d : ℂ) (hd : ‖d‖ = 1) :
    inner ℝ (vi (StateLaw.law c) StateLaw.C0 StateLaw.measurable_C0 i)
      ((translations c).T d (vi (StateLaw.law c) StateLaw.C0 StateLaw.measurable_C0 i)) = 0 :=
  inner_vi_T_eq_zero_of_ne _ _ (translations c) d (StateLaw.ae_C0_ne_T c proper hd) i

/-- Conditional sampling from the complex-plane version of `fields_spec`.
The isometry to `ℂ` is used only on the field parameters, not on the state law. -/
theorem sample_of_projected_zero [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    (A : Action ℂ μ) (K : Submodule ℝ (H μ)) [K.HasOrthogonalProjection]
    (hK : ∀ v : H μ, v ∈ K ↔ Continuous (fun z : ℂ => A.T z v))
    (c0 : Ω → Fin k) (hc : Measurable c0)
    (hrad : ∀ (i : Fin k) (d : ℂ), ‖d‖ = 1 →
      inner ℝ (K.starProjection (vi μ c0 hc i)) (A.T d (K.starProjection (vi μ c0 hc i))) = 0)
    (D : Set JointSample.E) (hD : D.Countable) (hunit : ∀ d ∈ D, ‖d‖ = 1) :
    ∃ c : JointSample.E → Fin k, Measurable c ∧ ∀ d ∈ D, ∀ᵐ x ∂volume, c x ≠ c (x + d) := by
  obtain ⟨hcont, hpos, hsum, hdisj⟩ := fields_spec A K hK c0 hc hrad
  let e : JointSample.E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  apply JointSample.exists_measurable_coloring μ hk (fun i x => Φ A K c0 hc i (e x))
    (fun i => (hcont i).comp e.continuous) (fun i x => hpos i (e x)) (fun x => hsum (e x)) ?_
    D hD hunit
  intro i x d hd
  simpa only [map_add] using hdisj i (e x) (e d) ((e.norm_map d).trans hd)

#print axioms rotation_translation
#print axioms rotation_fixes_vi
#print axioms original_zero
#print axioms sample_of_projected_zero
end KoopmanPlaneAudit
