import Submission.E101.Model.CarrierReduce

/-! # A continuous chart for an additional static scalar mark -/
namespace E101.Model
open Process FitLaw MeasureTheory
noncomputable section
variable {A : Role → Type*} {b : ℕ} (φ : ∀ i, A i → FitLaw.Coeff b)

/-- The fresh wire reading is coordinate zero; the old coordinates keep
exactly their old order in the tail. This convention includes an empty tail. -/
def appendFeature (i : Role) (a : A i × ℝ) : FitLaw.Coeff (b+1) := Fin.cons a.2 (φ i a.1)

@[simp] theorem appendFeature_head (i : Role) (a : A i × ℝ) : appendFeature φ i a 0 = a.2 := rfl

def oldCoords (b : ℕ) : FitLaw.Coeff (b+1) →ₗ[ℝ] FitLaw.Coeff b := LinearMap.funLeft ℝ ℝ Fin.succ

@[simp] theorem oldCoords_appendFeature (i : Role) (a : A i × ℝ) : oldCoords b (appendFeature φ i a) = φ i a.1 := rfl

theorem measurable_appendFeature [∀ i, MeasurableSpace (A i)] (mφ : ∀ i, Measurable (φ i)) (i : Role) :
    Measurable (appendFeature φ i) :=
  (Fin.consEquivL ℝ (fun _ : Fin (b+1) => ℝ)).continuous.measurable.comp (measurable_snd.prodMk ((mφ i).comp measurable_fst))

theorem continuous_appendFeature [∀ i, TopologicalSpace (A i)] (cφ : ∀ i, Continuous (φ i)) (i : Role) :
    Continuous (appendFeature φ i) :=
  (Fin.consEquivL ℝ (fun _ : Fin (b+1) => ℝ)).continuous.comp (continuous_snd.prodMk ((cφ i).comp continuous_fst))

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} [∀ i, MeasurableSpace (A i)]

theorem affine_appendFeature (N : StaticMarks μ X (fun i => A i × ℝ))
    (old : N.AffineOnRows (fun i a => φ i a.1))
    (fresh : ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ B A : ℝ, ∀ i, (N.code i z).2 = B + A*(X z).vel (0,i)) :
    N.AffineOnRows (appendFeature φ) := by
  filter_upwards [old,fresh] with z ho hf hl
  obtain ⟨u,v,hu⟩ := ho hl; obtain ⟨c,s,hs⟩ := hf hl
  refine ⟨Fin.cons (-s) u,Fin.cons c v, fun i => ?_⟩
  funext j; refine Fin.cases ?_ (fun k => ?_) j
  · change (N.code i z).2 = c - (X z).vel (0,i)*(-s)
    rw [hs i]; ring
  · exact congrFun (hu i) k

end
end E101.Model
