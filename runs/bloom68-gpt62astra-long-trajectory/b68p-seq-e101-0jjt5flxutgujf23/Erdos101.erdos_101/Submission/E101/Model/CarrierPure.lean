import Submission.E101.Model.CarrierMin
import Submission.E101.Model.CarrierPair
import Submission.E101.Model.CarrierReduce
import Submission.E101.Model.PairCoupling

/-! # Carrier input to pair-coupling identification on a positive mask -/
namespace E101.Model
open Process Stationary MeasureTheory Set Matrix
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}

/-- Send the four purified carriers through the linear chart on their common
span. This is the `PureCarriers` of `PairCoupling`, for the actual row law. -/
def SubspacePure.reducedCarriers {D : IsDrawing μ gap X} {M : StaticMarks μ X A}
    {φ : ∀ i, A i → Coeff b} (h : SubspacePure D M φ) (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) :
    PureCarriers (M.reducedRowLaw D φ mφ aff) where
  carrier i := (M.roleSpan D φ i).map (M.reduce D φ)
  mem_ae i := (M.ae_mem_roleSpan D φ mφ i).mono fun a ha => ⟨φ i a,ha,rfl⟩
  null_or_all i e := by
    let T := (LinearMap.ker (linearRead e)).comap (M.reduce D φ)
    rcases h i T with hall | hn
    · left; rintro _ ⟨x,hx,rfl⟩; rw [dotProduct_comm]; exact hall hx
    · right; filter_upwards [hn] with a ha
      exact fun he => ha ((dotProduct_comm ..).trans he)
  pairs_span i j ne := by rw [← Submodule.map_sup,M.sup_roleSpan D mφ aff ne,M.map_reduce_featureSpan]

/-- Starting with *any* measurable finite list affine on true rows, retain
a positive equivariant subset and use the automatic `StaticMarks.reduce`.
No spanning, pair hypothesis, feature moment, positive dimension, or
continuity of the features is assumed. -/
theorem exists_pureCarriers (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (φ : ∀ i, A i → Coeff b)
    (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) : ∃ H : RowMask D,
    Nonempty (PureCarriers ((H.marks M).reducedRowLaw H.drawing φ mφ (H.affine M aff))) := by
  obtain ⟨H,h⟩ := exists_subspacePure D M φ mφ
  exact ⟨H,⟨h.reducedCarriers mφ (H.affine M aff)⟩⟩

end
end E101.Model
