import Submission.QuotientStep32
import Submission.OrdinaryFactorChoice32

/-! # The actual minimal quotient with a positive ergodic ordinary observer

The ordinary line arrays, both total name permutations and their finite-roster moments are
read from the physical ergodic marginal. The extra coordinate is exactly the selected
quotient flat in f438. No assumption of ergodicity of the initial lift, independent marks,
or absolute continuity of an ergodic component with respect to that lift is used.
-/
open MeasureTheory Filter Set Function
open Erdos101.Ordinary29 E101MaxFlat24 E101Minimal24 E101QuotChart24 E101Kernel24
open scoped MatrixGroups E101Minimal24 ENNReal

namespace Erdos101.QuotientChoice
open PositiveFactor QuotientStep
noncomputable section

variable {X K ι : Type*} [Field K] [Countable K] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd Site X μ]
    {M : Site → X → PGL(ι,K)} {d : ℕ} {η : Measure (X × Flat K ι d)}
local notation "T" => (fun (g : Site) (x : X) => g +ᵥ x)

/-- The chosen state has actual raw `loc : State → X × Flat K ι d` and
`loc_shift : ∀ g y, loc (g +ᵥ y) = qStep T M d g (loc y)` everywhere. -/
abbrev Selection (M : Site → X → PGL(ι,K)) (d : ℕ) (μ : Measure X) (η : Measure (X × Flat K ι d))
    (H : X × Flat K ι d → Prop) (E : Set (X × Flat K ι d)) :=
  RawChoice (qStep T M d) Prod.fst μ η H E

theorem select_on_lift (D : OrdinaryModel lattice μ) (hη : IsLift μ (qStep T M d) η)
    (hmul : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (h +ᵥ x) * M h x)
    {H : X × Flat K ι d → Prop} (hH : ∀ᵐ y ∂η, H y)
    {E : Set (X × Flat K ι d)} (me : MeasurableSet E) (hE : 0 < η E) :
    Nonempty (Selection M d μ η H E) := by
  let : IsProbabilityMeasure η := hη.1
  exact choose_raw hη.2.2 D.preserving (fst_preserving hη)
    (fun g => ae_of_all _ (fst_qStep T M d g)) (qStep_zero_ae hη hmul) (qStep_add_ae hη hmul) hH me hE

/-- First select the quotient and NoFlat *on the original ergodic marginal*. Then one may
prescribe any positive measurable event of that very lift and reselect an ergodic ordinary
law above the same marginal. Rank d, matrix cocycle M and the meaning of NoFlat do not
change. This quantifier order allows an event depending on the actual d and η. -/
theorem exists_minimal_selection [Nonempty ι] (D : OrdinaryModel lattice μ)
    (M : Site → X → PGL(ι,K)) (hM : ∀ g, Measurable (M g))
    (hmul : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (h +ᵥ x) * M h x) :
    ∃ (d : ℕ) (_ : 0 < d) (η : Measure (X × Flat K ι d)), IsLift μ (qStep T M d) η ∧ NoFlat T M μ d ∧
      ∀ (H : X × Flat K ι d → Prop) (E : Set (X × Flat K ι d)),
      (∀ᵐ y ∂η, H y) → MeasurableSet E → 0 < η E → Nonempty (Selection M d μ η H E) := by
  obtain ⟨d, hd, η, hη, hn⟩ := exists_minimal_vadd M μ D.preserving hM
  exact ⟨d,hd,η,hη,hn,fun _ _ hH me hE => select_on_lift D hη hmul hH me hE⟩

variable {H : X × Flat K ι d → Prop} {E : Set (X × Flat K ι d)}

omit [ErgodicVAdd Site X μ] in
/-- The full `OrdinaryModel lattice` target used by the physical window producer.
All `layout`/`lineMove`/`eventMove` name reads at `u` are the original ones at `C.loc u |>.1`. -/
def ordinary (C : Selection M d μ η H E) (D : OrdinaryModel lattice μ)
    (hη : IsLift μ (qStep T M d) η) : OrdinaryModel lattice C.law :=
  C.model D (fun g => (hη.2.2 g).measurable)

omit [StandardBorelSpace X] [ErgodicVAdd Site X μ] [Countable K] [IsProbabilityMeasure μ] in
/-- The raw, reweighted law remains an IsLift even when a chosen ergodic component has
zero mass under the original mixing distribution. -/
theorem isLift_rawLaw (C : Selection M d μ η H E) (hη : IsLift μ (qStep T M d) η) :
    IsLift μ (qStep T M d) C.rawLaw := by
  exact ⟨Measure.isProbabilityMeasure_map C.loc_measurable.aemeasurable,
    (C.raw_projects measurable_fst).map_eq, fun g => C.raw_preserving g (hη.2.2 g).measurable⟩

end
end Erdos101.QuotientChoice
