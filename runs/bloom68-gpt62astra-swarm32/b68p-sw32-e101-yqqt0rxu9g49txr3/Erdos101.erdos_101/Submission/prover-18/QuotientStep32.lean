import Submission.QuotientKernel24

/-! # Raw action laws on the stationary quotient lift

Only the first marginal is used to pull the base cocycle law to the lift. The raw
product is not given an `AddAction`; its composition laws can have a different
null exception for each pair of shifts.
-/

namespace Erdos101.QuotientStep

open Filter MeasureTheory E101MaxFlat24 E101Minimal24 E101QuotChart24
open scoped MatrixGroups E101Minimal24

variable {G X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The ergodicity hypothesis of `E101Minimal24.exists_minimal_quotient` for a vadd. -/
theorem jointErgodic_vadd (G : Type*) [VAdd G X] [ErgodicVAdd G X μ] :
    JointErgodic μ (fun (g : G) (x : X) => g +ᵥ x) :=
  fun _ hs hi => eventuallyConst_set.mp (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hs hi)

/-- `IsLift` projects to exactly `μ`, not just to an absolutely continuous law. -/
theorem fst_preserving {F : Type*} [MeasurableSpace F] {U : G → X × F → X × F}
    {η : Measure (X × F)} (hη : IsLift μ U η) : MeasurePreserving Prod.fst η μ :=
  ⟨measurable_fst, hη.2.1⟩

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {M : G → X → PGL(ι,K)} {d : ℕ}

omit [MeasurableSpace X] in
/-- Equivariance of the first coordinate is pointwise, before discarding any null set. -/
theorem fst_qStep (T : G → X → X) (M : G → X → PGL(ι,K)) (d : ℕ) (g : G) (z : X × Flat K ι d) :
    (qStep T M d g z).1 = T g z.1 := rfl

variable [AddMonoid G] [AddAction G X] {η : Measure (X × Flat K ι d)}
local notation "T" => (fun (g : G) (x : X) => g +ᵥ x)

/-- Normalization at zero follows from the `(0,0)` cocycle identity in the group PGL. -/
theorem qStep_zero_ae (hη : IsLift μ (qStep T M d) η)
    (hmul : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (h +ᵥ x) * M h x) :
    qStep T M d 0 =ᵐ[η] id := by
  have h0 : ∀ᵐ x ∂μ, M 0 x = 1 := by
    filter_upwards [hmul 0 0] with x hx
    exact mul_eq_left.mp (by simpa only [zero_add, zero_vadd] using hx.symm)
  filter_upwards [(fst_preserving hη).quasiMeasurePreserving.ae h0] with z hz
  exact Prod.ext (zero_vadd G z.1) (by change M 0 z.1 • z.2 = z.2; rw [hz, one_smul])

/-- Composition is in the order required by `ObserverFactor.nonempty_factor_core`. -/
theorem qStep_add_ae (hη : IsLift μ (qStep T M d) η)
    (hmul : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (h +ᵥ x) * M h x) (g h : G) :
    qStep T M d g ∘ qStep T M d h =ᵐ[η] qStep T M d (g+h) := by
  filter_upwards [(fst_preserving hη).quasiMeasurePreserving.ae (hmul g h)] with z hz
  refine Prod.ext (add_vadd g h z.1).symm ?_
  change M g (h +ᵥ z.1) • (M h z.1 • z.2) = M (g+h) z.1 • z.2
  rw [hz, mul_smul]

/-- The f438 choice over the original vadd base. No cocycle normalization or law on
`M` is needed for the choice itself; `qStep_zero_ae` and `qStep_add_ae` use it later. -/
theorem exists_minimal_vadd [Countable K] [Nonempty ι] (M : G → X → PGL(ι,K))
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd G X μ]
    (hT : ∀ g, MeasurePreserving (T g) μ μ) (hM : ∀ g, Measurable (M g)) :
    ∃ (d : ℕ) (_ : 0 < d) (η : Measure (X × Flat K ι d)),
      IsLift μ (qStep T M d) η ∧ E101Kernel24.NoFlat T M μ d :=
  exists_minimal_quotient T M μ (jointErgodic_vadd G) hT hM

end Erdos101.QuotientStep
