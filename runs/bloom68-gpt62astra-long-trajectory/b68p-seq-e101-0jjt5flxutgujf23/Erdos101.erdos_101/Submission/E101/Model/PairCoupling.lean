import Submission.E101.Analysis.FitLaw
import Submission.E101.Topology.RadialReadings
import Submission.E101.Stationary.JetSampleKernel

/-! # Shared conditional law at one unmarked two-port crossing

After forgetting the microscopic base, keep one compact coefficient state
and its two actual (compact) scalar readouts. The coupling need not be
unique at a blind direction, and no measurable choice of these pointwise
couplings is required for the identification test. The two marginals,
unlike the joint coupling, are specified in advance by kernels.
-/
namespace E101.Model
open MeasureTheory ProbabilityTheory Set Radial Stationary
noncomputable section
abbrev Coeff := FitLaw.Coeff
abbrev Plane := ℝ × ℝ

/-- Dot a fixed feature vector with a coefficient. -/
def linearRead {b : ℕ} (z : Coeff b) : Coeff b →ₗ[ℝ] ℝ where
  toFun c := dotProduct z c
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

/-- Scalar marginals are independent when the two *whole lists* are
multiplied. The coefficient need not be independent of its readouts. -/
structure CoupledReadings {b : ℕ} (z z' : Coeff b) (K : Measure (Fiber (Coeff b)))
    (m m' : Measure JetSample.Scalar) : Prop where
  exists_law : ∃ ξ : Measure (PairState (Coeff b)), ξ.fst = K ∧ ξ.snd = m.prod m' ∧
    ∀ᵐ t ∂ξ, PairReads (linearRead z) (linearRead z') t

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}

/-- All pair statements refer to the full product of *static mark* laws,
not to a sampling from the four witnesses of a single designated point. -/
def PairCouplings (S : FitLaw.RowLaw R A b) (hs : ∀ i, Measurable (S.speed i))
    (K : Kernel Plane (Fiber (Coeff b))) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) : Prop :=
  ∀ i j, i < j → ∀ᵐ u ∂(volume : Measure Plane).prod ((S.μ i).prod (S.μ j)),
    CoupledReadings (S.feature i u.2.1) (S.feature j u.2.2) (K u.1)
      (JetSample.scalarAt (hs i) (L i) (u.1,u.2.1)) (JetSample.scalarAt (hs j) (L j) (u.1,u.2.2))

/-- Conditional carrier hypothesis after a whole-row thinning. The
feature on a port has no mass on any proper linear subspace of *its*
carrier, not necessarily on proper subspaces of the entire feature space. -/
structure PureCarriers (S : FitLaw.RowLaw R A b) where
  carrier : Fin 4 → Submodule ℝ (Coeff b)
  mem_ae : ∀ i, ∀ᵐ a ∂S.μ i, S.feature i a ∈ carrier i
  null_or_all : ∀ i (e : Coeff b), (∀ a ∈ carrier i, dotProduct a e = 0) ∨
      ∀ᵐ a ∂S.μ i, dotProduct (S.feature i a) e ≠ 0
  pairs_span : ∀ i j, i ≠ j → carrier i ⊔ carrier j = ⊤

end
end E101.Model
