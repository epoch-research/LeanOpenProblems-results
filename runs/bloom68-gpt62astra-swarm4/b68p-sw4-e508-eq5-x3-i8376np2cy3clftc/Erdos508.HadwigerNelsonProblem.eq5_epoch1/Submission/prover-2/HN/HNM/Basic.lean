import FormalConjecturesUtil

/-! # Interface for the measurable to open reduction -/

open MeasureTheory Set Filter Topology

namespace HNM
noncomputable section

/-- The constraints used on the distribution of a random unit step. -/
structure CircleLaw where
  σ : Measure ℂ
  prob : IsProbabilityMeasure σ
  neg : MeasurePreserving (fun z : ℂ => -z) σ σ
  unit_ae : ∀ᵐ u ∂σ, ‖u‖ = 1
  pos_open : ∀ u : ℂ, ‖u‖ = 1 → ∀ V : Set ℂ, IsOpen V → u ∈ V → 0 < σ V
  double_ac : (σ.prod σ).map (fun p : ℂ × ℂ => p.1 + p.2) ≪ volume

attribute [instance] CircleLaw.prob

/-- No same-label unit conflicts modulo the joint area and needle measure. -/
def Clear (S : CircleLaw) (A : Set ℂ) : Prop :=
  ∀ᵐ u ∂S.σ, ∀ᵐ x ∂(volume : Measure ℂ), ¬(x ∈ A ∧ x + u ∈ A)

/-- Measurable partial classes; covering need only hold off a null set. -/
structure Pack (S : CircleLaw) (k : ℕ) where
  A : Fin k → Set ℂ
  meas : ∀ i, MeasurableSet (A i)
  cover : ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, x ∈ A i
  clear : ∀ i, Clear S (A i)

/-- The classes lie a.e. in the indicated allowed supports. -/
def Supported {S : CircleLaw} {k : ℕ} (Q : Pack S k) (F : Fin k → Set ℂ) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume : Measure ℂ), x ∈ Q.A i → x ∈ F i

/-- No further open ball, absent for some admissible packing, meets the chosen support. -/
def Minimal {S : CircleLaw} {k : ℕ} (F : Fin k → Set ℂ) : Prop :=
  ∀ (Q : Pack S k), Supported Q F → ∀ (i : Fin k) (U : Set ℂ), IsOpen U →
    (∀ᵐ x ∂(volume : Measure ℂ), x ∈ Q.A i → x ∉ U) → Disjoint U (F i)

/-- Can a particular label locally occupy the centre, ignoring other centres? -/
def available {S : CircleLaw} {k : ℕ} (P : Pack S k) (F : Fin k → Set ℂ) (i : Fin k) : Set ℂ :=
  {x | x ∈ F i ∧ ∀ᵐ u ∂S.σ, x + u ∉ P.A i}

/-- No label other than the designated one can occupy the centre. -/
def single {S : CircleLaw} {k : ℕ} (P : Pack S k) (F : Fin k → Set ℂ) (i : Fin k) : Set ℂ :=
  {x | ∀ j, j ≠ i → x ∉ available P F j}

end
end HNM
