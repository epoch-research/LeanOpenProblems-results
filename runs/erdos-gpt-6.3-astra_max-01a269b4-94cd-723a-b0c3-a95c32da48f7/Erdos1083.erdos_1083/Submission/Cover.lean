import Submission.Arrangement
import Submission.Sample
import Submission.Move
import Submission.Partition
/-! # Cuttings relative to the null quadric -/
noncomputable section
namespace Erdos1083.Cut
open Module Filter Finset

variable {D : Type} [AddCommGroup D] [Module ℝ D]

/-- Potentially discarded exceptional pieces. -/
def Toxic (n : ℕ) (B : LinearMap.BilinForm ℝ D) (S : Set D) : Prop :=
  (∃ f : Dual ℝ D, f ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∨
  ∃ v : Fin (n+1) → D,
    (∀ t : Fin (n+1) → ℝ, (∀ j, 0 ≤ t j) → B (∑ j, t j • v j) (∑ j, t j • v j) ≤ 0) ∧
    ∀ x ∈ S, ∃ t : Fin (n+1) → ℝ, (∀ j, 0 ≤ t j) ∧ ∑ j, t j • v j = x

/-- Sign pattern bound used in the zone estimate. -/
def TraceGrowth (n : ℕ) (C : ℝ) : Prop :=
  ∀ {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D],
    finrank ℝ D = n+1 → ∀ (B : LinearMap.BilinForm ℝ D), B.IsSymm → B.Nondegenerate →
    ∀ {m : ℕ} (f : Fin m → Dual ℝ D), Zone.Growth n C (signs f {x | B x x = 0})

open scoped Classical in
def Covering (n m : ℕ) (δ η : ℝ) (k : ℕ) : Prop :=
  ∀ {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D],
    finrank ℝ D = n+1 → ∀ (B : LinearMap.BilinForm ℝ D), B.IsSymm → B.Nondegenerate →
    ∀ Y : Finset (Dual ℝ D), Y.Nonempty → (∀ y ∈ Y, y ≠ 0) →
    (∀ x : D, x ≠ 0 → ((Y.filter fun y => y x = 0).card : ℝ) ≤ η * Y.card) →
    ∃ (C : Finset (Set D)) (T : Finset (Set D)),
      64 * (C.card : ℝ) ≤ (m:ℝ)^(n-1) * (m:ℝ)^δ ∧
      T.card ≤ k ∧ (∀ R ∈ T, Toxic n B R) ∧
      (∀ x, B x x < 0 → (∃ R ∈ T, x ∈ R) ∨ ∃ R ∈ C, x ∈ R) ∧
      ∀ R ∈ C, ((Y.filter fun y => ∃ x ∈ R, y x = 0).card : ℝ) ≤ (Y.card : ℝ) / (m:ℝ)^(1-δ)

open scoped Classical in
def ZonePull (n m : ℕ) (δ ρ : ℝ) : Prop :=
  ∀ {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D],
    finrank ℝ D = n+1 → ∀ (B : LinearMap.BilinForm ℝ D), B.IsSymm → B.Nondegenerate →
    ∀ {E X Y : Type} (α : E → X) (β : E → Y) (z : X → D) (p : Y → Dual ℝ D)
      (s : Finset E), s.Nonempty → Set.InjOn p (↑(s.image β)) → (∀ e ∈ s, p (β e) ≠ 0) →
      (∀ e ∈ s, B (z (α e)) (z (α e)) < 0) →
      (∀ e ∈ s, p (β e) (z (α e)) = 0) →
      (∀ R : Set D, Toxic n B R → count (s.filter fun e => z (α e) ∈ R) ≤ ρ * count s) →
      (∀ v : D, v ≠ 0 → count (s.filter fun e => p (β e) v = 0) ≤ ρ * count s) →
      ∃ t, Saves α β s t m δ (n-1) 0 (n-2)
end Erdos1083.Cut
