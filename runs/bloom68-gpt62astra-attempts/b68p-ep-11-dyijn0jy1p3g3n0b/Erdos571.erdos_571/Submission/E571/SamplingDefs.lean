import Submission.E571.AlignedDefs
noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical
namespace Erdos571.Upper

/-- A uniform aligned extraction principle; the family consists of actual labels
and we retain their indices, not arbitrary alternative maps. -/
def HasSelection {X : Type*} [Finite X] (S : Set X) : Prop :=
  ∀ b : ℕ, ∃ N : ℕ, ∀ {L V : Type} [Finite L] (f : L → ↥S → V), Injective f → N ≤ Nat.card L →
    ∃ (pin : Set X) (ix : Fin b ↪ L), (∃ a ∈ S, a ∉ pin) ∧ Aligned S pin (fun j => f (ix j))

namespace Kernel
variable (K : Kernel) (k : ℕ) {β : ℝ} (H : HostSeq β)

/-- Test a side at all its short paths. Constants in these tests can depend
on the desired error, unlike the ampleness thresholds at successor flags. -/
def PathTests (S : Finset K.A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : ℕ) (good : ∀ i, (↥(K.side k S) → H.V i) → Prop),
    (∀ᶠ i in atTop, H.mass (K.GraphOn k (K.side k S)) (fun i f => ¬ good i f) i < ε) ∧
    (∀ i f, good i f → Injective f) ∧
    ∀ (i b : ℕ), B < b → ∀ (f : Fin b → K.GraphOn k (K.side k S) →g H.G i)
      (pin : Set (K.Role k)), (∀ j, good i (f j)) → Aligned (K.side k S) pin (fun j => f j) →
      K.PathClosed k S pin

end Kernel
end Erdos571.Upper
