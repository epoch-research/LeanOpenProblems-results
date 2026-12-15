import Submission.Lists
import Submission.AmbGraph

noncomputable section
open Filter Finset
namespace E773
variable [Scale]

/-- Compress a dense set of shifts with assigned large coefficients to a graph
whose failure of additivity is confined to a small list. -/
def AmbFlat : Prop := ∀ {f : Fam}, Bdd f → ∀ {S : Dom}, nH ≪ₛ sz S →
    ∀ {α : ℕ → ℤ → ℝ} {K : ℕ → ℝ}, Mild (val K) →
    (∀ᶠ i in U, ∀ h ∈ S i, h ∈ bN i ∧ 1 ≤ K i * ‖amb (N i) (f i) h (α i h)‖) →
    ∃ (T : Dom) (F : TF) (b : ℕ → ℝ), nH ≪ₛ sz T ∧ Mild (val b) ∧
      (∀ᶠ i in U, T i ⊆ S i ∧ ∀ h ∈ T i, ‖(α i h:Tor) - F i h‖ ≤ b i / N i) ∧ Flat F

end E773
