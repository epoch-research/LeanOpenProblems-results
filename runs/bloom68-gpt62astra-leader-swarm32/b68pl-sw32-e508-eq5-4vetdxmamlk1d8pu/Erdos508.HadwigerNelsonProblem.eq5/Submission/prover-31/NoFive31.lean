import Submission.NoFive31Base
import Submission.ShellTrans4

/-! # Exclusion of five-way closure points from a dense open unit-independent coloring -/
namespace HN
open Erdos508.NoFive

/-- Nowhere can all five open color regions meet, even solely in their closures. -/
theorem no_five (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i, U i))
    (havoid : ∀ i, ∀ {a b : ℂ}, a ∈ U i → b ∈ U i → dist a b ≠ 1)
    (p : ℂ) : ¬∀ i, p ∈ closure (U i) := by
  intro hp
  obtain ⟨M, lab, hmem, hcard, _, hsep⟩ :=
    Erdos508.ShellTrans.exists_template_masks U hO hD havoid p hp (fun i : Fin 90 => (V i).z)
  exact no_five_masks M lab hmem hcard hsep

end HN
#print axioms HN.no_five
