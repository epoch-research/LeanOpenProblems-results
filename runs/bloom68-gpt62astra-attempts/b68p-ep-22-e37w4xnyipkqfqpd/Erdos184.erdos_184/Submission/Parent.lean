import Submission.ParentConditional
import Submission.Candidate

/-! # Closing the unpaid parent graph in the dense reduction -/
namespace EG
open Finset Hierarchy

/-- The log-room threshold supplies both the coloring and the internal lists. -/
theorem Parent.threshold_eq_candidateThreshold : Parent.threshold = candidateThreshold := rfl

/-- **Parent closure for the dense step.** The unpaid graph need only be on the
parent and its listed exterior, retain the parent cut at tolerance `s/4`, and
retain every exterior list. The absolute order hypothesis is on `S.card`. -/
theorem parent_parts {V : Type*} [Fintype V] [DecidableEq V] {E F : Edges V} {S : Finset V}
    (w : Cluster E S (logOrder S.card)) (hn : Parent.threshold ≤ S.card)
    (hon : On F (w.C ∪ w.Y)) (hcut : Cut F w.C (kappa (logOrder S.card)) ((w.s:ℝ)/4))
    (hlist : ∀ y ∈ w.Y, w.list y ⊆ nb F w.C y) : Parts F (50*(w.C.card:ℝ)) := by
  obtain ⟨p,hp,hcap,hdir⟩ := parent_candidates w (Parent.threshold_eq_candidateThreshold ▸ hn) hon hcut
  exact parent_parts_of_candidates w hn hon hcut hlist p hp hcap hdir

end EG
