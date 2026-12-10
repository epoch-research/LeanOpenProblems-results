import Submission.HubBasic

/-! The data used to complete the two-hub pattern in the heavy-path case. -/
namespace Hub
open Finset SimpleGraph
variable {I E V : Type}
def reserve [Fintype I] [Fintype E] (D : Diagram I E) (m : ℕ) :=
  100 * (Fintype.card I + 1) * (Fintype.card E + 1) * (m+4)

def Link (G : SimpleGraph V) (j : ℕ) (x z : V) (B : Finset V) : Prop :=
  ∃ p : Seq V j, p 0 = x ∧ p (Fin.last _) = z ∧ IsWalk G p ∧ Function.Injective p ∧
    ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ B

open scoped Classical in
structure Reservoir [Fintype I] [Fintype E] (G : SimpleGraph V) (D : Diagram I E) (m j : ℕ) where
  anchor : V
  rows : {i : I // D.side i = false} ↪ V
  spokes : ∀ i, G.Adj anchor (rows i)
  U : Finset V
  Z : Finset V
  U_nonempty : U.Nonempty
  Z_nonempty : Z.Nonempty
  disj : Disjoint U Z
  away : ∀ u ∈ U ∪ Z, u ≠ anchor ∧ ∀ i, u ≠ rows i
  minU : ∀ u ∈ U, reserve D m ≤ (Z.filter (G.Adj u)).card
  minZ : ∀ z ∈ Z, reserve D m ≤ (U.filter (G.Adj z)).card
  rich : ∀ i, ∀ z ∈ Z, ∀ B : Finset V, B.card ≤ reserve D m → Link G j (rows i) z B
end Hub
