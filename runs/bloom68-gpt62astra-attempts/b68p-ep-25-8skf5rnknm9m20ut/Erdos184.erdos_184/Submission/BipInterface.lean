import Submission.Interfaces
/-! Cyclic-word interface for the bipartite bound. -/
namespace EG184

def cyclicEdges (w : List ℕ) : List (Sym2 ℕ) := List.zipWith (fun a b => s(a,b)) w (w.rotate 1)
def desc (w : List ℕ) : ℕ := (List.zipWith (fun a b : ℕ => decide (b < a)) w (w.rotate 2)).count true

def BipInit : Prop := ∃ c : ℕ, ∀ (V A : Finset ℕ) (E : Edges), On V E →
    (∀ ⦃x y⦄, s(x,y) ∈ E → (x ∈ A ↔ y ∉ A)) →
    ∃ W : List (List ℕ),
      (W.flatMap cyclicEdges).Nodup ∧ (W.flatMap cyclicEdges).toFinset ⊆ E ∧
      (E \ (W.flatMap cyclicEdges).toFinset).card + (W.map desc).sum ≤ c * V.card

def BipSplit : Prop := ∀ (A : Finset ℕ) (W : List (List ℕ)), (W.flatMap cyclicEdges).Nodup →
    (∀ ⦃x y⦄, s(x,y) ∈ (W.flatMap cyclicEdges).toFinset → (x ∈ A ↔ y ∉ A)) →
    Cost (W.flatMap cyclicEdges).toFinset (W.map desc).sum

end EG184
