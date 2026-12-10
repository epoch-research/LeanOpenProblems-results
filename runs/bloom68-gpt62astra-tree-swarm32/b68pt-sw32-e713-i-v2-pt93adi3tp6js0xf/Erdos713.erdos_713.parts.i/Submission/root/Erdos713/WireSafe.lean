import Submission.Erdos713.BadTurns
/-! Endpoints that admit a fresh chain of equality-test cells avoiding prescribed vertices. -/
namespace Erdos713.BoolNet
variable {V : Type*} [Fintype V]

def wireSafe (G : SimpleGraph V) (k T : ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card ≤ T → ∃ p : Fin (2*k+2) ↪ V,
    p 0 = x ∧ p (Fin.last (2*k+1)) = y ∧
    (∀ i : Fin (2*k+1), G.Adj (p i.castSucc) (p i.succ)) ∧
    (∀ j : Fin k, goodTurn G T (p ⟨2*j.val, by omega⟩)
      (p ⟨2*j.val+1,by omega⟩) (p ⟨2*j.val+2,by omega⟩)) ∧
    (∀ i : Fin (2*k), p ⟨i.val+1,by omega⟩ ∉ S)

end Erdos713.BoolNet
