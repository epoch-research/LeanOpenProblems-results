import Submission.HeavyAPI

/-!
# Bipartite graph presentations and the short-hub transformation

Edges of a presentation are indexed, directed from the false to the true class.  The resulting
simple graph is undirected. `h` denotes the number of vertices inserted into each old edge, so
that the new paths have length `h+1`, always strictly positive.
-/

namespace Erdos571.Template
open SimpleGraph Function

structure Model (V E : Type) where
  left : E → V
  right : E → V
  side : V → Bool
  side_left : ∀ e, side (left e) = false
  side_right : ∀ e, side (right e) = true
  simple : Injective (fun e => (left e, right e))

namespace Model
variable {V E : Type} (F : Model V E)

def graph : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ e, x = F.left e ∧ y = F.right e

lemma lr_ne (e : E) : F.left e ≠ F.right e := by
  intro he; have q := congrArg F.side he; simp [F.side_left, F.side_right] at q

lemma adj_lr (e : E) : F.graph.Adj (F.left e) (F.right e) := by
  exact ⟨F.lr_ne e, Or.inl ⟨e,rfl,rfl⟩⟩

lemma side_adj {v w : V} (h : F.graph.Adj v w) : F.side v ≠ F.side w := by
  rcases h.2 with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> simp [F.side_left,F.side_right]

lemma bipartite : F.graph.IsBipartite := by
  apply (isBipartite_iff_exists_isBipartiteWith ..).mpr
  refine ⟨{v | F.side v = false},{v | F.side v = true}, ?_⟩
  constructor
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => Bool.false_ne_true (h₁.symm.trans h₂)
  · intro v w hvw
    rcases hvw.2 with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · exact Or.inl ⟨F.side_left _, F.side_right _⟩
    · exact Or.inr ⟨F.side_right _, F.side_left _⟩

/-- All proper boolean colorings differ only by swapping colors. -/
def Rigid : Prop := ∀ c : V → Bool, (∀ e, c (F.left e) ≠ c (F.right e)) →
    (∀ v, c v = F.side v) ∨ (∀ v, c v = !(F.side v))

end Model

abbrev ChildV (V E : Type) (h : ℕ) := Bool ⊕ V ⊕ (E × Fin h)
abbrev ChildE (V E : Type) (h : ℕ) := V ⊕ (E × Fin (h+1))
namespace Model
variable {V E : Type} (F : Model V E)

def point (h : ℕ) (e : E) (i : Fin (h+2)) : ChildV V E h :=
  if h₀ : i.val = 0 then .inr (.inl (F.left e))
  else if hₖ : i.val = h+1 then .inr (.inl (F.right e))
  else .inr (.inr (e,⟨i.val-1, by omega⟩))

/-- All data required to lift the transformed graph into `G`. -/
structure Bundle {W : Type} (G : SimpleGraph W) (h : ℕ) where
  vertex : ChildV V E h ↪ W
  short : ∀ v, G.Adj (vertex (.inl (F.side v))) (vertex (.inr (.inl v)))
  long : ∀ e, Heavy.Follows G (fun i : Fin (h+2) => vertex (F.point h e i))

end Model
end Erdos571.Template
