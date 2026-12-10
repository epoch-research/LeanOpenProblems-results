import Submission.Proof.F160Data
import Submission.Proof.F160DRC
import Mathlib.Combinatorics.Hall.Finite

/-! The actual unmarked 24-vertex/31-edge OUTER scaffold. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
open Finite713 Finset
namespace F160.Scaffold
def edges : List (Fin 24 × Fin 24) :=
  [(0,8), (0,9), (0,10), (0,14), (1,8), (1,12), (1,13), (1,17), (2,10), (2,11), (2,12), (2,18), (3,9), (3,19), (3,20), (3,21), (3,22), (4,11), (4,16), (4,17), (4,20), (5,13), (5,14), (5,15), (5,23), (6,15), (6,16), (6,18), (6,19), (7,22), (7,23)]
def graph : SimpleGraph (Fin 24) := edgeGraph edges
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel (edgeGraph edges).Adj)
theorem order : Fintype.card (Fin 24) = 24 := rfl
theorem edgecard : graph.edgeFinset.card = 31 :=
  edgeGraph_edgecard edges (F160.of_all _ _ (by decide +kernel))
    (edge_nodup_of_chain edges (by decide +kernel))
def toSource : Fin 24 → Fin 160 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 27, 29, 46, 48, 65, 67, 84, 86, 103, 105, 122, 124, 141, 143]
theorem toSource_injective : Function.Injective toSource := by decide +kernel
theorem source_edges : ∀ e ∈ edges, F160.graph.Adj (toSource e.1) (toSource e.2) :=
  F160.of_all _ _ (by decide +kernel)
def sourceCopy : graph.Copy F160.graph where
  toHom := { toFun := toSource, map_rel' := edgeGraph_hom source_edges }
  injective' := toSource_injective
def left : Fin 16 → Fin 8 :=
  ![0, 0, 2, 2, 1, 1, 5, 5, 4, 4, 6, 6, 3, 3, 7, 7]
def right : Fin 16 → Fin 8 :=
  ![1, 3, 0, 4, 2, 5, 0, 6, 6, 1, 2, 3, 4, 0, 3, 5]
theorem endpoint_distinct : ∀ i, left i ≠ right i := by decide +kernel
def tag : Fin 24 → Fin 8 ⊕ Fin 16 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12, .inr 13, .inr 14, .inr 15]
theorem tag_injective : Function.Injective tag := by decide +kernel
def incident : (Fin 8 ⊕ Fin 16) → (Fin 8 ⊕ Fin 16) → Prop
  | .inl p, .inr j => p = left j ∨ p = right j
  | .inr j, .inl p => p = left j ∨ p = right j
  | _, _ => False
instance : DecidableRel incident := by
  intro x y; cases x <;> cases y <;> dsimp [incident] <;> infer_instance
theorem edge_tags : ∀ i j, graph.Adj i j → incident (tag i) (tag j) := by decide +kernel
end F160.Scaffold
