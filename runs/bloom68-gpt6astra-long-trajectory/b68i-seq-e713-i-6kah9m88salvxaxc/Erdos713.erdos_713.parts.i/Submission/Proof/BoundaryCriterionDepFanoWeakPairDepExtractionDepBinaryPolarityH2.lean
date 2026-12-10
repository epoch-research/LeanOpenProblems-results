import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# The forbidden graph H2

Vertices `0,...,6` are `a,b,c,d,e,f,g`.  Vertices `7,...,14` are the
line labels `abd, ace, bcf, afg, beg, cdg, de, df`, in that order.
-/

namespace BinaryPolarity

/-- The oriented point-to-line incidence list. -/
def H2Inc (p l : Fin 15) : Prop :=
  (l = 7 ∧ (p = 0 ∨ p = 1 ∨ p = 3)) ∨
  (l = 8 ∧ (p = 0 ∨ p = 2 ∨ p = 4)) ∨
  (l = 9 ∧ (p = 1 ∨ p = 2 ∨ p = 5)) ∨
  (l = 10 ∧ (p = 0 ∨ p = 5 ∨ p = 6)) ∨
  (l = 11 ∧ (p = 1 ∨ p = 4 ∨ p = 6)) ∨
  (l = 12 ∧ (p = 2 ∨ p = 3 ∨ p = 6)) ∨
  (l = 13 ∧ (p = 3 ∨ p = 4)) ∨
  (l = 14 ∧ (p = 3 ∨ p = 5))

instance H2Inc_decidable : DecidableRel H2Inc := by
  unfold H2Inc
  infer_instance

/-- The 15-vertex, 22-edge ordinary bipartite graph. -/
def H2 : SimpleGraph (Fin 15) where
  Adj p q := H2Inc p q ∨ H2Inc q p
  symm.symm _ _ := Or.symm
  loopless.irrefl := by decide

instance H2_decidable : DecidableRel H2.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma H2_adj_iff (p q : Fin 15) : H2.Adj p q ↔ H2Inc p q ∨ H2Inc q p := Iff.rfl

lemma H2_bipartiteWith :
    H2.IsBipartiteWith {v | v.val < 7} {v | 7 ≤ v.val} where
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv hw
    change v.val < 7 at hv
    change 7 ≤ v.val at hw
    omega
  mem_of_adj := by decide

lemma H2_bipartite : H2.IsBipartite := H2_bipartiteWith.isBipartite

set_option maxRecDepth 10000 in
lemma H2_edgecard : H2.edgeFinset.card = 22 := by decide

lemma H2_two_le_edgecard : 2 ≤ H2.edgeFinset.card := by
  rw [H2_edgecard]
  decide

/-- A computable specification of all eight line neighborhoods. -/
lemma H2_line_neighborhoods :
    H2.neighborFinset 7 = {0, 1, 3} ∧
    H2.neighborFinset 8 = {0, 2, 4} ∧
    H2.neighborFinset 9 = {1, 2, 5} ∧
    H2.neighborFinset 10 = {0, 5, 6} ∧
    H2.neighborFinset 11 = {1, 4, 6} ∧
    H2.neighborFinset 12 = {2, 3, 6} ∧
    H2.neighborFinset 13 = {3, 4} ∧
    H2.neighborFinset 14 = {3, 5} := by decide

end BinaryPolarity
