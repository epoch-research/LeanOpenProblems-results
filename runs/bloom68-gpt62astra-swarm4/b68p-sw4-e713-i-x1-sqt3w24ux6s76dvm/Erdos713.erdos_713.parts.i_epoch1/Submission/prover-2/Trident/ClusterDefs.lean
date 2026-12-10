import Submission.Trident.Fan

/-! # Complete-block quotients of a finite graph -/

namespace Trident.Descent
open Finset Fintype SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Simultaneous neighbors of all labels in a cluster. -/
noncomputable def core (S : Finset V) : Finset V := univ.filter fun u => ∀ v ∈ S, G.Adj v u

@[simp] lemma mem_core {S : Finset V} {u : V} : u ∈ core G S ↔ ∀ v ∈ S, G.Adj v u := by
  simp [core]

/-- A collection of disjoint clusters of equal cardinality. -/
structure Packing (V : Type*) [Fintype V] (k : ℕ) where
  blocks : Finset (Finset V)
  size : ∀ S ∈ blocks, S.card = k
  sep : (blocks : Set (Finset V)).PairwiseDisjoint id

namespace Packing
variable {k : ℕ} (P : Packing V k)

abbrev I := ↥P.blocks
noncomputable def covered : Finset V := P.blocks.biUnion id

def quotient : SimpleGraph P.I where
  Adj A B := A ≠ B ∧ ∀ u ∈ A.val, ∀ v ∈ B.val, G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun _ hu _ hv => (h.2 _ hv _ hu).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Packing

noncomputable def vol : ℕ := ∑ v : V, G.degree v

/-- Pairs with incorrect join size in a pencil, including repeats. -/
noncomputable def badN (k : ℕ) (l : V) : ℕ := ∑ a ∈ G.neighborFinset l,
  ∑ b ∈ G.neighborFinset l, if a = b ∨ w G a b ≠ k then 1 else 0

/-- Open tridents at a center. All three leaves are distinct. -/
noncomputable def openN (k : ℕ) (l : V) : ℕ := ∑ a ∈ G.neighborFinset l,
  ∑ b ∈ G.neighborFinset l, ∑ c ∈ G.neighborFinset l,
    if a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ w G a b = k ∧ w G a c = k ∧ cn G a b ≠ cn G a c then 1 else 0

end Trident.Descent
