import FormalConjecturesUtil

/-! Finite undirected graphs encoded by increasing pairs of natural numbers.
`Packed E k` records a disjoint union of at most `k` simple cycles and single
edges. The encoding is independent of the vertex type used in the theorem;
`EG.transfer_asymptotic` carries the final bound back to `SimpleGraph`.
-/

namespace EG

abbrev Edge := ℕ × ℕ
abbrev Edges := Finset Edge

def edge (x y : ℕ) : Edge := (min x y, max x y)

theorem edge_comm (x y : ℕ) : edge x y = edge y x := by simp [edge, min_comm, max_comm]

def edgesOf : List ℕ → Edges
  | a :: b :: l => insert (edge a b) (edgesOf (b :: l))
  | _ => ∅

def IsPiece (E : Edges) : Prop :=
  (∃ a b : ℕ, a < b ∧ E = {(a,b)}) ∨
  ∃ (a : ℕ) (l : List ℕ), (a :: l).Nodup ∧ 2 ≤ l.length ∧ E = edgesOf ((a :: l) ++ [a])

/-- `E` is partitionable into at most `k` cycles and single edges. -/
inductive Packed : Edges → ℕ → Prop
  | empty : Packed ∅ 0
  | piece {E} : IsPiece E → Packed E 1
  | join {E F i j} : Packed E i → Packed F j → Disjoint E F → Packed (E ∪ F) (i+j)
  | mono {E i j} : Packed E i → i ≤ j → Packed E j

/-- Edges are in canonical increasing order, in the indicated vertex set. -/
def On (W : Finset ℕ) (E : Edges) : Prop := ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 < e.2

def nbr (W : Finset ℕ) (E : Edges) (v : ℕ) := W.filter (fun u => edge v u ∈ E)

def inside (W : Finset ℕ) (E : Edges) := E.filter fun e => e.1 ∈ W ∧ e.2 ∈ W

def hits (W : Finset ℕ) (E : Edges) := E.filter fun e => e.1 ∈ W ∨ e.2 ∈ W

def Crosses (A : Finset ℕ) (E : Edges) : Prop := ∀ e ∈ E, (e.1 ∈ A ↔ e.2 ∉ A)

theorem packed_singles {W E} (h : On W E) : Packed E E.card := by
  induction E using Finset.induction_on with
  | empty => exact Packed.empty
  | insert e E hn ih =>
    have he := h e (Finset.mem_insert_self ..)
    have hs := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hp : Packed {e} 1 := .piece (.inl ⟨e.1, e.2, he.2.2, rfl⟩)
    simpa only [Finset.union_singleton, Finset.card_insert_of_notMem hn] using
      hs.join hp (Finset.disjoint_singleton_right.mpr hn)

end EG
